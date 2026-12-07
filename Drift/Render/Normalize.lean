import Lean
import Drift.Core.OtpMask
import Drift.Core.Chained
import Drift.Render.IR

/-!
# Drift v3 Expression Normalization & Mathematical Pretty-Printing (`Drift.Render.Normalize`)

Transforms elaborated Lean 4 `Expr` terms from `Interact`, `SoundCert`, `MaskPlan`, and `MaskCert`
into clean, paper-readable mathematical strings:
- Reduces `Prod.fst` / `Prod.snd`, structure projections, `.letE`, beta redexes, and transport
  casts (`Eq.rec`, `Eq.ndrec`, `Eq.mp`, `Eq.mpr`) without unfolding mathematical domain predicates.
- Simplifies `True ∧ P`, `decide P = true`, `Bool.and`, `Fin` coercions, and empty/singleton sets.
- Formats `Pot Base` and `AlgPot Ctx` directly into structured `PotView` values, recognizing
  `Pot.zero`, `Pot.accept`, `Pot.bool`, `Pot.zeroWhen`, `AlgPot.bool`, `AlgPot.toPot`,
  `AlgPot.comap`, `ite Cond 1 0` boolean indicators, and carried Doob risk `δ > 0`.
-/

namespace Drift.Render

open Lean Meta

/-! ## 1. Spine Unwrapping (Beta, Let, Metadata, Transport Casts) -/

/-- Strip metadata, inline top-level `let` bindings, beta-reduce head lambdas, and unwrap
`Eq.rec` / `Eq.ndrec` / `Eq.mp` / `Eq.mpr` transport casts while preserving named constants. -/
partial def consumeSpine (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← consumeSpine e.headBeta
  match e with
  | .letE _ _ val body _ =>
      consumeSpine (body.instantiate1 val)
  | _ =>
      if let some red ← Meta.reduceProj? e then
        return ← consumeSpine red
      if let some red ← Meta.reduceRecMatcher? e then
        return ← consumeSpine red
      let (fn, args) := e.getAppFnArgs
      if let some pinfo := (← getEnv).getProjectionFnInfo? fn then
        if !pinfo.fromClass then
          if let some unf ← unfoldDefinition? e then
            let b := unf.headBeta
            if let some red ← Meta.reduceProj? b then
              return ← consumeSpine red
            if let some red ← Meta.reduceRecMatcher? b then
              return ← consumeSpine red
      if (fn == ``Eq.rec || fn == ``Eq.ndrec) && args.size ≥ 6 then
        let inner := mkAppN args[3]! (args.extract 6 args.size)
        return ← consumeSpine inner
      if (fn == ``Eq.mp || fn == ``Eq.mpr) && args.size ≥ 4 then
        let inner := mkAppN args[3]! (args.extract 4 args.size)
        return ← consumeSpine inner
      return e

/-- Evaluate a `Nat` expression to a concrete literal when possible (even with symbolic types in scope). -/
partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then
    return some n
  let (fn, args) := e.getAppFnArgs
  match fn with
  | ``Nat.zero => return some 0
  | ``Nat.succ =>
      if args.size ≥ 1 then return (← evalNatLit? args[0]!).map (· + 1)
      else return none
  | ``OfNat.ofNat =>
      if args.size ≥ 2 then evalNatLit? args[1]!
      else return none
  | _ => return none

/-- Check whether `ty` reduces to `Unit` or `PUnit`. -/
def isUnitType (ty : Expr) : MetaM Bool := do
  let w ← whnf ty
  return w.isConstOf ``Unit || w.isConstOf ``PUnit

/-- Check whether `ty` reduces to `A × B`, returning `(A, B)` if so. -/
def asProdType? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let w ← whnf ty
  let (fn, args) := w.getAppFnArgs
  if fn == ``Prod && args.size == 2 then
    return some (args[0]!, args[1]!)
  return none

/-- Strip Lean's internal `_private.<module>.0.` prefix from declaration names for display. -/
def cleanDeclNameStr (s : String) : String :=
  if s.startsWith "_private." then
    match s.splitOn ".0." with
    | _ :: rest =>
        if rest.isEmpty then s else String.intercalate ".0." rest
    | [] => s
  else s

/-- Lookup the source `.lean` file path for a Lean declaration name using module metadata. -/
def findSourceFile? (decl : Name) : MetaM (Option String) := do
  let env ← getEnv
  if let some modIdx := env.getModuleIdxFor? decl then
    if h : modIdx.toNat < env.header.moduleNames.size then
      let modName := env.header.moduleNames[modIdx.toNat]
      let rel := "/".intercalate (modName.components.map Name.toString)
      return some s!"lean/{rel}.lean"
  return none

/-! ## 2. Clean Binder Naming & Smart Tuple Destructuring -/

def sanitizeBinderName (n : Name) (fallback : String := "x") : Name :=
  let s := n.eraseMacroScopes.toString
  if s.isEmpty || s == "_" || s == "a" || s == "x" || s.contains '✝' then
    Name.mkSimple fallback
  else
    Name.mkSimple s

/-- Introduce local variables for a binder of type `ty`, splitting common pair variables
(`zz`, `yy`, `rb`, `e`, `ab`, `rlc`, `βγδ`, `st`, `rc`) into clean named components so
`Prod.fst` / `Prod.snd` projections vanish completely upon normalization! -/
partial def withSmartLocalDecl {α : Type} (hint : Name) (ty : Expr)
    (k : Expr → String → MetaM α) : MetaM α := do
  if ← isUnitType ty then
    let tyW ← whnf ty
    if tyW.isConstOf ``Unit then
      return ← k (mkConst ``Unit.unit) "()"
    else
      let u := match tyW.getAppFn with
        | .const _ [lvl] => lvl
        | _ => Level.one
      return ← k (mkConst ``PUnit.unit [u]) "()"
  let raw := hint.eraseMacroScopes.toString
  if let some (t1, t2) ← asProdType? ty then
    let splitNames? : Option (String × String) ← do
      if raw == "zz" then pure (some ("z₁", "z₂"))
      else if raw == "yy" then pure (some ("y₁", "y₂"))
      else if raw == "rb" then pure (some ("r_fold", "β_deep"))
      else if raw == "e" || raw == "erb" then pure (some ("e₀", "e₁"))
      else if raw == "μα" then pure (some ("μ", "α"))
      else if raw == "rz" then pure (some ("root", "z_pin"))
      else if raw == "aQ" then pure (some ("a_pin", "Q"))
      else if raw == "yγ" then pure (some ("y", "γ"))
      else if raw == "hQ" then pure (some ("h_end", "Q"))
      else if raw == "rc" then pure (some ("root_next", "cl_next"))
      else if raw == "qv" then pure (some ("q", "v_final"))
      else if raw == "dv" then pure (some ("D", "v_bit"))
      else if raw == "ab" then pure (some ("m_A", "m_B"))
      else if raw == "G" then pure (some ("G₁", "G₂"))
      else if raw == "st" || raw == "s" || raw == "s'" || raw == "sFinal" then
        -- Check if `EqSumState` (`F × (Fin m → F)`) vs `FrobLoopState` (`(Fin 128 → F) × (Fin 7 → F)`)
        let t1Str := (← ppExpr t1).pretty
        if (t1Str.splitOn "128").length > 1 then
          pure (some ("c_cur", "ρ_acc"))
        else if (t1Str.splitOn "→").length == 1 then
          pure (some ("S_cur", "x_acc"))
        else
          pure none
      else if raw == "rlc" || raw == "βγδ" || raw == "c" then
        if let some (t2a, t2b) ← asProdType? t2 then
          return ← withLocalDeclD `β t1 fun v1 =>
            withLocalDeclD `γ t2a fun v2 =>
              withLocalDeclD `δ t2b fun v3 => do
                let p23 ← mkAppM ``Prod.mk #[v2, v3]
                let p123 ← mkAppM ``Prod.mk #[v1, p23]
                k p123 "(β, γ, δ)"
        else pure none
      else if raw == "ab_rlc" then
        return ← withSmartLocalDecl `ab t1 fun v1 s1 =>
          withSmartLocalDecl `rlc t2 fun v2 s2 => do
            let p ← mkAppM ``Prod.mk #[v1, v2]
            k p s!"({s1}, {s2})"
      else if raw == "zS" then
        pure (some ("z_skip", "S₀"))
      else if raw == "Sx" then
        pure (some ("S_m", "x_sum"))
      else if raw == "cρ" then
        pure (some ("c_end", "ρ_end"))
      else if raw == "g" then
        if let some (t2a, t2b) ← asProdType? t2 then
          return ← withLocalDeclD `g₁ t1 fun v1 =>
            withLocalDeclD `g₂ t2a fun v2 =>
              withLocalDeclD `g₃ t2b fun v3 => do
                let p23 ← mkAppM ``Prod.mk #[v2, v3]
                let p123 ← mkAppM ``Prod.mk #[v1, p23]
                k p123 "(g₁, g₂, g₃)"
        else pure none
      else pure none
    if let some (n1, n2) := splitNames? then
      return ← withSmartLocalDecl (Name.mkSimple n1) t1 fun v1 s1 =>
        withSmartLocalDecl (Name.mkSimple n2) t2 fun v2 s2 => do
          let pair ← mkAppM ``Prod.mk #[v1, v2]
          k pair s!"({s1}, {s2})"
  let cleanName :=
    if raw.isEmpty || raw == "_" || raw.contains '✝' then `x
    else Name.mkSimple raw
  withLocalDeclD cleanName ty fun v =>
    k v cleanName.toString

/-! ## 3. Deep Subterm Normalization & Clean String Formatting -/

private def defaultStripPrefixes : List String := [
  "Ironwood.Protocols.Composition.CompositionLayout.",
  "Ironwood.Protocols.Composition.InnerSlotIdx.",
  "Ironwood.Protocols.Composition.",
  "Ironwood.Protocols.Outer.SoundCertExtras.",
  "Ironwood.Protocols.Outer.StageSpec.",
  "Ironwood.Protocols.Outer.FoldState.",
  "Ironwood.Protocols.Outer.",
  "Ironwood.Protocols.Inner.SubspaceSkipSetup.",
  "Ironwood.Protocols.Inner.FriendlyPrefix.",
  "Ironwood.Protocols.Inner.PackedR1csSpec.",
  "Ironwood.Protocols.Inner.",
  "Ironwood.Protocols.TraceBasis.",
  "Ironwood.Protocols.",
  "Ironwood.R1CS.Instance.",
  "Ironwood.R1CS.Witness.",
  "Ironwood.R1CS.",
  "Drift.Core.Chained.",
  "Drift.Core.Merkle.",
  "Drift.Core.SoundCert.",
  "Drift.Core.MaskPlan.",
  "Drift.Core.MaskCert.",
  "Drift.Core.Interact.",
  "Drift.Core.Pot.",
  "Drift.Core.AlgPot.",
  "Drift.Core.Draw.",
  "Drift.Core.",
  "Drift.Coding.FoldSetup.",
  "Drift.Coding.",
  "Drift.LinearZK.",
  "Polynomial.",
  "Function."
]

private def compactWhitespace (s : String) : String :=
  let parts := s.splitOn "\n" |>.map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
  String.intercalate " " parts

/-- Clean post-pretty-printer token replacements for crisp mathematical notation. -/
private def polishMathString (cfg : RenderConfig) (raw : String) : String := Id.run do
  let mut s := compactWhitespace raw
  for p in cfg.extraStripPrefixes ++ defaultStripPrefixes do
    s := s.replace p ""
  -- Replace `↑(Fintype.card X)` / `Fintype.card X` with `|X|`
  for tyName in ["F", "S_sub", "S_pin", "Digest", "GF128", "GF64", "GF8"] do
    s := s.replace s!"↑(Fintype.card {tyName})" s!"|{tyName}|"
    s := s.replace s!"(Fintype.card {tyName} : ℝ)" s!"|{tyName}|"
    s := s.replace s!"Fintype.card {tyName}" s!"|{tyName}|"
  -- Clean up common Lean coercion / Fin / Bool artifacts
  s := s.replace "↑|" "|"
  s := s.replace "(|F|)" "|F|"
  s := s.replace "(|S_sub|)" "|S_sub|"
  s := s.replace "(|S_pin|)" "|S_pin|"
  s := s.replace "(|Digest|)" "|Digest|"
  s := s.replace "⟨0, Fin.instOfNat⟩" "0"
  s := s.replace "⟨1, Fin.instOfNat⟩" "1"
  s := s.replace "⟨↑0, ⋯⟩" "0"
  s := s.replace "⟨0, ⋯⟩" "0"
  s := s.replace "Fin.castSucc 0" "0"
  s := s.replace "(0 : Fin 1).castSucc" "0"
  s := s.replace "(0 : Fin 1).succ" "1"
  s := s.replace "Fin.succ 0" "1"
  s := s.replace "Fin.last 1" "1"
  s := s.replace "Fin.last 0" "0"
  s := s.replace "↑(Fin.last I.m)" "I.m"
  s := s.replace "Fin.last I.m" "I.m"
  s := s.replace "↑(Fin.last 7)" "7"
  s := s.replace "Fin.last 7" "7"
  s := s.replace "(0 % (I.m + 1))" "0"
  s := s.replace "(0 % (7 + 1))" "0"
  s := s.replace "⟨0 % (1 + 1), ⋯⟩" "0"
  s := s.replace "⟨↑i, ⋯⟩" "⟨i, ⋯⟩"
  s := s.replace "↑0" "0"
  s := s.replace "↑Q" "Q"
  s := s.replace "↑r" "r"
  s := s.replace "↑i" "i"
  s := s.replace "⇑" ""
  s := s.replace "✝" ""
  s := s.replace " && !decide " " ∧ ¬"
  s := s.replace " && decide " " ∧ "
  s := s.replace "↑126" "126"
  s := s.replace "↑2 /" "2 /"
  s := s.replace "↑1 /" "1 /"
  s := s.replace "∅ ∪ " ""
  s := s.replace " ∪ ∅" ""
  s := s.replace "PUnit.unit" "()"
  s := s.replace "Unit.unit" "()"
  s := s.replace "Bool.true" "true"
  s := s.replace "Bool.false" "false"
  s := s.replace " = true" ""
  return s

/-- Normalize an expression for display: beta-reduce, inline trivial lets, reduce projections
(`Prod.fst`, `Prod.snd`, structure fields), simplify `True ∧ P`, `decide P`, and concrete `Fin` indices. -/
partial def normalizeDisplayExpr (extraUnfolds : Array Name := #[]) (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce e
  let e ← Meta.transform e
    (pre := fun sub => do
      let sub := sub.consumeMData
      if sub.isHeadBetaTarget then
        return .visit sub.headBeta
      if let .letE _ _ val body _ := sub then
        -- Inline non-proof or compact let bindings for clean closed-form formulas
        if !(← Meta.isProof val) then
          return .visit (body.instantiate1 val)
      if let some red ← Meta.reduceProj? sub then
        return .visit red
      if let some red ← Meta.reduceRecMatcher? sub then
        return .visit red
      let (fn, args) := sub.getAppFnArgs
      if fn == ``id && args.size ≥ 2 then
        return .visit (mkAppN args[1]! (args.extract 2 args.size))
      if let some pinfo := (← getEnv).getProjectionFnInfo? fn then
        if !pinfo.fromClass then
          if let some unf ← unfoldDefinition? sub then
            let b := unf.headBeta
            if let some red ← Meta.reduceProj? b then
              return .visit red
            if let some red ← Meta.reduceRecMatcher? b then
              return .visit red
      -- Reduce auxiliary pattern-match definitions (`foo.match_1`) when applied to constructors!
      if (fn.toString.splitOn ".match_").length > 1 || (fn.toString.splitOn "_match_").length > 1 then
        if let some unf ← unfoldDefinition? sub then
          let red ← whnfCore unf
          if red != sub then
            return .visit red
      if extraUnfolds.contains fn then
        if let some unf ← unfoldDefinition? sub then
          return .visit (← Core.betaReduce unf)
      if (fn == ``Eq.rec || fn == ``Eq.ndrec) && args.size ≥ 6 then
        return .visit (mkAppN args[3]! (args.extract 6 args.size))
      if (fn == ``Eq.mp || fn == ``Eq.mpr) && args.size ≥ 4 then
        return .visit (mkAppN args[3]! (args.extract 4 args.size))
      return .continue)
    (post := fun sub => do
      let sub := sub.consumeMData
      if let some red ← Meta.reduceProj? sub then
        return .done red
      let (fn, args) := sub.getAppFnArgs
      -- Prod.fst / Prod.snd on Prod.mk (including extra applied arguments when the component is a function)
      if fn == ``Prod.fst && args.size ≥ 3 then
        let p := args[2]!.consumeMData
        if p.isAppOfArity ``Prod.mk 4 then
          return .done (mkAppN p.getAppArgs[2]! (args.extract 3 args.size))
      if fn == ``Prod.snd && args.size ≥ 3 then
        let p := args[2]!.consumeMData
        if p.isAppOfArity ``Prod.mk 4 then
          return .done (mkAppN p.getAppArgs[3]! (args.extract 3 args.size))
      -- Subtype.val on Subtype.mk
      if fn == ``Subtype.val && args.size == 3 then
        let p := args[2]!.consumeMData
        if p.isAppOfArity ``Subtype.mk 4 then
          return .done p.getAppArgs[2]!
      -- Fin.val on Fin.mk
      if fn == ``Fin.val && args.size == 2 then
        let p := args[1]!.consumeMData
        if p.isAppOfArity ``Fin.mk 3 then
          return .done p.getAppArgs[1]!
      -- Fin.castSucc / Fin.succ on concrete Fin literals
      if fn == ``Fin.castSucc && args.size == 2 then
        if let some n ← evalNatLit? args[0]! then
          if let some k ← evalNatLit? (← mkAppM ``Fin.val #[args[1]!]) then
            if _hlt : k < n + 1 then
              let finTy := mkApp (mkConst ``Fin) (mkNatLit (n + 1))
              if let some v ← try? (mkNumeral finTy k) then
                return .done v
      if fn == ``Fin.succ && args.size == 2 then
        if let some n ← evalNatLit? args[0]! then
          if let some k ← evalNatLit? (← mkAppM ``Fin.val #[args[1]!]) then
            let finTy := mkApp (mkConst ``Fin) (mkNatLit (n + 1))
            if let some v ← try? (mkNumeral finTy (k + 1)) then
              return .done v
      -- Simplify `True ∧ P` and `P ∧ True`
      if fn == ``And && args.size == 2 then
        if args[0]!.consumeMData.isConstOf ``True then return .done args[1]!
        if args[1]!.consumeMData.isConstOf ``True then return .done args[0]!
      -- Simplify `False ∨ P` and `P ∨ False`
      if fn == ``Or && args.size == 2 then
        if args[0]!.consumeMData.isConstOf ``False then return .done args[1]!
        if args[1]!.consumeMData.isConstOf ``False then return .done args[0]!
      -- Simplify `decide P = true` -> `P`
      if fn == ``Eq && args.size == 3 then
        let lhs := args[1]!.consumeMData
        let rhs := args[2]!.consumeMData
        if rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``decide 2 then
          return .done lhs.getAppArgs[0]!
      return .continue)
  Core.betaReduce e

/-- Pretty-print a normalized Lean expression to a crisp single-line mathematical string. -/
def ppMath (cfg : RenderConfig := {}) (extraUnfolds : Array Name := #[]) (e : Expr) : MetaM String := do
  let norm ← normalizeDisplayExpr (cfg.extraPotUnfolds ++ extraUnfolds) e
  withOptions (fun o =>
    o.setBool `pp.explicit false
    |>.setBool `pp.universes false
    |>.setBool `pp.proofs false
    |>.setBool `pp.coercions true
    |>.setBool `pp.notation true
    |>.setBool `pp.funBinderTypes false) do
    let fmt ← Meta.ppExpr norm
    return polishMathString cfg (fmt.pretty 1200)

/-! ## 4. Formatting `Draw`, `accept`, `Finset` Roots, and `Pot` / `AlgPot` -/

/-- Format a challenge distribution `d : Draw Chal`. Returns `none` for `Draw.pure ()`. -/
def ppDrawDist? (cfg : RenderConfig) (dExpr : Expr) : MetaM (Option String) := do
  let d ← consumeSpine dExpr
  let (fn, args) := d.getAppFnArgs
  if fn == ``Drift.Core.Draw.pure && args.size == 2 then
    if ← isUnitType args[0]! then return none
    return some s!"Pure({← ppMath cfg #[] args[1]!})"
  if fn == ``Drift.Core.Draw.uniform && args.size ≥ 1 then
    if ← isUnitType args[0]! then return none
    return some s!"Uniform({← ppMath cfg #[] args[0]!})"
  let s ← ppMath cfg #[] d
  return some s

/-- Format `accept c : Bool` applied to `cVar`, returning `none` if identically `true`. -/
partial def ppAcceptCond? (cfg : RenderConfig) (acceptFn : Expr) (cVar : Expr) : MetaM (Option String) := do
  let app ← normalizeDisplayExpr #[] (mkApp acceptFn cVar)
  let (fn, args) := app.getAppFnArgs
  if fn == ``Bool.not && args.size == 1 then
    let inner := args[0]!.consumeMData
    let (ifn, iargs) := inner.getAppFnArgs
    if ifn == ``decide && iargs.size == 2 then
      let prop := iargs[0]!.consumeMData
      if prop.isAppOfArity ``Eq 3 then
        let eqArgs := prop.getAppArgs
        let neExpr ← mkAppM ``Ne #[eqArgs[1]!, eqArgs[2]!]
        return some (← ppMath cfg #[] neExpr)
      let notExpr := mkApp (mkConst ``Not) prop
      return some (← ppMath cfg #[] notExpr)
  let core :=
    if fn == ``decide && args.size == 2 then args[0]!
    else app
  if fn == ``Bool.and && args.size == 2 then
    let l? ← ppAcceptCond? cfg (← mkLambdaFVars #[] args[0]!) (mkConst ``Unit.unit)
    let r? ← ppAcceptCond? cfg (← mkLambdaFVars #[] args[1]!) (mkConst ``Unit.unit)
    match l?, r? with
    | none, none => return none
    | some l, none => return some l
    | none, some r => return some r
    | some l, some r => return some s!"{l} ∧ {r}"
  let s ← ppMath cfg #[] core
  if s == "true" || s == "True" then return none
  return some s

/-- Format `digests mVar : Finset Digest`, returning `none` if `∅`. -/
def ppNewRoots? (cfg : RenderConfig) (digestsFn : Expr) (mVar : Expr) : MetaM (Option String) := do
  let app ← normalizeDisplayExpr #[] (mkApp digestsFn mVar)
  let s ← ppMath cfg #[] app
  if s == "∅" || s == "{}" || s == "Finset.empty" then return none
  return some s

/-- Unfold list used exclusively when inspecting `Pot` and `AlgPot` wrappers (never unfolds
domain predicates like `stageFoldScore`, `SegmentedCsSatisfies`, `EqSumInv`, `FrobLoopInv`, etc.). -/
private def potWrapperUnfolds : Array Name := #[
  ``Drift.Core.Pot.σ,
  ``Drift.Core.Pot.δ,
  ``Drift.Core.Pot.ofScore,
  ``Drift.Core.Pot.pure,
  ``Drift.Core.Pot.withRisk,
  ``Drift.Core.Pot.bool,
  ``Drift.Core.AlgPot.σ,
  ``Drift.Core.AlgPot.δ,
  ``Drift.Core.AlgPot.bool,
  ``Drift.Core.AlgPot.comap,
  ``Drift.Core.AlgPot.toPot,
  ``Drift.Core.SoundCert.liftEmptyPot
]

/-- Check whether `e` is `if Cond then 1 else 0` (an indicator of `Cond : Prop`), returning `some Cond`. -/
private def matchIndicatorIte? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  let (fn, args) := e.getAppFnArgs
  if fn == ``ite && args.size == 5 then
    let tStr := (← Meta.ppExpr args[3]!).pretty.trimAscii.toString
    let fStr := (← Meta.ppExpr args[4]!).pretty.trimAscii.toString
    if (tStr == "1" || tStr == "(1 : ℝ)") && (fStr == "0" || fStr == "(0 : ℝ)") then
      return some args[1]!
  return none

private def isZeroRealStr (s : String) : Bool :=
  s == "0" || s == "(0 : ℝ)" || s == "0.0"

/-- Extract a structured `PotView` from an `AlgPot Ctx` evaluated at symbolic context `ctxVal`. -/
partial def extractAlgPotView (cfg : RenderConfig) (ctxVal : Expr) (apExpr : Expr) : MetaM PotView := do
  let ap ← consumeSpine apExpr
  let (fn, args) := ap.getAppFnArgs
  if fn == ``Drift.Core.AlgPot.zero then
    return { kind := "zero", headline := "0", sigma := "0", delta := "0", hasRisk := false }
  if fn == ``Drift.Core.AlgPot.accept then
    return { kind := "accept", headline := "1 (accept)", sigma := "1", delta := "0", hasRisk := false }
  if fn == ``Drift.Core.AlgPot.comap && args.size ≥ 4 then
    let g := args[2]!
    let inner := args[3]!
    let ctx' ← Core.betaReduce (mkApp g ctxVal)
    return ← extractAlgPotView cfg ctx' inner
  if fn == ``Drift.Core.AlgPot.bool && args.size ≥ 2 then
    let predExpr ← normalizeDisplayExpr (potWrapperUnfolds ++ cfg.extraPotUnfolds) (mkApp args[1]! ctxVal)
    let pStr ← ppMath cfg potWrapperUnfolds predExpr
    return { kind := "bool", headline := pStr, sigma := s!"1[{pStr}]", delta := "0", hasRisk := false }
  -- General `AlgPot`: project `.σ ctxVal` and `.δ ctxVal`
  let σRaw ← mkAppM ``Drift.Core.AlgPot.σ #[ap, ctxVal]
  let δRaw ← mkAppM ``Drift.Core.AlgPot.δ #[ap, ctxVal]
  let σNorm ← normalizeDisplayExpr (potWrapperUnfolds ++ cfg.extraPotUnfolds) σRaw
  let δStr ← ppMath cfg potWrapperUnfolds δRaw
  let hasRisk := !isZeroRealStr δStr
  if !hasRisk then
    if let some condExpr ← matchIndicatorIte? σNorm then
      let pStr ← ppMath cfg potWrapperUnfolds condExpr
      return { kind := "bool", headline := pStr, sigma := s!"1[{pStr}]", delta := "0", hasRisk := false }
  let σStr ← ppMath cfg potWrapperUnfolds σNorm
  if isZeroRealStr σStr && !hasRisk then
    return { kind := "zero", headline := "0", sigma := "0", delta := "0", hasRisk := false }
  if (σStr == "1" || σStr == "(1 : ℝ)") && !hasRisk then
    return { kind := "accept", headline := "1 (accept)", sigma := "1", delta := "0", hasRisk := false }
  return { kind := "score", headline := σStr, sigma := σStr, delta := δStr, hasRisk := hasRisk }

/-- Extract a structured `PotView` from a `Pot Base` evaluated on symbolic log variable `ℓVar`. -/
partial def extractPotView (cfg : RenderConfig) (ℓVar : Expr) (pExpr : Expr) : MetaM PotView := do
  let mut p ← consumeSpine pExpr
  -- Unfold user-registered thin `Pot` aliases (such as `stageBasePot`, `stageFoldBasePot`, `terminalOpenPM`)
  let (fn0, _) := p.getAppFnArgs
  if cfg.extraPotUnfolds.contains fn0 then
    if let some unf ← unfoldDefinition? p then
      p ← consumeSpine unf
      let (fn1, _) := p.getAppFnArgs
      if cfg.extraPotUnfolds.contains fn1 then
        if let some unf2 ← unfoldDefinition? p then
          p ← consumeSpine unf2
  let (fn, args) := p.getAppFnArgs
  if fn == ``Drift.Core.Pot.zero then
    return { kind := "zero", headline := "0", sigma := "0", delta := "0", hasRisk := false }
  if fn == ``Drift.Core.Pot.accept then
    return { kind := "accept", headline := "1 (accept)", sigma := "1", delta := "0", hasRisk := false }
  if fn == ``Drift.Core.Pot.bool && args.size ≥ 2 then
    let predExpr ← normalizeDisplayExpr (potWrapperUnfolds ++ cfg.extraPotUnfolds) (mkApp args[1]! ℓVar)
    let pStr ← ppMath cfg potWrapperUnfolds predExpr
    return { kind := "bool", headline := pStr, sigma := s!"1[{pStr}]", delta := "0", hasRisk := false }
  if fn == ``Drift.Core.Pot.zeroWhen && args.size ≥ 3 then
    let vStr ← ppMath cfg potWrapperUnfolds (mkApp args[1]! ℓVar)
    let innerPV ← extractPotView cfg ℓVar args[2]!
    if innerPV.kind == "accept" then
      return {
        kind := "bool"
        headline := s!"¬ ({vStr})"
        sigma := s!"1[¬ ({vStr})]"
        delta := "0"
        hasRisk := false
        gateNote := some s!"zeroWhen ({vStr}) Pot.accept"
      }
    let note := match innerPV.gateNote with
      | some g => s!"0 when {vStr} ; {g}"
      | none => s!"0 when {vStr}"
    return { innerPV with kind := "gated", gateNote := some note }
  if (fn == ``Drift.Core.Pot.orBool || fn.toString.endsWith "potOrBool") && args.size ≥ 3 then
    let bStr ← ppMath cfg potWrapperUnfolds (mkApp args[1]! ℓVar)
    let innerPV ← extractPotView cfg ℓVar args[2]!
    let note := match innerPV.gateNote with
      | some g => s!"1 if {bStr} ; {g}"
      | none => s!"1 if {bStr}"
    return { innerPV with kind := "or_bool", gateNote := some note }
  if fn == ``Drift.Core.Pot.frame && args.size ≥ 4 then
    let bStr ← ppMath cfg potWrapperUnfolds (mkApp args[1]! ℓVar)
    let vStr ← ppMath cfg potWrapperUnfolds (mkApp args[2]! ℓVar)
    let innerPV ← extractPotView cfg ℓVar args[3]!
    return { innerPV with kind := "or_bool", gateNote := some s!"1 if {bStr} ; 0 when {vStr}" }
  if fn == ``Drift.Core.AlgPot.toPot && args.size ≥ 4 then
    let ap := args[2]!
    let ctxOf := args[3]!
    let ctxVal ← Core.betaReduce (mkApp ctxOf ℓVar)
    return ← extractAlgPotView cfg ctxVal ap
  if fn == ``Drift.Core.SoundCert.liftEmptyPot && args.size ≥ 2 then
    let emptyLog ← mkAppOptM ``List.nil #[some (← mkAppM ``Drift.Core.Entry #[mkConst ``Drift.Core.Oracles.empty])]
    return ← extractPotView cfg emptyLog args[1]!
  -- General `Pot`: project `.σ ℓVar` and `.δ ℓVar`
  let σRaw ← mkAppM ``Drift.Core.Pot.σ #[p, ℓVar]
  let δRaw ← mkAppM ``Drift.Core.Pot.δ #[p, ℓVar]
  let σNorm ← normalizeDisplayExpr (potWrapperUnfolds ++ cfg.extraPotUnfolds) σRaw
  let δStr ← ppMath cfg potWrapperUnfolds δRaw
  let hasRisk := !isZeroRealStr δStr
  if !hasRisk then
    if let some condExpr ← matchIndicatorIte? σNorm then
      let pStr ← ppMath cfg potWrapperUnfolds condExpr
      return { kind := "bool", headline := pStr, sigma := s!"1[{pStr}]", delta := "0", hasRisk := false }
  let σStr ← ppMath cfg potWrapperUnfolds σNorm
  if isZeroRealStr σStr && !hasRisk then
    return { kind := "zero", headline := "0", sigma := "0", delta := "0", hasRisk := false }
  if (σStr == "1" || σStr == "(1 : ℝ)") && !hasRisk then
    return { kind := "accept", headline := "1 (accept)", sigma := "1", delta := "0", hasRisk := false }
  return { kind := "score", headline := σStr, sigma := σStr, delta := δStr, hasRisk := hasRisk }

end Drift.Render
