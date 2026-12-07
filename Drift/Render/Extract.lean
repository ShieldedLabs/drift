import Lean
import Drift.Core.OtpMask
import Drift.Core.Chained
import Drift.Render.Normalize

/-!
# Compositional AST Extractor for Drift v3 Reductions (`Drift.Render.Extract`)

Walks elaborated Lean 4 `SoundCert`, `MaskCert`, `Interact`, and `MaskPlan` terms in `MetaM`,
preserving their higher-order composition hierarchy (`bind`, `loop`, `dloop`, `zeroWhen`,
`certOrBool`, `ofEmpty`, `otpMask_sound`, `withPinnedApp`) and emitting a flat array of
zoomable `ComponentView` nodes for each `ReductionDoc`.
-/

namespace Drift.Render

open Lean Meta Elab Command

/-! ## 1. Builder State & ID Allocation -/

structure ExtractState where
  cfg : RenderConfig
  components : Array ComponentView := #[]
  usedIds : Std.HashSet String := {}

abbrev ExtractM := StateRefT ExtractState MetaM

private def freshCompId (base : String) : ExtractM String := do
  let st ← get
  let clean := base.replace "." "_" |>.replace " " "_" |>.replace "(" "" |>.replace ")" ""
  if !st.usedIds.contains clean then
    modify fun s => { s with usedIds := s.usedIds.insert clean }
    return clean
  let mut idx := 2
  while st.usedIds.contains s!"{clean}_{idx}" do
    idx := idx + 1
  let chosen := s!"{clean}_{idx}"
  modify fun s => { s with usedIds := s.usedIds.insert chosen }
  return chosen

private def emitComponent (comp : ComponentView) : ExtractM Unit := do
  modify fun s => { s with components := s.components.push comp }

/-! ## 2. Extracting `SoundCert` & `MaskCert` Type Signatures -/

structure SoundCertSig where
  baseOracles : Expr
  digestTy : Expr
  hashSpec : Expr
  retTy : Expr
  inRoots : Expr
  outRoots : Expr
  prePot : Expr
  postPot : Expr
  proto : Expr

/-- Extract the 9 parameters of `SoundCert H inRoots outRoots P Q proto` from `inferType c`. -/
private def getSoundCertSig? (c : Expr) : MetaM (Option SoundCertSig) := do
  let ty ← whnf (← inferType c)
  let (fn, args) := ty.getAppFnArgs
  if fn == ``Drift.Core.SoundCert && args.size == 9 then
    return some {
      baseOracles := args[0]!
      digestTy := args[1]!
      hashSpec := args[2]!
      retTy := args[3]!
      inRoots := args[4]!
      outRoots := args[5]!
      prePot := args[6]!
      postPot := args[7]!
      proto := args[8]!
    }
  return none

structure MaskCertSig where
  ctxTy : Expr
  padsTy : Expr
  wireTy : Expr
  retTy : Expr
  prePot : Expr
  postPot : Expr
  plan : Expr

/-- Extract the 7 parameters of `MaskCert P Q mp` from `inferType mc`. -/
private def getMaskCertSig? (mc : Expr) : MetaM (Option MaskCertSig) := do
  let ty ← whnf (← inferType mc)
  let (fn, args) := ty.getAppFnArgs
  if fn == ``Drift.Core.MaskCert && args.size == 7 then
    return some {
      ctxTy := args[0]!
      padsTy := args[1]!
      wireTy := args[2]!
      retTy := args[3]!
      prePot := args[4]!
      postPot := args[5]!
      plan := args[6]!
    }
  return none

/-! ## 3. Helpers for Detecting Named Sub-Certificates & Trivial Returns -/

private def atomicSoundHelpers : Array Name := #[
  ``Drift.Core.SoundCert.simpleRound,
  ``Drift.Core.SoundCert.boolRound,
  ``Drift.Core.SoundCert.ofGuard,
  ``Drift.Core.SoundCert.merklePathsOpen,
  ``Drift.Core.SoundCert.merkleMultiproofOpen
]

private def atomicMaskHelpers : Array Name := #[
  ``Drift.Core.MaskCert.ofSendDraw,
  ``Drift.Core.MaskCert.ofDraw
]

private def coreSoundCombinators : Array Name := #[
  ``Drift.Core.SoundCert.ret,
  ``Drift.Core.SoundCert.round,
  ``Drift.Core.SoundCert.check,
  ``Drift.Core.SoundCert.conseqPre,
  ``Drift.Core.SoundCert.conseqPost,
  ``Drift.Core.SoundCert.conseq,
  ``Drift.Core.SoundCert.monoIn,
  ``Drift.Core.SoundCert.bind,
  ``Drift.Core.SoundCert.loop,
  ``Drift.Core.SoundCert.dloop,
  ``Drift.Core.SoundCert.zeroWhen,
  ``Drift.Core.SoundCert.orBool,
  ``Drift.Core.SoundCert.frame,
  ``Drift.Core.SoundCert.zeroWhenAuto,
  ``Drift.Core.SoundCert.orBoolAuto,
  ``Drift.Core.SoundCert.frameAuto,
  ``Drift.Core.SoundCert.conseqPreAuto,
  ``Drift.Core.SoundCert.retAuto,
  ``Drift.Core.SoundCert.simpleRoundAuto,
  ``Drift.Core.SoundCert.merklePathsOpenAuto,
  ``Drift.Core.SoundCert.merkleMultiproofOpenAuto,
  ``Drift.Core.SoundCert.ofEmpty,
  ``Drift.Core.MaskCert.otpMask_sound,
  ``Drift.Core.MaskCert.wire_sound,
  ``Drift.Core.MaskCert.toUnmaskedSoundCert
] ++ atomicSoundHelpers

private def coreMaskCombinators : Array Name := #[
  ``Drift.Core.MaskCert.ret,
  ``Drift.Core.MaskCert.draw,
  ``Drift.Core.MaskCert.round,
  ``Drift.Core.MaskCert.reindex,
  ``Drift.Core.MaskCert.comapCtx,
  ``Drift.Core.MaskCert.conseqPre,
  ``Drift.Core.MaskCert.conseqPost,
  ``Drift.Core.MaskCert.bind,
  ``Drift.Core.MaskCert.loop
] ++ atomicMaskHelpers

private def stripOuterParens (s : String) : String :=
  if s.startsWith "(" && s.endsWith ")" && s.length ≥ 2 then
    String.ofList (s.toList.drop 1 |>.take (s.length - 2))
  else s

private def isTrivialEchoRet (retStr : String) (lastMsg? lastChal? : Option String) : Bool :=
  if retStr == "()" then true
  else if some retStr == lastMsg? || some retStr == lastChal? then true
  else match lastMsg?, lastChal? with
    | some m, some c =>
        let cBare := stripOuterParens c
        let mBare := stripOuterParens m
        retStr == s!"({m}, {c})" ||
        retStr == s!"({m}, {cBare})" ||
        retStr == s!"({mBare}, {cBare})" ||
        retStr == s!"{m}, {c}"
    | _, _ => false

private def dropSuffix (s suf : String) : String :=
  if s.endsWith suf then
    String.ofList (s.toList.take (s.length - suf.length))
  else s

private def isMatchAuxName (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn ".match_").length > 1 || (s.splitOn "_match_").length > 1

private partial def unwrapMaskCertCore (mcExpr : Expr) : MetaM Expr := do
  let mc ← consumeSpine mcExpr
  let (fn, args) := mc.getAppFnArgs
  if (fn == ``Drift.Core.MaskCert.reindex ||
      fn == ``Drift.Core.MaskCert.conseqPre ||
      fn == ``Drift.Core.MaskCert.conseqPost ||
      fn.toString.endsWith "maskCert_splitComap" ||
      fn.toString.endsWith "maskCert_mergeComap") && args.size ≥ 1 then
    return ← unwrapMaskCertCore args.back!
  if fn == ``Drift.Core.MaskCert.comapCtx && args.size ≥ 10 then
    return ← unwrapMaskCertCore args[9]!
  return mc

private def maskOutVarHint (mcExpr : Expr) : MetaM Name := do
  let mcInner ← unwrapMaskCertCore mcExpr
  let fnStr := mcInner.getAppFn.constName?.map Name.toString |>.getD ""
  let sig? ← getMaskCertSig? mcExpr
  let protoStr ← match sig? with
    | some s =>
        let mut p ← consumeSpine s.plan
        for _ in [:4] do
          let (pfn, pargs) := p.getAppFnArgs
          if pfn == ``Drift.Core.MaskPlan.comapCtx && pargs.size ≥ 7 then
            p ← consumeSpine pargs[6]!
          else if pfn == ``Drift.Core.MaskPlan.reindex && pargs.size ≥ 8 then
            p ← consumeSpine pargs[7]!
          else break
        pure (p.getAppFn.constName?.map Name.toString |>.getD "")
    | none => pure ""
  let tag := fnStr ++ " " ++ protoStr
  if (tag.splitOn "laneSkip").length > 1 then return `zS
  if (tag.splitOn "eqSumLoop").length > 1 || (tag.splitOn "loop").length > 1 then
    if let some sig := sig? then
      let rStr := (← Meta.ppExpr sig.retTy).pretty
      if (rStr.splitOn "FrobLoopState").length > 1 || (rStr.splitOn "128").length > 1 then
        return `cρ
      else
        return `Sx
  if (tag.splitOn "eqSumRlcTerminal").length > 1 then return `ab_rlc
  if (tag.splitOn "r1csToBit").length > 1 then return `dv
  if (tag.splitOn "frobeniusSwitch").length > 1 || (tag.splitOn "unmaskedInner").length > 1 then
    return `qv
  return `out
/-- Extract a human-friendly short name from a Lean certificate/protocol `Name`. -/
private def humanCompName (decl : Name) : String :=
  let last := decl.getString!
  if last.endsWith "_baseCert" then dropSuffix last "_baseCert"
  else if last.endsWith "_cert" then dropSuffix last "_cert"
  else if last.endsWith "_sound" then dropSuffix last "_sound"
  else last

/-- Try to recover the protocol constant head from `proto : Interact ...` or `mp : MaskPlan ...`. -/
private def headProtoConst? (e : Expr) : MetaM (Option Name) := do
  let mut cur ← consumeSpine e
  for _ in [:4] do
    let (fn, args) := cur.getAppFnArgs
    if fn == ``Drift.Core.MaskPlan.comapCtx && args.size ≥ 7 then
      cur ← consumeSpine args[6]!
    else if fn == ``Drift.Core.MaskPlan.wire && args.size ≥ 6 then
      cur ← consumeSpine args[5]!
    else if fn == ``Drift.Core.MaskPlan.unmasked && args.size ≥ 6 then
      cur ← consumeSpine args[5]!
    else if fn == ``Drift.Core.Interact.ofEmpty && args.size ≥ 3 then
      cur ← consumeSpine args[2]!
    else
      break
  match cur.getAppFn with
  | .const n _ => return some n
  | _ => return none

/-- Extract the binder name hint from a continuation lambda `fun x => ...`, or fallback. -/
private def binderHint (fnExpr : Expr) (fallback : String) : Name :=
  match fnExpr.consumeMData with
  | .lam n _ _ _ => sanitizeBinderName n fallback
  | _ => Name.mkSimple fallback

private def binderHint2 (fnExpr : Expr) (fb1 fb2 : String) : Name × Name :=
  match fnExpr.consumeMData with
  | .lam n1 _ b1 _ =>
    let h1 := sanitizeBinderName n1 fb1
    match b1.consumeMData with
    | .lam n2 _ _ _ => (h1, sanitizeBinderName n2 fb2)
    | _ => (h1, Name.mkSimple fb2)
  | _ => (Name.mkSimple fb1, Name.mkSimple fb2)

/-- Strip `VAlgo.pure`, `Pure.pure`, `VAlgo.lift`, and `decide` from a verifier check expression. -/
private partial def stripCheckExpr (e : Expr) : MetaM Expr := do
  let e ← consumeSpine e
  let (fn, args) := e.getAppFnArgs
  if fn == ``Drift.Core.VAlgo.lift && args.size ≥ 5 then
    return ← stripCheckExpr args[4]!
  if fn == ``Pure.pure && args.size ≥ 4 then
    return ← stripCheckExpr args[3]!
  if fn == ``Drift.Core.VAlgo.pure && args.size ≥ 3 then
    return ← stripCheckExpr args[2]!
  if fn == ``decide && args.size ≥ 2 then
    return ← stripCheckExpr args[0]!
  return e

/-! ## 4. Walking `MaskCert` (`MaskPlan` Algebraic OTP Reductions) -/

mutual

/-- Walk the internal body of a `MaskCert` to collect sequential `FlowItem`s. -/
partial def walkMaskItems
    (parentId : String)
    (selfDecl? : Option Name)
    (ctxVal : Expr)
    (stepIdx : Nat)
    (lastMsg? lastChal? : Option String)
    (mcExpr : Expr) : ExtractM (List FlowItem × Nat) := do
  let cfg := (← get).cfg
  let mc ← consumeSpine mcExpr
  let (fn, args) := mc.getAppFnArgs

  -- 1. Transparent wrappers (`reindex`, `conseqPre`, `conseqPost`, `splitComap`, `mergeComap`)
  if (fn == ``Drift.Core.MaskCert.reindex ||
      fn == ``Drift.Core.MaskCert.conseqPre ||
      fn == ``Drift.Core.MaskCert.conseqPost ||
      fn.toString.endsWith "maskCert_splitComap" ||
      fn.toString.endsWith "maskCert_mergeComap") && args.size ≥ 1 then
    return ← walkMaskItems parentId selfDecl? ctxVal stepIdx lastMsg? lastChal? args.back!

  -- 2. Context pullback `MaskCert.comapCtx g inner`
  if fn == ``Drift.Core.MaskCert.comapCtx && args.size ≥ 10 then
    let g := args[8]!
    let inner := args[9]!
    let ctx' ← liftM <| Core.betaReduce (mkApp g ctxVal)
    return ← walkMaskItems parentId selfDecl? ctx' stepIdx lastMsg? lastChal? inner

  -- 3. Sequential composition `MaskCert.bind` or `maskCert_bindComap`
  if (fn == ``Drift.Core.MaskCert.bind || fn.toString.endsWith "maskCert_bindComap") && args.size ≥ 2 then
    let mc1 := args[args.size - 2]!
    let mc2 := args.back!
    let (items1, nextIdx) ← walkMaskStepOrSub parentId selfDecl? ctxVal stepIdx mc1
    let some sig1 ← liftM <| getMaskCertSig? mc1
      | return (items1, nextIdx)
    let outHint ← liftM <| maskOutVarHint mc1
    return ← StateRefT'.lift (m := MetaM) (pure ()) >>= fun _ => do
      -- Introduce symbolic output `a` of `mc1` and walk `mc2` under `(ctxVal, a)`
      let stBefore ← get
      let ((items2, endIdx), stAfter) ← liftM <|
        withSmartLocalDecl outHint sig1.retTy fun aVar _aStr => do
          let ctx2 ← mkAppM ``Prod.mk #[ctxVal, aVar]
          (walkMaskItems parentId selfDecl? ctx2 nextIdx none none mc2).run stBefore
      set stAfter
      return (items1 ++ items2, endIdx)

  -- 4. Masked loops: `MaskCert.loop` and `maskCert_loopComap`
  if fn == ``Drift.Core.MaskCert.loop && args.size >= 8 then
    let item ← buildMaskLoopSub parentId ctxVal args[0]! args[1]! args[4]! args[7]! mc
    return ([item], stepIdx + 1)
  if fn.toString.endsWith "maskCert_loopComap" && args.size >= 10 then
    let item ← buildMaskLoopSub parentId ctxVal args[1]! args[2]! args[6]! args[9]! mc
    return ([item], stepIdx + 1)

  -- 4b. Unfold compiler-generated pattern-match helpers (`foo.match_1`)
  if isMatchAuxName fn then
    if let some unf ← liftM <| unfoldDefinition? mc then
      let red ← liftM <| whnfCore unf
      return ← walkMaskItems parentId selfDecl? ctxVal stepIdx lastMsg? lastChal? red

  -- 5. Named sub-certificate component (when distinct from `selfDecl?`!)
  let isHelperLeaf := atomicMaskHelpers.contains fn ||
    fn.toString.endsWith "maskCert_boolDraw" ||
    fn.toString.endsWith "maskCert_boolRound"
  if fn != Name.anonymous && !coreMaskCombinators.contains fn && !isHelperLeaf && some fn != selfDecl? then
    if (← getEnv).contains fn then
      let outHint ← liftM <| maskOutVarHint mc
      let subId ← buildMaskComponent (some parentId) (some fn) [] (some outHint) ctxVal mc
      let (postPV?, bindStr?) ← do
        if let some sig ← liftM <| getMaskCertSig? mc then
          liftM <| withSmartLocalDecl outHint sig.retTy fun aVar aStr => do
            let pv ← extractAlgPotView cfg ctxVal (mkApp sig.postPot aVar)
            pure (some pv, if aStr == "()" then none else some aStr)
        else pure (none, none)
      return ([.sub subId bindStr? postPV? none], stepIdx + 1)

  -- 6. Unfold helper leaf constructors (`ofSendDraw`, `ofDraw`, `maskCert_boolDraw`, `maskCert_boolRound`)
  -- or `selfDecl?` itself!
  if isHelperLeaf || some fn == selfDecl? then
    if let some unf ← liftM <| unfoldDefinition? mc then
      return ← walkMaskItems parentId none ctxVal stepIdx lastMsg? lastChal? unf

  -- 7. Primitive `MaskCert` constructors (`ret`, `draw`, `round`)
  match fn with
  | ``Drift.Core.MaskCert.ret =>
      if args.size < 5 then return ([], stepIdx)
      let f := args[4]!
      let retStr ← liftM <| ppMath cfg #[] (mkApp f ctxVal)
      if isTrivialEchoRet retStr lastMsg? lastChal? then
        return ([], stepIdx)
      let step : AtomicStep := {
        index := stepIdx
        kind := "ret"
        isMasked := true
        retExpr := some retStr
        errorBound := some "0"
      }
      return ([.step step], stepIdx + 1)

  | ``Drift.Core.MaskCert.draw =>
      if args.size < 15 then return ([], stepIdx)
      let chalTy := args[1]!
      let dExpr := args[5]!
      let acceptFn := args[6]!
      let epsExpr := args[10]!
      let pmFn := args[12]!
      let hcont := args[14]!
      let cHint := binderHint hcont "c"
      let drawStr? ← liftM <| ppDrawDist? cfg dExpr
      let epsStr ← liftM <| ppMath cfg #[] epsExpr
      let stBefore ← get
      let ((restItems, endIdx), stAfter) ← liftM <|
        withSmartLocalDecl cHint chalTy fun cVar cStr => do
          let accStr? ← ppAcceptCond? cfg acceptFn cVar
          let midPV ← extractAlgPotView cfg ctxVal (mkApp pmFn cVar)
          let thisStep : AtomicStep := {
            index := stepIdx
            kind := "draw"
            isMasked := false
            chalVar := some cStr
            chalDraw := drawStr?
            acceptCond := accStr?
            errorBound := some epsStr
            postPot := some midPV
          }
          let ((more, fIdx), st') ←
            (walkMaskItems parentId none ctxVal (stepIdx + 1) none (some cStr) (mkApp hcont cVar)).run stBefore
          return ((.step thisStep :: more, fIdx), st')
      set stAfter
      return (restItems, endIdx)

  | ``Drift.Core.MaskCert.round =>
      if args.size < 21 then return ([], stepIdx)
      let msgTy := args[1]!
      let chalTy := args[2]!
      let dExpr := args[6]!
      let acceptFn := args[7]!
      let restPlan := args[10]!
      let epsExpr := args[13]!
      let pmFn := args[15]!
      let dmsgFn := args[16]!
      let hcont := args[20]!
      let cHint := binderHint hcont "c"
      -- Try to get a nice message variable name from `restPlan` or type
      let mHint : Name ← liftM do
        let mTyStr ← ppMath cfg #[] msgTy
        if (mTyStr.splitOn "63").length > 1 then pure `m_skip
        else if mTyStr == "F × F" then
          let cName := cHint.toString
          if cName.startsWith "x" then pure `G
          else pure `ab
        else if mTyStr == "F" then pure `t_i
        else pure (binderHint restPlan "m")
      let msgTyStr ← liftM <| ppMath cfg #[] msgTy
      let drawStr? ← liftM <| ppDrawDist? cfg dExpr
      let epsStr ← liftM <| ppMath cfg #[] epsExpr
      let stBefore ← get
      let ((restItems, endIdx), stAfter) ← liftM <|
        withSmartLocalDecl mHint msgTy fun mVar mStr =>
          withSmartLocalDecl cHint chalTy fun cVar cStr => do
            let ctxNext ← mkAppM ``Prod.mk #[ctxVal, mVar]
            let accStr? ← ppAcceptCond? cfg acceptFn cVar
            let midPV ← extractAlgPotView cfg ctxNext (mkApp pmFn cVar)
            let dmsgStr ← ppMath cfg #[] (mkApp2 dmsgFn ctxVal mVar)
            let dmsgOpt := if dmsgStr == "0" || dmsgStr == "(0 : ℝ)" then none else some dmsgStr
            let thisStep : AtomicStep := {
              index := stepIdx
              kind := "round"
              isMasked := true
              msgVar := some mStr
              msgType := some msgTyStr
              chalVar := some cStr
              chalDraw := drawStr?
              acceptCond := accStr?
              errorBound := some epsStr
              msgRisk := dmsgOpt
              postPot := some midPV
            }
            let ((more, fIdx), st') ←
              (walkMaskItems parentId none ctxNext (stepIdx + 1) (some mStr) (some cStr) (mkApp hcont cVar)).run stBefore
            return ((.step thisStep :: more, fIdx), st')
      set stAfter
      return (restItems, endIdx)

  | _ =>
      -- Fallback: try `whnfCore` once in case a reducible match blocked progress
      let w ← liftM <| whnfCore mc
      if w != mc then
        walkMaskItems parentId selfDecl? ctxVal stepIdx lastMsg? lastChal? w
      else
        return ([], stepIdx)

/-- Walk the left side of a `MaskCert.bind` — keeping named sub-certificates as `.sub` items! -/
partial def walkMaskStepOrSub
    (parentId : String)
    (selfDecl? : Option Name)
    (ctxVal : Expr)
    (stepIdx : Nat)
    (mcExpr : Expr) : ExtractM (List FlowItem × Nat) := do
  walkMaskItems parentId selfDecl? ctxVal stepIdx none none mcExpr

/-- Build a zoomable loop `ComponentView` for `MaskPlan.loop n`. -/
partial def buildMaskLoopSub
    (parentId : String)
    (ctxVal : Expr)
    (_ctxTy sTy nExpr mcStep fullMc : Expr) : ExtractM FlowItem := do
  let cfg := (← get).cfg
  let nStr ← liftM <| ppMath cfg #[] nExpr
  let compId ← freshCompId s!"{parentId}/loop_{nStr}"
  let some sig ← liftM <| getMaskCertSig? fullMc
    | return .sub compId none none none
  let prePV ← liftM <| extractAlgPotView cfg ctxVal sig.prePot
  let retStr ← liftM <| ppMath cfg #[] sig.retTy
  let outHint : Name :=
    if (retStr.splitOn "FrobLoopState").length > 1 || (retStr.splitOn "128").length > 1 then `cρ
    else `Sx
  let (postPV, bindStr?) ← liftM <| withSmartLocalDecl outHint sig.retTy fun sFinal bStr => do
    let pv ← extractAlgPotView cfg ctxVal (mkApp sig.postPot sFinal)
    pure (pv, if bStr == "()" then none else some bStr)
  let padsStr ← liftM <| ppMath cfg #[] sig.padsTy
  let wireStr ← liftM <| ppMath cfg #[] sig.wireTy
  let rHint := binderHint mcStep "r"
  let finNTy := mkApp (mkConst ``Fin) nExpr
  let ctxFst ← liftM <| mkAppM ``Prod.fst #[ctxVal]
  let stBefore ← get
  let ((loopItems, loopDecl?, loopSrc?), stAfter) ← liftM <|
    withSmartLocalDecl rHint finNTy fun rVar rStr =>
      withSmartLocalDecl `st sTy fun sVar _sStr => do
        let loopCtx ← mkAppM ``Prod.mk #[ctxFst, sVar]
        let stepCert ← consumeSpine (mkApp mcStep rVar)
        let stepFn := stepCert.getAppFn.constName?
        let src? ← match stepFn with | some d => findSourceFile? d | none => pure none
        -- Unfold the step cert inside the loop body so clicking the loop directly shows the round!
        let ((items, _), st') ←
          (walkMaskItems compId stepFn loopCtx 1 none none stepCert).run
            { stBefore with components := stBefore.components }
        let _ := rStr
        return ((items, stepFn, src?), st')
  set stAfter
  let loopTitle := match loopDecl? with
    | some d => s!"{humanCompName d} (× {nStr} rounds)"
    | none => s!"MaskPlan.loop ({nStr} rounds)"
  let comp : ComponentView := {
    id := compId
    parentId := some parentId
    name := loopTitle
    declName := none
    certDeclName := loopDecl?.map (cleanDeclNameStr ∘ Name.toString)
    sourceFile := loopSrc?
    layer := "Loop"
    combinator := some s!"MaskPlan.loop {nStr}"
    frames := [{ kind := "loop", label := s!"Loop × {nStr}", detail := s!"Iterates for r : Fin {nStr} with flat pads ({padsStr})" }]
    oracles := "MaskPlan (oracle-free, additive OTP)"
    returnBinding := bindStr?
    returnType := retStr
    padsType := some padsStr
    wireType := some wireStr
    prePot := prePV
    postPot := postPV
    items := loopItems
  }
  -- Prepend `comp` before any children emitted during `loopItems`? Actually we reorder top-down at the end!
  emitComponent comp
  return .sub compId bindStr? (some postPV) none

/-- Build and emit a `ComponentView` for a named `MaskCert` node. -/
partial def buildMaskComponent
    (parentId? : Option String)
    (certDecl? : Option Name)
    (extraFrames : List FrameBadge)
    (outHint? : Option Name)
    (ctxVal : Expr)
    (mcExpr : Expr) : ExtractM String := do
  let cfg := (← get).cfg
  let some sig ← liftM <| getMaskCertSig? mcExpr
    | return "unknown_mask"
  let protoDecl? ← liftM <| headProtoConst? sig.plan
  let baseName := match protoDecl?, certDecl? with
    | some pd, _ => humanCompName pd
    | none, some cd => humanCompName cd
    | none, none => "maskPlan"
  let idPrefix := match parentId? with
    | some pid => s!"{pid}/{baseName}"
    | none => baseName
  let compId ← freshCompId idPrefix
  let prePV ← liftM <| extractAlgPotView cfg ctxVal sig.prePot
  let outHint ← match outHint? with
    | some h => pure h
    | none => liftM <| maskOutVarHint mcExpr
  let (postPV, bindStr?) ← liftM <| withSmartLocalDecl outHint sig.retTy fun aVar bStr => do
    let pv ← extractAlgPotView cfg ctxVal (mkApp sig.postPot aVar)
    pure (pv, if bStr == "()" then none else some bStr)
  let padsStr ← liftM <| ppMath cfg #[] sig.padsTy
  let wireStr ← liftM <| ppMath cfg #[] sig.wireTy
  let retStr ← liftM <| ppMath cfg #[] sig.retTy
  let srcFile? ← liftM do
    match protoDecl? with
    | some pd => findSourceFile? pd
    | none => match certDecl? with | some cd => findSourceFile? cd | none => pure none
  let (items, _) ← walkMaskItems compId certDecl? ctxVal 1 none none mcExpr
  let comp : ComponentView := {
    id := compId
    parentId := parentId?
    name := baseName
    declName := protoDecl?.map (cleanDeclNameStr ∘ Name.toString)
    certDeclName := certDecl?.map (cleanDeclNameStr ∘ Name.toString)
    sourceFile := srcFile?
    layer := if extraFrames.any (·.kind == "otpMask") then "OtpMask.wire" else "MaskPlan"
    combinator := if extraFrames.any (·.kind == "otpMask") then some "MaskCert.otpMask_sound" else some "MaskPlan"
    frames := extraFrames
    oracles := "MaskPlan (oracle-free, pad-oblivious)"
    returnBinding := bindStr?
    returnType := retStr
    padsType := some padsStr
    wireType := some wireStr
    prePot := prePV
    postPot := postPV
    items := items
  }
  emitComponent comp
  return compId

end

/-! ## 5. Walking `SoundCert` (`Interact` Oracle Reductions & Compositions) -/

mutual

/-- Walk a `SoundCert` term to collect sequential `FlowItem`s inside `parentId`. -/
partial def walkSoundItems
    (parentId : String)
    (selfDecl? : Option Name)
    (ℓVar : Expr)
    (accFrames : List FrameBadge)
    (bindingHint? : Option String)
    (stepIdx : Nat)
    (lastMsg? lastChal? : Option String)
    (scExpr : Expr) : ExtractM (List FlowItem × Nat) := do
  let cfg := (← get).cfg
  let sc ← consumeSpine scExpr
  let (fn, args) := sc.getAppFnArgs

  -- 1. Transparent consequence / monotonicity wrappers
  if (fn == ``Drift.Core.SoundCert.conseqPre ||
      fn == ``Drift.Core.SoundCert.conseqPost ||
      fn == ``Drift.Core.SoundCert.conseq ||
      fn == ``Drift.Core.SoundCert.conseqPreAuto ||
      fn == ``Drift.Core.SoundCert.monoIn) && args.size ≥ 1 then
    return ← walkSoundItems parentId selfDecl? ℓVar accFrames bindingHint? stepIdx lastMsg? lastChal? args.back!

  -- 2. Potential framing combinators (`zeroWhen`, `orBool`, `frame`, `certOrBool`, `ofEmpty`)
  if (fn == ``Drift.Core.SoundCert.zeroWhen || fn == ``Drift.Core.SoundCert.zeroWhenAuto) && args.size ≥ 3 then
    let vExpr := args[args.size - 3]!
    let vStr ← liftM <| ppMath cfg #[] (mkApp vExpr ℓVar)
    let badge : FrameBadge := {
      kind := "zeroWhen"
      label := "zeroWhen Gate"
      detail := s!"Potential gated to 0 whenever {vStr}"
    }
    return ← walkSoundItems parentId selfDecl? ℓVar (accFrames ++ [badge]) bindingHint? stepIdx lastMsg? lastChal? args.back!

  if (fn == ``Drift.Core.SoundCert.orBool || fn == ``Drift.Core.SoundCert.orBoolAuto ||
      fn.toString.endsWith "certOrBool") && args.size ≥ 3 then
    let bExpr := args[args.size - 3]!
    let bStr ← liftM <| ppMath cfg #[] (mkApp bExpr ℓVar)
    let badge : FrameBadge := {
      kind := "orBool"
      label := "orBool Envelope"
      detail := s!"Carries frozen collision/bad-event indicator 1[{bStr}]"
    }
    return ← walkSoundItems parentId selfDecl? ℓVar (accFrames ++ [badge]) bindingHint? stepIdx lastMsg? lastChal? args.back!

  if (fn == ``Drift.Core.SoundCert.frame || fn == ``Drift.Core.SoundCert.frameAuto) && args.size ≥ 5 then
    let bExpr := args[args.size - 5]!
    let vExpr := args[args.size - 4]!
    let bStr ← liftM <| ppMath cfg #[] (mkApp bExpr ℓVar)
    let vStr ← liftM <| ppMath cfg #[] (mkApp vExpr ℓVar)
    let bBadge : FrameBadge := {
      kind := "orBool"
      label := "orBool Envelope"
      detail := s!"Carries frozen collision/bad-event indicator 1[{bStr}]"
    }
    let vBadge : FrameBadge := {
      kind := "zeroWhen"
      label := "zeroWhen Gate"
      detail := s!"Potential gated to 0 whenever {vStr}"
    }
    return ← walkSoundItems parentId selfDecl? ℓVar (accFrames ++ [bBadge, vBadge]) bindingHint? stepIdx lastMsg? lastChal? args.back!

  if fn == ``Drift.Core.SoundCert.ofEmpty && args.size ≥ 1 then
    let badge : FrameBadge := {
      kind := "ofEmpty"
      label := "ofEmpty Lift"
      detail := "PCS-free Oracles.empty reduction lifted into Base oracles"
    }
    let emptyLog ← liftM <| mkAppOptM ``List.nil #[some (← mkAppM ``Drift.Core.Entry #[mkConst ``Drift.Core.Oracles.empty])]
    return ← walkSoundItems parentId selfDecl? emptyLog (accFrames ++ [badge]) bindingHint? stepIdx lastMsg? lastChal? args.back!

  -- 3. White-box OTP Masking Bridge (`MaskCert.otpMask_sound` / `wire_sound` / `toUnmaskedSoundCert`)
  if fn == ``Drift.Core.MaskCert.otpMask_sound && args.size ≥ 16 then
    let mc := args[11]!
    let witOf := args[12]!
    let padOf := args[13]!
    let witVal ← liftM <| Core.betaReduce (mkApp witOf ℓVar)
    let witStr ← liftM <| ppMath cfg #[] witVal
    let padStr ← liftM <| ppMath cfg #[] (mkApp padOf ℓVar)
    let otpBadge : FrameBadge := {
      kind := "otpMask"
      label := "OTP Wire Handler (otpMask_sound)"
      detail := s!"wit := {witStr} ; pads := {padStr} (0 error overhead)"
    }
    let mcClean ← liftM <| consumeSpine mc
    let mcDecl? := mcClean.getAppFn.constName?
    let subId ← buildMaskComponent (some parentId) mcDecl? (accFrames ++ [otpBadge]) none witVal mcClean
    let postPV? ← do
      if let some sig ← liftM <| getSoundCertSig? sc then
        let pv ← liftM <| withSmartLocalDecl `w sig.retTy fun wVar _ =>
          extractPotView cfg ℓVar (mkApp sig.postPot wVar)
        pure (some pv)
      else pure none
    return ([.sub subId bindingHint? postPV? none], stepIdx + 1)

  if fn == ``Drift.Core.MaskCert.toUnmaskedSoundCert && args.size ≥ 13 then
    let ctxVal := args[11]!
    let mc := args[12]!
    let mcClean ← liftM <| consumeSpine mc
    let mcDecl? := mcClean.getAppFn.constName?
    let subId ← buildMaskComponent (some parentId) mcDecl? accFrames none ctxVal mcClean
    return ([.sub subId bindingHint? none none], stepIdx + 1)

  -- 4. Sequential monadic composition `SoundCert.bind cm cf`
  if fn == ``Drift.Core.SoundCert.bind && args.size ≥ 2 then
    let cm := args[args.size - 2]!
    let cf := args.back!
    let some sigM ← liftM <| getSoundCertSig? cm
      | return ([], stepIdx)
    let aHint := binderHint cf "x"
    let bindVarStr? ← liftM do
      if ← isUnitType sigM.retTy then pure none
      else pure (some aHint.toString)
    let (items1, nextIdx) ← walkSoundItems parentId selfDecl? ℓVar accFrames bindVarStr? stepIdx none none cm
    let stBefore ← get
    let ((items2, endIdx), stAfter) ← liftM <|
      withSmartLocalDecl aHint sigM.retTy fun aVar aStr => do
        let cfApp ← Core.betaReduce (mkApp cf aVar)
        (walkSoundItems parentId selfDecl? ℓVar [] none nextIdx none (some aStr) cfApp).run stBefore
    set stAfter
    return (items1 ++ items2, endIdx)

  -- 5. Loops (`SoundCert.loop` and `SoundCert.dloop`)
  if fn == ``Drift.Core.SoundCert.loop && args.size ≥ 11 then
    let item ← buildSoundLoopSub parentId ℓVar accFrames bindingHint? false args[3]! args[4]! args[9]! sc
    return ([item], stepIdx + 1)

  if fn == ``Drift.Core.SoundCert.dloop && args.size ≥ 11 then
    let item ← buildSoundLoopSub parentId ℓVar accFrames bindingHint? true args[3]! args[9]! args[8]! sc
    return ([item], stepIdx + 1)

  -- 6. Recursive stage runner helper `proveStagesAux_cert`: unfold + `whnfCore` so concrete
  -- stages flatten cleanly into sequential stage components inside `proveStages`!
  if fn.toString.endsWith "proveStagesAux_cert" then
    if let some unf ← liftM <| unfoldDefinition? sc then
      let red ← liftM <| whnfCore unf
      return ← walkSoundItems parentId selfDecl? ℓVar accFrames bindingHint? stepIdx lastMsg? lastChal? red

  -- 7. Transparent higher-order orchestrator `withPinnedApp_sound` or pattern-match helpers:
  if fn.toString.endsWith "withPinnedApp_sound" || isMatchAuxName fn then
    if let some unf ← liftM <| unfoldDefinition? sc then
      let red ← liftM <| whnfCore unf
      return ← walkSoundItems parentId selfDecl? ℓVar accFrames bindingHint? stepIdx lastMsg? lastChal? red

  -- 8. Named sub-certificate component (when distinct from `selfDecl?`!)
  let isAtomicHelper := atomicSoundHelpers.contains fn
  if fn != Name.anonymous && !coreSoundCombinators.contains fn && !isAtomicHelper && some fn != selfDecl? then
    if (← getEnv).contains fn then
      let subId ← buildSoundComponent (some parentId) (some fn) accFrames bindingHint? ℓVar sc
      let (postPV?, postRoots?) ← do
        if let some sig ← liftM <| getSoundCertSig? sc then
          let bName := Name.mkSimple (bindingHint?.getD "out")
          liftM <| withSmartLocalDecl bName sig.retTy fun aVar _ => do
            let pv ← extractPotView cfg ℓVar (mkApp sig.postPot aVar)
            let rStr ← ppMath cfg #[] (mkApp sig.outRoots aVar)
            pure (some pv, some rStr)
        else pure (none, none)
      return ([.sub subId bindingHint? postPV? postRoots?], stepIdx + 1)

  -- 9. Unfold `selfDecl?` or atomic `SoundCert` helpers (`simpleRound`, `boolRound`, `ofGuard`, `merkle*Open`)
  if isAtomicHelper || some fn == selfDecl? then
    if let some unf ← liftM <| unfoldDefinition? sc then
      return ← walkSoundItems parentId none ℓVar accFrames bindingHint? stepIdx lastMsg? lastChal? unf

  -- 10. Primitive `SoundCert` constructors (`ret`, `round`, `check`)
  match fn with
  | ``Drift.Core.SoundCert.ret =>
      if args.size < 9 then return ([], stepIdx)
      let retVal := args[8]!
      let retStr ← liftM <| ppMath cfg #[] retVal
      if isTrivialEchoRet retStr lastMsg? lastChal? then
        return ([], stepIdx)
      let postPV? ← do
        if let some sig ← liftM <| getSoundCertSig? sc then
          let pv ← liftM <| extractPotView cfg ℓVar (mkApp sig.postPot retVal)
          pure (some pv)
        else pure none
      let step : AtomicStep := {
        index := stepIdx
        kind := "ret"
        retExpr := some retStr
        errorBound := some "0"
        postPot := postPV?
      }
      return ([.step step], stepIdx + 1)

  | ``Drift.Core.SoundCert.round =>
      if args.size < 24 then return ([], stepIdx)
      let msgTy := args[3]!
      let chalTy := args[4]!
      let dExpr := args[10]!
      let acceptFn := args[11]!
      let epsExpr := args[13]!
      let digestsFn := args[15]!
      let pmFn := args[16]!
      let dmsgFn := args[17]!
      let hcont := args[23]!
      let isUnitMsg ← liftM <| isUnitType msgTy
      let isUnitChal ← liftM <| isUnitType chalTy
      let (mHint, cHint) := binderHint2 hcont "m" "c"
      let msgTyStr? ← if isUnitMsg then pure none else some <$> liftM (ppMath cfg #[] msgTy)
      let drawStr? ← if isUnitChal then pure none else liftM (ppDrawDist? cfg dExpr)
      let epsStr ← liftM <| ppMath cfg #[] epsExpr
      let kind :=
        if isUnitMsg then "draw"
        else if isUnitChal then "absorb"
        else "round"
      let stBefore ← get
      let ((restItems, endIdx), stAfter) ← liftM <|
        withSmartLocalDecl mHint msgTy fun mVar mStr =>
          withSmartLocalDecl cHint chalTy fun cVar cStr => do
            let accStr? ← if isUnitChal then pure none else ppAcceptCond? cfg acceptFn cVar
            let newRoots? ← if isUnitMsg then pure none else ppNewRoots? cfg digestsFn mVar
            let midPV ← extractPotView cfg ℓVar (mkApp2 pmFn mVar cVar)
            let dmsgStr ← ppMath cfg #[] (mkApp2 dmsgFn ℓVar mVar)
            let dmsgOpt := if dmsgStr == "0" || dmsgStr == "(0 : ℝ)" then none else some dmsgStr
            let postRoots? ← do
              match newRoots? with
              | some nr =>
                  if let some sig ← getSoundCertSig? sc then
                    let ir ← ppMath cfg #[] sig.inRoots
                    if ir == "∅" || ir == "{}" then pure (some nr)
                    else pure (some s!"{ir} ∪ {nr}")
                  else pure (some nr)
              | none => pure none
            let thisStep : AtomicStep := {
              index := stepIdx
              kind := kind
              isMasked := false
              msgVar := if isUnitMsg then none else some mStr
              msgType := msgTyStr?
              newRoots := newRoots?
              chalVar := if isUnitChal then none else some cStr
              chalDraw := drawStr?
              acceptCond := accStr?
              errorBound := some epsStr
              msgRisk := dmsgOpt
              postPot := some midPV
              postRoots := postRoots?
            }
            let contCert ← Core.betaReduce (mkApp2 hcont mVar cVar)
            let ((more, fIdx), st') ←
              (walkSoundItems parentId none ℓVar accFrames none (stepIdx + 1)
                (if isUnitMsg then none else some mStr)
                (if isUnitChal then none else some cStr)
                contCert).run stBefore
            return ((.step thisStep :: more, fIdx), st')
      set stAfter
      return (restItems, endIdx)

  | ``Drift.Core.SoundCert.check =>
      if args.size < 16 then return ([], stepIdx)
      let auxTy := args[3]!
      let chkFn := args[9]!
      let pmExpr := args[11]!
      let hcont := args[15]!
      let isGuard ← liftM <| isUnitType auxTy
      let aHint := binderHint chkFn "aux"
      let auxTyStr? ← if isGuard then pure none else some <$> liftM (ppMath cfg #[] auxTy)
      let midPV ← liftM <| extractPotView cfg ℓVar pmExpr
      let chkStr ← liftM <|
        withSmartLocalDecl aHint auxTy fun auxVar _ => do
          let body ← stripCheckExpr (mkApp chkFn auxVar)
          ppMath cfg #[] body
      let thisStep : AtomicStep := {
        index := stepIdx
        kind := if isGuard then "guard" else "untracked"
        auxType := auxTyStr?
        checkExpr := some chkStr
        errorBound := some "0"
        postPot := some midPV
      }
      let (more, endIdx) ← walkSoundItems parentId none ℓVar accFrames none (stepIdx + 1) none none hcont
      return (.step thisStep :: more, endIdx)

  | _ =>
      let w ← liftM <| whnfCore sc
      if w != sc then
        walkSoundItems parentId selfDecl? ℓVar accFrames bindingHint? stepIdx lastMsg? lastChal? w
      else
        return ([], stepIdx)

/-- Build a zoomable loop component for `SoundCert.loop` or `SoundCert.dloop`. -/
partial def buildSoundLoopSub
    (parentId : String)
    (ℓVar : Expr)
    (accFrames : List FrameBadge)
    (bindingHint? : Option String)
    (isDep : Bool)
    (stateFam nExpr hstep fullSc : Expr) : ExtractM FlowItem := do
  let cfg := (← get).cfg
  let nStr ← liftM <| ppMath cfg #[] nExpr
  let tag := if isDep then "dloop" else "loop"
  let compId ← freshCompId s!"{parentId}/{tag}_{nStr}"
  let some sig ← liftM <| getSoundCertSig? fullSc
    | return .sub compId bindingHint? none none
  let prePV ← liftM <| extractPotView cfg ℓVar sig.prePot
  let postPV ← liftM <| withSmartLocalDecl `out sig.retTy fun aVar _ =>
    extractPotView cfg ℓVar (mkApp sig.postPot aVar)
  let inRootsStr ← liftM <| ppMath cfg #[] sig.inRoots
  let outRootsStr ← liftM <| withSmartLocalDecl `out sig.retTy fun aVar _ =>
    ppMath cfg #[] (mkApp sig.outRoots aVar)
  let oraclesStr ← liftM <| ppMath cfg #[] sig.baseOracles
  let retStr ← liftM <| ppMath cfg #[] sig.retTy
  let stBefore ← get
  let ((loopItems, stepDecl?, stepSrc?), stAfter) ← liftM do
    if isDep then
      let mHint := binderHint hstep "m"
      withLocalDeclD mHint (mkConst ``Nat) fun mVar => do
        let mSucc ← mkAppM ``HAdd.hAdd #[mVar, mkNatLit 1]
        let stateTy ← Core.betaReduce (mkApp stateFam mSucc)
        withSmartLocalDecl `state stateTy fun sVar _ => do
          let stepCert ← consumeSpine (mkApp2 hstep mVar sVar)
          let stepFn := stepCert.getAppFn.constName?
          let src? ← match stepFn with | some d => findSourceFile? d | none => pure none
          -- Keep `virtualFoldRound` as a named sub-component OR inline its 2 moves directly;
          -- inlining `stepFn` inside the dloop component lets 1 click on `virtualStageChain` show
          -- OR lets `virtualFoldRound` itself be clicked! Wait: let's check: if `stepFn` is named
          -- (like `virtualFoldRound_baseCert`), making `stepFn` a clickable child OR showing its
          -- body? Even better: `virtualStageChain` already wraps `dloop`! Inside `dloop`, showing
          -- `virtualFoldRound`'s 2 moves directly avoids an extra empty wrapper click!
          let ((items, _), st') ←
            (walkSoundItems compId stepFn ℓVar [] none 1 none none stepCert).run stBefore
          return ((items, stepFn, src?), st')
    else
      let iHint := binderHint hstep "i"
      let finNTy := mkApp (mkConst ``Fin) nExpr
      withSmartLocalDecl iHint finNTy fun iVar _ =>
        withSmartLocalDecl `state stateFam fun sVar _ => do
          let stepCert ← consumeSpine (mkApp2 hstep iVar sVar)
          let stepFn := stepCert.getAppFn.constName?
          let src? ← match stepFn with | some d => findSourceFile? d | none => pure none
          let ((items, _), st') ←
            (walkSoundItems compId stepFn ℓVar [] none 1 none none stepCert).run stBefore
          return ((items, stepFn, src?), st')
  set stAfter
  let loopName := match stepDecl? with
    | some d =>
        let nm := humanCompName d
        if isDep then s!"{nm} (dloop × {nStr})" else s!"{nm} (loop × {nStr})"
    | none =>
        if isDep then s!"Interact.dloop ({nStr} rounds)" else s!"Interact.loop ({nStr} rounds)"
  let loopBadge : FrameBadge := {
    kind := tag
    label := if isDep then s!"dloop × {nStr}" else s!"loop × {nStr}"
    detail := if isDep
      then s!"Dependently-indexed folding loop stepping m : {nStr} → 0 with zero type casts"
      else s!"Fixed-state loop across {nStr} rounds"
  }
  let comp : ComponentView := {
    id := compId
    parentId := some parentId
    name := loopName
    certDeclName := stepDecl?.map (cleanDeclNameStr ∘ Name.toString)
    sourceFile := stepSrc?
    layer := tag
    combinator := some (if isDep then s!"Interact.dloop ({nStr})" else s!"Interact.loop ({nStr})")
    frames := accFrames ++ [loopBadge]
    oracles := oraclesStr
    returnBinding := bindingHint?
    returnType := retStr
    inRoots := some inRootsStr
    outRoots := some outRootsStr
    prePot := prePV
    postPot := postPV
    items := loopItems
  }
  emitComponent comp
  return .sub compId bindingHint? (some postPV) (some outRootsStr)

/-- Build and emit a `ComponentView` for a `SoundCert` reduction (root or nested sub-reduction). -/
partial def buildSoundComponent
    (parentId? : Option String)
    (certDecl? : Option Name)
    (extraFrames : List FrameBadge)
    (bindingHint? : Option String)
    (ℓVar : Expr)
    (scExpr : Expr) : ExtractM String := do
  let cfg := (← get).cfg
  let some sig ← liftM <| getSoundCertSig? scExpr
    | return "unknown_sound"
  let protoDecl? ← liftM <| headProtoConst? sig.proto
  let rawBaseName := match protoDecl?, certDecl? with
    | some pd, _ => humanCompName pd
    | none, some cd => humanCompName cd
    | none, none => "reduction"
  -- Disambiguate stage index if present in `sig.proto` (e.g. `stages 0` vs `stages 1`)
  let protoStr ← liftM <| ppMath cfg #[] sig.proto
  let baseName :=
    if rawBaseName == "virtualStageChain" then
      if (protoStr.splitOn "stages 0").length > 1 then "virtualStageChain (Stage 0)"
      else if (protoStr.splitOn "stages 1").length > 1 then "virtualStageChain (Stage 1)"
      else rawBaseName
    else if rawBaseName == "stageLink" then
      if (protoStr.splitOn " 0 ").length > 1 then "stageLink (Stage 0 → 1)"
      else rawBaseName
    else if rawBaseName == "terminalOpen" then
      if (protoStr.splitOn " 1 ").length > 1 then "terminalOpen (Stage 1)"
      else rawBaseName
    else rawBaseName
  let idPrefix := match parentId? with
    | some pid => s!"{pid}/{rawBaseName}"
    | none => rawBaseName
  let compId ← freshCompId idPrefix
  let prePV ← liftM <| extractPotView cfg ℓVar sig.prePot
  let defaultOut := if rawBaseName == "virtualStageChain" then "fstate" else "out"
  let bName := Name.mkSimple (bindingHint?.getD defaultOut)
  let (postPV, outRootsStr) ← liftM <| withSmartLocalDecl bName sig.retTy fun aVar _ => do
    let pv ← extractPotView cfg ℓVar (mkApp sig.postPot aVar)
    let rStr ← ppMath cfg #[] (mkApp sig.outRoots aVar)
    pure (pv, rStr)
  let inRootsStr ← liftM <| ppMath cfg #[] sig.inRoots
  let oraclesStr ← liftM <| ppMath cfg #[] sig.baseOracles
  let retStr ← liftM <| ppMath cfg #[] sig.retTy
  let srcFile? ← liftM do
    match protoDecl? with
    | some pd => findSourceFile? pd
    | none => match certDecl? with | some cd => findSourceFile? cd | none => pure none

  -- Note: If `virtualStageChain_baseCert` unfolds directly to `SoundCert.dloop`, inline the
  -- `dloop` body directly into `virtualStageChain` so clicking `virtualStageChain` immediately
  -- shows the 2-move `virtualFoldRound` without a redundant double-click!
  let (items, combLabel?) ← do
    if rawBaseName == "virtualStageChain" then
      let mut cand := scExpr
      for _ in [:2] do
        let cClean ← liftM <| consumeSpine cand
        if cClean.getAppFn.constName? == some ``Drift.Core.SoundCert.dloop then
          cand := cClean
          break
        if let some u ← liftM <| unfoldDefinition? cClean then
          cand := u
      let unfClean ← liftM <| consumeSpine cand
      let (ufn, uargs) := unfClean.getAppFnArgs
      if ufn == ``Drift.Core.SoundCert.dloop && uargs.size ≥ 11 then
        let nStr ← liftM <| ppMath cfg #[] uargs[9]!
        let hstep := uargs[8]!
        let stateFam := uargs[3]!
        let stBefore ← get
        let (dItems, stAfter) ← liftM <|
          withLocalDeclD `m (mkConst ``Nat) fun mVar => do
            let mSucc ← mkAppM ``HAdd.hAdd #[mVar, mkNatLit 1]
            let stateTy ← Core.betaReduce (mkApp stateFam mSucc)
            withSmartLocalDecl `state stateTy fun sVar _ => do
              let stepCert ← consumeSpine (mkApp2 hstep mVar sVar)
              let mut stepInner := stepCert
              if (stepInner.getAppFn.constName?.map Name.toString |>.getD "").endsWith "virtualFoldRound_cert" then
                if let some u ← unfoldDefinition? stepInner then
                  stepInner ← consumeSpine u
              let stepFn := stepInner.getAppFn.constName?
              let ((its, _), st') ←
                (walkSoundItems compId stepFn ℓVar [] none 1 none none stepInner).run stBefore
              return (its, st')
        set stAfter
        pure (dItems, some s!"Interact.dloop ({nStr} fold rounds)")
      else
        let (its, _) ← walkSoundItems compId certDecl? ℓVar [] none 1 none none scExpr
        pure (its, none)
    else
      let (its, _) ← walkSoundItems compId certDecl? ℓVar [] none 1 none none scExpr
      let comb :=
        if rawBaseName == "ironwoodInteract" then some "Outer.withPinnedApp"
        else if rawBaseName == "ironwoodApp" then some "Callback (PreludeOut → Interact)"
        else none
      pure (its, comb)

  let extraDloopBadge : List FrameBadge :=
    match combLabel? with
    | some lbl =>
        if lbl.startsWith "Interact.dloop" then
          [{ kind := "dloop", label := lbl, detail := "Steps m : folds → 0 with zero type casts" }]
        else []
    | none => []

  let comp : ComponentView := {
    id := compId
    parentId := parentId?
    name := baseName
    declName := protoDecl?.map (cleanDeclNameStr ∘ Name.toString)
    certDeclName := certDecl?.map (cleanDeclNameStr ∘ Name.toString)
    sourceFile := srcFile?
    layer := if rawBaseName == "virtualStageChain" then "dloop" else "Interact"
    combinator := combLabel?
    frames := extraFrames ++ extraDloopBadge
    oracles := if oraclesStr == "Oracles.empty" then "Oracles.empty (100% PCS-free)" else oraclesStr
    returnBinding := bindingHint?
    returnType := retStr
    inRoots := some inRootsStr
    outRoots := some outRootsStr
    prePot := prePV
    postPot := postPV
    items := items
  }
  emitComponent comp
  return compId

end

/-! ## 6. Local Notation Compaction & Public Entry Points -/

private structure AbbrevRule where
  symbol : String
  pat : String

private def canonicalAbbrevRules : List AbbrevRule := [
  { symbol := "w_pin", pat := "pinnedWord shape ℓ pre" },
  { symbol := "W_full", pat := "reconstructFullWitness B I pub64 (L.extractPriv w_pin)" },
  { symbol := "y_all", pat := "concatFriendly fr.y_fr y_outer" },
  { symbol := "y_var", pat := "fun i => y_all ⟨i, ⋯⟩" },
  { symbol := "T_A", pat := "sideTable B setup I I.inst.a z_skip W_full" },
  { symbol := "T_B", pat := "sideTable B setup I I.inst.b z_skip W_full" },
  { symbol := "T_C", pat := "sideTable B setup I I.inst.c z_skip W_full" },
  { symbol := "T_A", pat := "sideTable B setup I I.inst.a z_skip W" },
  { symbol := "T_B", pat := "sideTable B setup I I.inst.b z_skip W" },
  { symbol := "T_C", pat := "sideTable B setup I I.inst.c z_skip W" },
  { symbol := "stg₀", pat := "shape.sched.stages 0" },
  { symbol := "stg₁", pat := "shape.sched.stages 1" },
  { symbol := "W₀", pat := "extractStageWord shape.sched 0 ℓ pre.root₀" },
  { symbol := "W₀", pat := "extractStageWord shape.sched 0 ℓ rt" },
  { symbol := "W₁", pat := "extractStageWord shape.sched 1 ℓ root_next" },
  { symbol := "F₀", pat := "mkStageFoldSetup ι_sub stg₀ ⋯ W₀ state" },
  { symbol := "F₁", pat := "mkStageFoldSetup ι_sub stg₁ ⋯ W₁ state" },
  { symbol := "F_st", pat := "mkStageFoldSetup ι_sub st hcol W_init state" },
  { symbol := "gateCols", pat := "fun g => ((shape.gates g).colA, (shape.gates g).colB)" }
]

private def applyAbbrevStr (rule : AbbrevRule) (s : String) : String × Bool :=
  let parenPat := s!"({rule.pat})"
  let hasParen := (s.splitOn parenPat).length > 1
  let s1 := if hasParen then s.replace parenPat rule.symbol else s
  let hasBare := (s1.splitOn rule.pat).length > 1
  let s2 := if hasBare then s1.replace rule.pat rule.symbol else s1
  (s2, hasParen || hasBare)

private def applyAbbrevOpt (rule : AbbrevRule) (o : Option String) : Option String × Bool :=
  match o with
  | none => (none, false)
  | some s =>
      let (s', hit) := applyAbbrevStr rule s
      (some s', hit)

private def applyAbbrevPot (rule : AbbrevRule) (pv : PotView) : PotView × Bool :=
  let (h', b1) := applyAbbrevStr rule pv.headline
  let (s', b2) := applyAbbrevStr rule pv.sigma
  let (d', b3) := applyAbbrevStr rule pv.delta
  let (g', b4) := applyAbbrevOpt rule pv.gateNote
  ({ pv with headline := h', sigma := s', delta := d', gateNote := g' }, b1 || b2 || b3 || b4)

private def applyAbbrevStep (rule : AbbrevRule) (st : AtomicStep) : AtomicStep × Bool :=
  let (mt', b1) := applyAbbrevOpt rule st.msgType
  let (cd', b2) := applyAbbrevOpt rule st.chalDraw
  let (ac', b3) := applyAbbrevOpt rule st.acceptCond
  let (at', b4) := applyAbbrevOpt rule st.auxType
  let (ce', b5) := applyAbbrevOpt rule st.checkExpr
  let (re', b6) := applyAbbrevOpt rule st.retExpr
  let (eb', b7) := applyAbbrevOpt rule st.errorBound
  let (mr', b8) := applyAbbrevOpt rule st.msgRisk
  let (pp', b9) := match st.postPot with
    | none => (none, false)
    | some p => let (p', h) := applyAbbrevPot rule p; (some p', h)
  ({ st with
      msgType := mt', chalDraw := cd', acceptCond := ac', auxType := at',
      checkExpr := ce', retExpr := re', errorBound := eb', msgRisk := mr', postPot := pp' },
   b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9)

private def applyAbbrevItem (rule : AbbrevRule) (it : FlowItem) : FlowItem × Bool :=
  match it with
  | .step st =>
      let (st', hit) := applyAbbrevStep rule st
      (.step st', hit)
  | .sub cid bind? pp? pr? =>
      let (pp', hit) := match pp? with
        | none => (none, false)
        | some p => let (p', h) := applyAbbrevPot rule p; (some p', h)
      (.sub cid bind? pp' pr?, hit)

private def applyAbbrevComp (rule : AbbrevRule) (c : ComponentView) : ComponentView × Bool :=
  let (rt', b1) := applyAbbrevStr rule c.returnType
  let (pt', b2) := applyAbbrevOpt rule c.padsType
  let (wt', b3) := applyAbbrevOpt rule c.wireType
  let (pre', b4) := applyAbbrevPot rule c.prePot
  let (post', b5) := applyAbbrevPot rule c.postPot
  let (cb', b6) := applyAbbrevOpt rule c.combinator
  let (frames', bf) := c.frames.foldr (fun f (acc, h) =>
    let (lbl', h1) := applyAbbrevStr rule f.label
    let (det', h2) := applyAbbrevStr rule f.detail
    ({ f with label := lbl', detail := det' } :: acc, h || h1 || h2)) ([], false)
  let (items', bi) := c.items.foldr (fun it (acc, h) =>
    let (it', h1) := applyAbbrevItem rule it
    (it' :: acc, h || h1)) ([], false)
  let hit := b1 || b2 || b3 || b4 || b5 || b6 || bf || bi
  ({ c with
      returnType := rt', padsType := pt', wireType := wt',
      prePot := pre', postPot := post', combinator := cb',
      frames := frames', items := items' }, hit)

/-- Introduce crisp local notation (`where` legend) for recurring composite terms in `c`. -/
private def compactComponentNotation (c : ComponentView) : ComponentView := Id.run do
  let mut cur := c
  let mut legend : Array NotationEntry := #[]
  for rule in canonicalAbbrevRules do
    if !legend.any (·.symbol == rule.symbol) then
      let (nextC, hit) := applyAbbrevComp rule cur
      if hit then
        cur := nextC
        legend := legend.push { symbol := rule.symbol, defn := rule.pat }
  return { cur with notationLegend := legend.toList }

private partial def reorderPreOrder (rootId : String) (comps : Array ComponentView) :
    Array ComponentView :=
  let rec visit (cid : String) (seen : Std.HashSet String) (acc : Array ComponentView) :
      Std.HashSet String × Array ComponentView :=
    if seen.contains cid then (seen, acc)
    else
      let seen := seen.insert cid
      match comps.find? (·.id == cid) with
      | none => (seen, acc)
      | some c =>
          c.items.foldl (fun (s, a) item =>
            match item with
            | .step _ => (s, a)
            | .sub subId _ _ _ => visit subId s a) (seen, acc.push (compactComponentNotation c))
  let (_, ordered) := visit rootId {} #[]
  ordered

private def standardAxiomNames : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Verify in the Lean kernel (`env.checked` + `Lean.collectAxioms`) that `decl` uses only
standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`. -/
def auditDecl (cfg : RenderConfig) (decl : Name) : MetaM TheoremBadge := do
  let env ← getEnv
  let short := decl.getString!
  let src? ← findSourceFile? decl
  let some info := env.find? decl
    | return { name := decl.toString, shortName := short, sourceFile := src?, verified := false, axioms := [], typeSig := "<not found>" }
  let axs ← Lean.collectAxioms decl
  let stdOnly := axs.all (fun a => standardAxiomNames.contains a)
  let tyStr ← ppMath cfg #[] info.type
  return {
    name := decl.toString
    shortName := short
    sourceFile := src?
    verified := stdOnly
    axioms := (axs.map Name.toString).toList
    typeSig := tyStr
  }

/-- Project a complete zoomable `ReductionDoc` from an elaborated `SoundCert` term. -/
def projectSoundReduction
    (cfg : RenderConfig)
    (id title subtitle summary : String)
    (scExpr : Expr)
    (theoremDecls : List Name := []) : MetaM ReductionDoc := do
  let some sig ← getSoundCertSig? scExpr
    | throwError "projectSoundReduction: expected a Drift.Core.SoundCert expression"
  let logTy ← mkAppM ``Drift.Core.Log #[sig.baseOracles]
  let certDecl? := (← consumeSpine scExpr).getAppFn.constName?
  let (rootId, st) ← withLocalDeclD `ℓ logTy fun ℓVar => do
    (buildSoundComponent none certDecl? [] none ℓVar scExpr).run { cfg := cfg }
  let badges ← theoremDecls.mapM (auditDecl cfg)
  return {
    id := id
    title := title
    subtitle := subtitle
    summary := summary
    rootId := rootId
    components := reorderPreOrder rootId st.components
    theorems := badges
  }

/-- Project a complete zoomable `ReductionDoc` from a standalone `MaskCert` term. -/
def projectMaskReduction
    (cfg : RenderConfig)
    (id title subtitle summary : String)
    (ctxVal : Expr)
    (mcExpr : Expr)
    (theoremDecls : List Name := []) : MetaM ReductionDoc := do
  let certDecl? := (← consumeSpine mcExpr).getAppFn.constName?
  let (rootId, st) ← (buildMaskComponent none certDecl? [] none ctxVal mcExpr).run { cfg := cfg }
  let badges ← theoremDecls.mapM (auditDecl cfg)
  return {
    id := id
    title := title
    subtitle := subtitle
    summary := summary
    rootId := rootId
    components := reorderPreOrder rootId st.components
    theorems := badges
  }

end Drift.Render
