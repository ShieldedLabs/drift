import Lean

/-!
# Drift v3 Human Rendering Intermediate Representation (`Drift.Render.IR`)

Flat, composition-preserving intermediate representation for Drift v3 interactive oracle
reductions (`Interact`, `SoundCert`) and white-box OTP-masked algebraic reductions
(`MaskPlan`, `MaskCert`).

Sub-reductions are stored in a flat array `components : Array ComponentView` on each
`ReductionDoc` and referenced by `childId : String` inside `FlowItem.sub`, making tree
zooming, breadcrumb resolution, JSON serialization, and `Lean.ToExpr` elaboration
completely friction-free.
-/

namespace Drift.Render

open Lean

/-- Potential-framing or white-box handler wrapper applied to a composed component. -/
structure FrameBadge where
  kind : String -- "zeroWhen" | "orBool" | "otpMask" | "ofEmpty" | "loop" | "dloop" | "callback"
  label : String
  detail : String
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Local mathematical shorthand displayed in a component's `where` legend to keep formulas concise. -/
structure NotationEntry where
  symbol : String
  defn : String
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Human-readable view of a Drift v3 Hoare potential `Pot Base` or `AlgPot Ctx`. -/
structure PotView where
  kind : String -- "zero" | "accept" | "bool" | "score" | "gated" | "or_bool"
  headline : String
  sigma : String
  delta : String := "0"
  hasRisk : Bool := false
  gateNote : Option String := none
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Primitive protocol action inside a Drift v3 reduction (`Interact` or `MaskPlan`). -/
structure AtomicStep where
  index : Nat
  kind : String -- "round" | "draw" | "absorb" | "guard" | "untracked" | "ret"
  isMasked : Bool := false
  msgVar : Option String := none
  msgType : Option String := none
  newRoots : Option String := none
  chalVar : Option String := none
  chalDraw : Option String := none
  acceptCond : Option String := none
  auxType : Option String := none
  checkExpr : Option String := none
  retExpr : Option String := none
  errorBound : Option String := none
  msgRisk : Option String := none
  postPot : Option PotView := none
  postRoots : Option String := none
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Single item in the sequential body of a `ComponentView`: either a primitive step or a
zoomable composed sub-reduction referenced by `childId`. -/
inductive FlowItem where
  | step (s : AtomicStep)
  | sub (childId : String) (binding : Option String := none)
      (postPot : Option PotView := none) (postRoots : Option String := none)
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- A reduction or composed sub-reduction node in the Drift v3 hierarchy. -/
structure ComponentView where
  id : String
  parentId : Option String := none
  name : String
  declName : Option String := none
  certDeclName : Option String := none
  sourceFile : Option String := none
  layer : String -- "Interact" | "MaskPlan" | "OtpMask.wire" | "Loop" | "dloop" | "Stage"
  combinator : Option String := none
  frames : List FrameBadge := []
  oracles : String
  returnBinding : Option String := none
  returnType : String
  padsType : Option String := none
  wireType : Option String := none
  inRoots : Option String := none
  outRoots : Option String := none
  prePot : PotView
  postPot : PotView
  notationLegend : List NotationEntry := []
  items : List FlowItem := []
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Live Lean kernel axiom audit badge for a headline theorem or certificate. -/
structure TheoremBadge where
  name : String
  shortName : String
  sourceFile : Option String := none
  verified : Bool
  axioms : List String
  typeSig : String
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Top-level rendered reduction document containing its full zoomable composition hierarchy. -/
structure ReductionDoc where
  id : String
  title : String
  subtitle : String
  summary : String
  rootId : String
  components : Array ComponentView
  theorems : List TheoremBadge := []
  deriving Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Extensibility configuration for custom namespace stripping and helper unfolding. -/
structure RenderConfig where
  extraStripPrefixes : List String := []
  extraPotUnfolds : Array Name := #[]
  namedCertDecls : Array Name := #[]
  namedProtoDecls : Array Name := #[]
  deriving Repr, Inhabited

end Drift.Render
