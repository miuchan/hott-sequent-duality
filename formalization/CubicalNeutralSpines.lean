import CubicalDimensionDescent

namespace NatCubical.Glue.Sections.NeutralSpines

open BoundSides (CubeSub Dimension)

/-- Use the literal canonical representative of every dimension annotation. -/
abbrev DimensionCode (d : Nat) :=
  {expression : Dimension d // DimensionDescent.normalize .top expression = expression}

namespace DimensionCode

def ofExpression (expression : Dimension d) : DimensionCode d :=
  ⟨DimensionDescent.normalize .top expression, DimensionDescent.normalize_idempotent _ _⟩

def pull (code : DimensionCode d) (sub : CubeSub d e) : DimensionCode e :=
  ofExpression (code.val.subst sub)

theorem pull_identity (code : DimensionCode d) : code.pull CubeSub.identity = code := by
  apply Subtype.ext
  change DimensionDescent.normalize .top (code.val.subst CubeSub.identity) = code.val
  exact (congrArg (DimensionDescent.normalize .top) (code.val.subst_identity)).trans code.property

theorem pull_compose (code : DimensionCode d) (sub : CubeSub d e) (next : CubeSub e f) :
    (code.pull sub).pull next = code.pull (sub.thenDo next) :=
  Subtype.ext (DimensionDescent.normalize_reindex_compose .top code.val sub next)

theorem pull_congruent (code : DimensionCode d) {first next : CubeSub d e} (same : CubeEquivalent first next) :
    code.pull first = code.pull next :=
  Subtype.ext (DimensionDescent.normalize_reindex_congruent .top code.val same)

theorem ofExpression_pull (expression : Dimension d) (sub : CubeSub d e) :
    (ofExpression expression).pull sub = ofExpression (expression.subst sub) :=
  Subtype.ext (DimensionDescent.normalize_congruent
    (DimensionDescent.equalOn_reindex (DimensionDescent.normalize_sound .top expression) sub))

end DimensionCode

inductive Operator
  | application | firstProjection | secondProjection | natElimination | circleElimination | unglue
  deriving DecidableEq

/-- An ordinary frame refers to its checked argument or method fields
by their indices. A path frame records its canonical dimension argument. -/
inductive Frame (d : Nat)
  | ordinary (operator : Operator) (fields : List Nat)
  | path (position : DimensionCode d)

namespace Frame

def pull (frame : Frame d) (sub : CubeSub d e) : Frame e :=
  match frame with
  | .ordinary op fields => .ordinary op fields
  | .path position => .path (position.pull sub)

@[simp] theorem pull_identity (frame : Frame d) : frame.pull CubeSub.identity = frame := by
  cases frame with
  | ordinary op fields => rfl
  | path position => exact congrArg Frame.path (position.pull_identity)

@[simp] theorem pull_compose (frame : Frame d) (sub : CubeSub d e) (next : CubeSub e f) :
    (frame.pull sub).pull next = frame.pull (sub.thenDo next) := by
  cases frame with
  | ordinary op fields => rfl
  | path position => exact congrArg Frame.path (position.pull_compose sub next)

theorem pull_congruent (frame : Frame d) {first next : CubeSub d e} (same : CubeEquivalent first next) :
    frame.pull first = frame.pull next := by
  cases frame with
  | ordinary op fields => rfl
  | path position => exact congrArg Frame.path (position.pull_congruent same)

end Frame

structure Spine (d : Nat) where
  head : Nat
  frames : List (Frame d)

def Spine.pull (spine : Spine d) (sub : CubeSub d e) : Spine e :=
  ⟨spine.head, spine.frames.map (·.pull sub)⟩

def presheaf : Presheaf.{0} where
  At := Spine
  restrict spine sub := spine.pull sub
  identity {d} spine := by
    cases spine with
    | mk head frames =>
      simp [Spine.pull]
  compose spine sub next := by
    cases spine with
    | mk head frames =>
      simp [Spine.pull, List.map_map, Function.comp_def]
  congruent := by
    intro d e spine first next same
    cases spine with
    | mk head frames =>
      have framesEqual := funext (fun frame : Frame d => frame.pull_congruent same)
      simp only [Spine.pull, framesEqual]

def Spine.applyPath (spine : Spine d) (position : Dimension d) : Spine d :=
  ⟨spine.head, spine.frames ++ [.path (DimensionCode.ofExpression position)]⟩

theorem Spine.applyPath_pull (spine : Spine d) (position : Dimension d) (sub : CubeSub d e) :
    (spine.applyPath position).pull sub = (spine.pull sub).applyPath (position.subst sub) := by
  simp [Spine.applyPath, Spine.pull, List.map_append, Frame.pull, DimensionCode.ofExpression_pull]

def append (operator : Operator) (fields : List Nat) : Map presheaf presheaf where
  apply spine := ⟨spine.head, spine.frames ++ [.ordinary operator fields]⟩
  natural spine sub := by
    change (Spine.pull ⟨spine.head, spine.frames ++ [.ordinary operator fields]⟩ sub) =
      ⟨(spine.pull sub).head, (spine.pull sub).frames ++ [.ordinary operator fields]⟩
    simp [Spine.pull, Frame.pull, List.map_append]

end NatCubical.Glue.Sections.NeutralSpines
