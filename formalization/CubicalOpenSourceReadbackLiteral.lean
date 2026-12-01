import CubicalOpenSourceReadbackPull
import CubicalClosedSourceCanonical
import CubicalOpenSourceSupport

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)

variable {Γ : List Family} {family : Family}

/-- Faithfulness upgrades the arbitrary-target observation to the
literal restricted source code. -/
theorem OpenExpr.readUnder_pull_code_eq (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.readUnder known = some code)
    (map : CubeSub d e) (env : Environment Γ e)
    (agrees : PartialEnvironment.CompletedBy (known.reindex map) env) (probe : CubeSub e f)
    (faithful : FaithfulCodes family f) :
    (term.reindex map).inferAt env probe = some (family.codes.rename code (map.thenDo probe)) := by
  have actual := term.readUnder_pull_sound known checked map env agrees probe
  change _ = some (family.type.family.total.restrict (family.codes.denote code) (map.thenDo probe)) at actual
  rw [← family.codes.rename_denote code (map.thenDo probe)] at actual
  obtain ⟨selected, found, same⟩ := Option.map_eq_some_iff.mp actual
  exact found.trans (congrArg some (faithful same))

/-- Compute the literal restricted code from the selected term.
Only the partial assignment is used, even if other slots have no terms. -/
theorem OpenExpr.readUnder_reindex_exact (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.readUnder known = some code)
    (map : CubeSub d e) (faithful : FaithfulCodes family e)
    (present : ((term.reindex map).selectClosed (known.reindex map)).isSome = true) :
    (term.reindex map).readUnder (known.reindex map) = some (family.codes.rename code map) := by
  obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp present
  have actual := term.readUnder_pull_selected map (PartialEnvironment.ProbeAlong.reindex known map)
    checked found CubeSub.identity
  rw [cube_right_identity] at actual
  obtain ⟨result, ready, same⟩ := Option.map_eq_some_iff.mp actual
  simp only [OpenExpr.readUnder, found, Option.bind_some, ready, faithful same]

mutual

/-- Faithfulness is required only at result families of the written
subterms, at the dimension where each can be read. -/
def OpenExpr.FaithfulAt : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → Nat → Prop
  | _, family, _, .closed _, e | _, family, _, .var _, e => FaithfulCodes family e
  | _, family, _, .unary _ child, e => FaithfulCodes family e ∧ child.FaithfulAt e
  | _, family, _, .binary _ left right, e => FaithfulCodes family e ∧ left.FaithfulAt e ∧ right.FaithfulAt e
  | _, family, _, .compose _ cap sides, e => FaithfulCodes family e ∧ cap.FaithfulAt e ∧ sides.FaithfulAt e
  | _, family, _, .system _ branches, e => FaithfulCodes family e ∧ branches.FaithfulAt e
  | _, family, _, .cut argument body, e => FaithfulCodes family e ∧ argument.FaithfulAt e ∧ body.FaithfulAt e

def OpenLines.FaithfulAt : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → Nat → Prop
  | _, _, _, .nil, _ => True
  | _, _, _, .cons _ line tail, e => line.FaithfulAt (e+1) ∧ tail.FaithfulAt e

def OpenPoints.FaithfulAt : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → Nat → Prop
  | _, _, _, .nil, _ => True
  | _, _, _, .cons _ point tail, e => point.FaithfulAt e ∧ tail.FaithfulAt e

end

theorem OpenExpr.FaithfulAt.head {term : OpenExpr Γ family d} (strict : term.FaithfulAt e) :
    FaithfulCodes family e := by
  cases term <;> first | exact strict | exact strict.1

mutual

/-- Pullback changes neither the written constructor classification
used by readback nor its size. -/
theorem OpenExpr.readSize_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (map : CubeSub d e) →
    (term.reindex map).readSize = term.readSize
  | _, _, _, _, .closed expr, _ => by
    cases expr with
    | ordinary term => cases term <;> rfl
    | unary _ _ | binary _ _ _ | compose _ _ _ | system _ _ => rfl
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .unary _ child, map => by simp only [OpenExpr.reindex, OpenExpr.readSize, child.readSize_reindex map]
  | _, _, _, _, .binary _ left right, map => by
    simp only [OpenExpr.reindex, OpenExpr.readSize, left.readSize_reindex map, right.readSize_reindex map]
  | _, _, _, _, .compose _ cap sides, map => by
    simp only [OpenExpr.reindex, OpenExpr.readSize, cap.readSize_reindex map, sides.readSize_reindex map]
  | _, _, _, _, .system _ points, map => by
    simp only [OpenExpr.reindex, OpenExpr.readSize, points.readSize_reindex map]
  | _, _, _, _, .cut argument body, map => by
    simp only [OpenExpr.reindex, OpenExpr.readSize, argument.readSize_reindex map, body.readSize_reindex map]

theorem OpenLines.readSize_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (lines : OpenLines Γ family d) → (map : CubeSub d e) →
    (lines.reindex map).readSize = lines.readSize
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ line tail, map => by
    simp only [OpenLines.reindex, OpenLines.readSize, line.readSize_reindex map.lift, tail.readSize_reindex map]

theorem OpenPoints.readSize_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (map : CubeSub d e) →
    (points.reindex map).readSize = points.readSize
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ point tail, map => by
    simp only [OpenPoints.reindex, OpenPoints.readSize, point.readSize_reindex map, tail.readSize_reindex map]

end

theorem OpenExpr.readUnder_reindex (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.readUnder known = some code)
    (map : CubeSub d e) (faithful : FaithfulCodes family e) :
    (term.reindex map).readUnder (known.reindex map) = some (family.codes.rename code map) := by
  obtain ⟨selected, found, _⟩ := Option.bind_eq_some_iff.mp checked
  apply term.readUnder_reindex_exact known checked map faithful
  rw [term.selectClosed_reindex_present known map, found]
  rfl

theorem OpenExpr.closedRead_reindex_exact (term : OpenExpr Γ family d) {code : family.Code d}
    (checked : term.closedRead = some code) (map : CubeSub d e)
    (faithful : FaithfulCodes family e) :
    (term.reindex map).closedRead = some (family.codes.rename code map) :=
  term.readUnder_reindex PartialEnvironment.empty checked map faithful

mutual

/-- Every written readback step transports literally when the target
code families are faithful. -/
theorem SourceReadStep.reindex_literal : ∀ {Γ family d e} {before after : OpenExpr Γ family d},
    SourceReadStep before after → (map : CubeSub d e) → before.FaithfulAt e →
    SourceReadStep (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .principal term positive checked, map, faithful =>
    .principal (term.reindex map) (by rwa [term.readSize_reindex map])
      (term.closedRead_reindex_exact checked map faithful.head)
  | _, _, _, _, _, _, .unary rule inside, map, faithful =>
    .unary rule (inside.reindex_literal map faithful.2)
  | _, _, _, _, _, _, .binaryLeft rule right inside, map, faithful =>
    .binaryLeft rule (right.reindex map) (inside.reindex_literal map faithful.2.1)
  | _, _, _, _, _, _, .binaryRight rule left inside, map, faithful =>
    .binaryRight rule (left.reindex map) (inside.reindex_literal map faithful.2.2)
  | _, family, _, _, _, _, .cap base sides inside, map, faithful =>
    .cap (family.context.rename base map.lift) (sides.reindex map) (inside.reindex_literal map faithful.2.1)
  | _, family, _, _, _, _, .sides base cap inside, map, faithful =>
    .sides (family.context.rename base map.lift) (cap.reindex map) (inside.reindex_literal map faithful.2.2)
  | _, family, _, _, _, _, .points base inside, map, faithful =>
    .points (family.context.rename base map) (inside.reindex_literal map faithful.2)
  | _, _, _, _, _, _, .cutArgument body inside, map, faithful =>
    .cutArgument (body.reindex map) (inside.reindex_literal map faithful.2.1)
  | _, _, _, _, _, _, .cutBody argument inside, map, faithful =>
    .cutBody (argument.reindex map)
      (inside.reindex_literal map faithful.2.2)

theorem SourceLineReadStep.reindex_literal : ∀ {Γ family d e} {before after : OpenLines Γ family d},
    SourceLineReadStep before after → (map : CubeSub d e) → before.FaithfulAt e →
    SourceLineReadStep (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, map, faithful =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex_literal map.lift faithful.1)
  | _, _, _, _, _, _, .tail guard body inside, map, faithful =>
    .tail (guard.subst map) (body.reindex map.lift) (inside.reindex_literal map faithful.2)

theorem SourcePointReadStep.reindex_literal : ∀ {Γ family d e} {before after : OpenPoints Γ family d},
    SourcePointReadStep before after → (map : CubeSub d e) → before.FaithfulAt e →
    SourcePointReadStep (before.reindex map) (after.reindex map)
  | _, _, _, _, _, _, .head guard tail inside, map, faithful =>
    .head (guard.subst map) (tail.reindex map) (inside.reindex_literal map faithful.1)
  | _, _, _, _, _, _, .tail guard body inside, map, faithful =>
    .tail (guard.subst map) (body.reindex map) (inside.reindex_literal map faithful.2)

end

mutual

theorem SourceReadStep.faithful_target : ∀ {Γ family d} {before after : OpenExpr Γ family d},
    SourceReadStep before after → ∀ {e}, before.FaithfulAt e → after.FaithfulAt e
  | _, _, _, _, _, .principal _ _ _, _, faithful => faithful.head
  | _, _, _, _, _, .unary _ inside, _, faithful => ⟨faithful.1, inside.faithful_target faithful.2⟩
  | _, _, _, _, _, .binaryLeft _ _ inside, _, faithful =>
    ⟨faithful.1, inside.faithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .binaryRight _ _ inside, _, faithful =>
    ⟨faithful.1, faithful.2.1, inside.faithful_target faithful.2.2⟩
  | _, _, _, _, _, .cap _ _ inside, _, faithful =>
    ⟨faithful.1, inside.faithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .sides _ _ inside, _, faithful =>
    ⟨faithful.1, faithful.2.1, inside.faithful_target faithful.2.2⟩
  | _, _, _, _, _, .points _ inside, _, faithful => ⟨faithful.1, inside.faithful_target faithful.2⟩
  | _, _, _, _, _, .cutArgument _ inside, _, faithful =>
    ⟨faithful.1, inside.faithful_target faithful.2.1, faithful.2.2⟩
  | _, _, _, _, _, .cutBody _ inside, _, faithful =>
    ⟨faithful.1, faithful.2.1, inside.faithful_target faithful.2.2⟩

theorem SourceLineReadStep.faithful_target : ∀ {Γ family d} {before after : OpenLines Γ family d},
    SourceLineReadStep before after → ∀ {e}, before.FaithfulAt e → after.FaithfulAt e
  | _, _, _, _, _, .head _ _ inside, _, faithful => ⟨inside.faithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, _, faithful => ⟨faithful.1, inside.faithful_target faithful.2⟩

theorem SourcePointReadStep.faithful_target : ∀ {Γ family d} {before after : OpenPoints Γ family d},
    SourcePointReadStep before after → ∀ {e}, before.FaithfulAt e → after.FaithfulAt e
  | _, _, _, _, _, .head _ _ inside, _, faithful => ⟨inside.faithful_target faithful.1, faithful.2⟩
  | _, _, _, _, _, .tail _ _ inside, _, faithful => ⟨faithful.1, inside.faithful_target faithful.2⟩

end

theorem sourceReadPath_reindex_literal {before after : OpenExpr Γ family d}
    (path : ReductionPath SourceReadStep before after) (map : CubeSub d e)
    (faithful : before.FaithfulAt e) :
    ReductionPath SourceReadStep (before.reindex map) (after.reindex map) := by
  induction path with
  | refl => exact .refl _
  | more move _ ih =>
    exact .more (move.reindex_literal map faithful) (ih (move.faithful_target faithful))


namespace LiteralReadbackExample

open VertexLabelPiKernel (domainFamily)
open VertexLabelKernel (Vertex)

private noncomputable abbrev labels := domainFamily Bool

private def lineCode (vertex : Vertex 2) : Bool := vertex 1

private noncomputable def line : OpenExpr [labels] labels 2 :=
  .compose () (.closed (.ordinary (.given lineCode))) .nil

private noncomputable def cap : Expr labels 1 := .ordinary (.given (fun vertex => vertex 0))

private noncomputable def body : OpenExpr [labels] labels 1 :=
  .compose () (.closed cap) (.cons .top line .nil)

private noncomputable def reducedBody : OpenExpr [labels] labels 1 :=
  .compose () (.closed cap) (.cons .top (.closed (.ordinary (.given lineCode))) .nil)

private noncomputable def source : OpenExpr [] labels 1 := .cut (.closed cap) body
private noncomputable def reduct : OpenExpr [] labels 1 := .cut (.closed cap) reducedBody

private def reverse : CubeSub 1 1 := fun name => .literal name false
private def lower : CubeSub 1 0 := fun _ => .bottom
private def across : CubeSub 1 0 := reverse.thenDo lower

private theorem lineChecked : line.closedRead = some lineCode := by
  rfl

private theorem sourceStep : SourceReadStep source reduct :=
  .cutBody (.closed cap) (SourceReadStep.sides (family := labels) () (.closed cap)
    (.head .top .nil (.principal line (by decide) lineChecked)))

private theorem sourceFaithful : source.FaithfulAt 0 :=
  ⟨VertexCanonicalExample.faithful 0, VertexCanonicalExample.faithful 0,
    VertexCanonicalExample.faithful 0, VertexCanonicalExample.faithful 0,
    ⟨VertexCanonicalExample.faithful 1, VertexCanonicalExample.faithful 1, True.intro⟩, True.intro⟩

/-- The actual read remains legal under both the cut body and the
composition-side binder. -/
theorem pulled_side_step : SourceReadStep (source.reindex across) (reduct.reindex across) :=
  sourceStep.reindex_literal across sourceFaithful

/-- Reversal followed by the lower endpoint makes the free vertex
label true everywhere, while the line's composition coordinate remains. -/
theorem restricted_label :
    (line.reindex across.lift).closedRead = some (fun _ : Vertex 1 => true) :=
  line.closedRead_reindex_exact lineChecked across.lift (VertexCanonicalExample.faithful 1)

end LiteralReadbackExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
