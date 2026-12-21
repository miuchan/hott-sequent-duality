import CubicalOpenSourceReadbackDuplication
import CubicalOpenSourceReadbackSubstitution

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Dimension)

variable {family binder source target : Family} {d e : Nat}

theorem Expr.ProbeSame.refl (term : Expr family d) : term.ProbeSame term :=
  fun _ => term.elaborate_equivalent (fun _ _ => rfl)

theorem Expr.ProbeSame.symm {first next : Expr family d} (same : first.ProbeSame next) :
    next.ProbeSame first := by
  apply Expr.ProbeSame.of_observe
  intro _ probe
  exact (same.observe probe).symm

theorem Expr.ProbeSame.trans {first middle last : Expr family d}
    (left : first.ProbeSame middle) (right : middle.ProbeSame last) : first.ProbeSame last := by
  apply Expr.ProbeSame.of_observe
  intro _ probe
  exact (left.observe probe).trans (right.observe probe)

theorem Expr.ProbeSame.reindex {first next : Expr family d} (same : first.ProbeSame next)
    (map : CubeSub d e) : (first.reindex map).ProbeSame (next.reindex map) := by
  apply Expr.ProbeSame.of_observe
  intro f probe
  rw [first.inferAt_after_reindex, next.inferAt_after_reindex]
  exact same.observe _

theorem Expr.ProbeSame.unary (rule : Unary source family) {first next : Expr source d}
    (same : first.ProbeSame next) : (Expr.unary rule first).ProbeSame (.unary rule next) :=
  fun probe => related_bind (same probe) _ _ (fun checked => certify_related (.unary rule checked))

theorem Expr.ProbeSame.compose (base : family.context.Code (d+1))
    {first next : Expr family d} {before after : Lines family d}
    (cap : first.ProbeSame next) (sides : before.ProbeSame after) :
    (Expr.compose base first before).ProbeSame (.compose base next after) :=
  fun probe => related_bind (cap probe) _ _ (fun a =>
    related_bind (sides probe) _ _ (fun b => certify_related (.compose rfl a b)))

theorem Expr.ProbeSame.system (base : family.context.Code d) {before after : Points family d}
    (same : before.ProbeSame after) : (Expr.system base before).ProbeSame (.system base after) :=
  fun probe => related_bind (same probe) _ _ (fun rows => finish_related rfl rows)

namespace OpenPrograms

variable {Γ Δ : List Family}

/-- Partial program arguments may fail to select a closed expression.
Substitution preserves selection, including such failures. -/
def OrdinarySubstitution.RelatesSelection (substitution : OrdinarySubstitution Γ Δ d)
    (first : PartialEnvironment Γ d) (next : PartialEnvironment Δ d) : Prop :=
  ∀ {family} (name : Variable Γ family),
    Option.Rel Expr.ProbeSame (first name) ((substitution name).selectClosed next)

private theorem OrdinarySubstitution.RelatesSelection.lift
    {substitution : OrdinarySubstitution Γ Δ d} {first : PartialEnvironment Γ d} {next : PartialEnvironment Δ d}
    (along : OrdinarySubstitution.RelatesSelection substitution first next)
    {left right : Expr binder d} (heads : left.ProbeSame right) :
    OrdinarySubstitution.RelatesSelection (substitution.lift binder) (first.extend left) (next.extend right) := by
  intro family name
  cases name with
  | here => exact .some heads
  | there old =>
    change Option.Rel Expr.ProbeSame (first old)
      (((substitution old).renameVars (Renaming.shift Δ binder)).selectClosed (next.extend right))
    rw [(substitution old).selectClosed_rename]
    exact along old

private theorem OrdinarySubstitution.RelatesSelection.weaken
    {substitution : OrdinarySubstitution Γ Δ d} {first : PartialEnvironment Γ d} {next : PartialEnvironment Δ d}
    (along : OrdinarySubstitution.RelatesSelection substitution first next) :
    OrdinarySubstitution.RelatesSelection substitution.weakenDimension
      (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken) := by
  intro family name
  let replacement := substitution name
  let weaken : CubeSub d (d+1) := CubeSub.weaken
  have paired := along name
  change Option.Rel Expr.ProbeSame (first name) (replacement.selectClosed next) at paired
  change Option.Rel Expr.ProbeSame ((first name).map (fun value => value.reindex weaken))
    ((replacement.reindex weaken).selectClosed (next.reindex weaken))
  have present := replacement.selectClosed_reindex_present next weaken
  cases left : first name <;> cases right : replacement.selectClosed next <;> rw [left, right] at paired
  · have missing := Option.isSome_eq_false_iff.mp (present.trans (by rw [right]; rfl))
    rw [Option.isNone_iff_eq_none.mp missing]
    exact .none
  · cases paired
  · cases paired
  · rename_i a b
    obtain ⟨pulled, selected⟩ := Option.isSome_iff_exists.mp (present.trans (by rw [right]; rfl))
    rw [selected]
    cases paired with
    | some same =>
      have comparison : pulled.ProbeSame (b.reindex weaken) :=
        replacement.selectClosed_pull_selected weaken (PartialEnvironment.ProbeAlong.reindex next weaken) right selected
      exact .some (Expr.ProbeSame.trans (same.reindex weaken) comparison.symm)

mutual

theorem OpenExpr.selectClosed_subst_related : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    {first : PartialEnvironment Γ d} → {next : PartialEnvironment Δ d} →
    OrdinarySubstitution.RelatesSelection substitution first next →
    Option.Rel Expr.ProbeSame (term.selectClosed first) ((term.substVars substitution).selectClosed next)
  | _, _, _, _, .closed term, _, _, _, _ => .some (Expr.ProbeSame.refl term)
  | _, _, _, _, .var name, _, _, _, along => along name
  | _, _, _, _, .unary rule child, substitution, _, _, along =>
    related_map (child.selectClosed_subst_related substitution along) _ _ (Expr.ProbeSame.unary rule)
  | _, _, _, _, .binary rule left right, substitution, _, _, along =>
    related_bind (left.selectClosed_subst_related substitution along) _ _ (fun head =>
      related_map (right.selectClosed_subst_related substitution along) _ _ (Expr.ProbeSame.binary rule head))
  | _, _, _, _, .compose base cap sides, substitution, _, _, along =>
    related_bind (cap.selectClosed_subst_related substitution along) _ _ (fun head =>
      related_map (sides.selectClosed_subst_related substitution along) _ _ (Expr.ProbeSame.compose base head))
  | _, _, _, _, .system base points, substitution, _, _, along =>
    related_map (points.selectClosed_subst_related substitution along) _ _ (Expr.ProbeSame.system base)
  | _, _, family, _, @OpenExpr.cut _ binder _ _ argument body, substitution, _, _, along =>
    related_bind (argument.selectClosed_subst_related substitution along) _ _ (fun head =>
      related_map (body.selectClosed_subst_related (substitution.lift binder) (along.lift head)) _ _
        (Expr.ProbeSame.binary (checkedBody binder family) head))

theorem OpenLines.selectClosed_subst_related : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    {first : PartialEnvironment Γ d} → {next : PartialEnvironment Δ d} →
    OrdinarySubstitution.RelatesSelection substitution first next →
    Option.Rel Lines.ProbeSame (lines.selectClosed first) ((lines.substVars substitution).selectClosed next)
  | _, _, _, _, .nil, _, _, _, _ => .some (fun _ => .some .nil)
  | _, _, _, _, .cons guard line tail, substitution, _, _, along =>
    related_bind (line.selectClosed_subst_related substitution.weakenDimension along.weaken) _ _ (fun head =>
      related_map (tail.selectClosed_subst_related substitution along) _ _ (Lines.ProbeSame.cons guard head))

theorem OpenPoints.selectClosed_subst_related : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    {first : PartialEnvironment Γ d} → {next : PartialEnvironment Δ d} →
    OrdinarySubstitution.RelatesSelection substitution first next →
    Option.Rel Points.ProbeSame (points.selectClosed first) ((points.substVars substitution).selectClosed next)
  | _, _, _, _, .nil, _, _, _, _ => .some (fun _ => .some .nil)
  | _, _, _, _, .cons guard point tail, substitution, _, _, along =>
    related_bind (point.selectClosed_subst_related substitution along) _ _ (fun head =>
      related_map (tail.selectClosed_subst_related substitution along) _ _ (Points.ProbeSame.cons guard head))

end

def PartialEnvironment.SelectionRelated (first next : PartialEnvironment Γ d) : Prop :=
  ∀ {family} (name : Variable Γ family), Option.Rel Expr.ProbeSame (first name) (next name)

theorem PartialEnvironment.SelectionRelated.refl (known : PartialEnvironment Γ d) :
    PartialEnvironment.SelectionRelated known known := by
  intro family name
  change Option.Rel Expr.ProbeSame (known name) (known name)
  cases known name with
  | none => exact .none
  | some present => exact .some (Expr.ProbeSame.refl present)

theorem PartialEnvironment.SelectionRelated.extend {first next : PartialEnvironment Γ d}
    (along : PartialEnvironment.SelectionRelated first next)
    {a b : Expr binder d} (heads : a.ProbeSame b) :
    PartialEnvironment.SelectionRelated (first.extend a) (next.extend b) := by
  intro family name
  cases name with
  | here => exact .some heads
  | there old => exact along old

theorem PartialEnvironment.SelectionRelated.reindex {first next : PartialEnvironment Γ d}
    (along : PartialEnvironment.SelectionRelated first next) (map : CubeSub d e) :
    PartialEnvironment.SelectionRelated (first.reindex map) (next.reindex map) :=
  fun name => related_map (along name) _ _ (fun head => head.reindex map)

theorem OpenExpr.selectClosed_related (term : OpenExpr Γ family d)
    {first next : PartialEnvironment Γ d} (along : PartialEnvironment.SelectionRelated first next) :
    Option.Rel Expr.ProbeSame (term.selectClosed first) (term.selectClosed next) := by
  have compared := term.selectClosed_subst_related (OrdinarySubstitution.identity Γ d) along
  rwa [term.subst_identity] at compared

theorem OpenLines.selectClosed_related (lines : OpenLines Γ family d)
    {first next : PartialEnvironment Γ d} (along : PartialEnvironment.SelectionRelated first next) :
    Option.Rel Lines.ProbeSame (lines.selectClosed first) (lines.selectClosed next) := by
  have compared := lines.selectClosed_subst_related (OrdinarySubstitution.identity Γ d) along
  rwa [lines.subst_identity] at compared

theorem OpenPoints.selectClosed_related (points : OpenPoints Γ family d)
    {first next : PartialEnvironment Γ d} (along : PartialEnvironment.SelectionRelated first next) :
    Option.Rel Points.ProbeSame (points.selectClosed first) (points.selectClosed next) := by
  have compared := points.selectClosed_subst_related (OrdinarySubstitution.identity Γ d) along
  rwa [points.subst_identity] at compared

theorem OpenExpr.selectClosed_readable (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    {code : family.Code d} (checked : term.closedRead = some code) :
    Option.Rel Expr.ProbeSame (term.selectClosed known) (some (.ordinary (.given code))) := by
  obtain ⟨value, found, inferred⟩ := Option.bind_eq_some_iff.mp checked
  have transport : PartialEnvironment.SlotTransport (PartialEnvironment.empty : PartialEnvironment Γ d)
      (OrdinarySubstitution.identity Γ d) known := by
    intro family name entry impossible
    cases impossible
  have selected := term.selectClosed_subst_slots (OrdinarySubstitution.identity Γ d) transport found
  rw [term.subst_identity] at selected
  rw [selected]
  refine .some (Expr.ProbeSame.of_observe ?_)
  intro e probe
  obtain ⟨output, ready, actual⟩ := value.inferAt_stable CubeSub.identity probe inferred
  rw [cube_left_identity] at ready
  rw [ready, Option.map_some, actual]
  change _ = some (family.codes.denote (family.codes.rename code probe))
  rw [family.codes.rename_denote]

theorem OpenExpr.selectClosed_principalCut (argument : OpenExpr Γ binder d)
    (body : OpenExpr (binder :: Γ) family d) {first next : PartialEnvironment Γ d}
    (along : PartialEnvironment.SelectionRelated first next) :
    Option.Rel Expr.ProbeSame ((argument.cut body).selectClosed first)
      ((argument.strictCutReduct body).selectClosed next) := by
  have related := argument.selectClosed_related along
  unfold OpenExpr.strictCutReduct
  simp only [OpenExpr.selectClosed]
  cases left : argument.selectClosed first <;> cases right : argument.selectClosed next <;>
    rw [left, right] at related
  · exact .none
  · cases related
  · cases related
  · rename_i a b
    cases related with
    | some head =>
      have tables : OrdinarySubstitution.RelatesSelection (OrdinarySubstitution.single argument)
          (first.extend a) next := by
        intro result name
        cases name with
        | here =>
          change Option.Rel Expr.ProbeSame (some a) (argument.selectClosed next)
          rw [right]
          exact .some head
        | there old => exact along old
      exact related_map (body.selectClosed_subst_related _ tables) _ _
        (Expr.ProbeSame.binary (checkedBody binder family) head)

end OpenPrograms
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
