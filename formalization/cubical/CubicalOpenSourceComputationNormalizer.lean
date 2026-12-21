import CubicalOpenSourceComputation

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ : List Family} {family : Family} {d : Nat}

def OpenExpr.readHere (term : OpenExpr Γ family d) : Option {next // SourceReadStep term next} :=
  if positive : 0 < term.readSize then
    match checked : term.closedRead with
    | none => none
    | some code => some ⟨.closed (.ordinary (.given code)), .principal term positive checked⟩
  else none

mutual

def OpenExpr.nextRead : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → Option {next // SourceReadStep term next}
  | _, _, _, term => term.readHere.orElse fun _ =>
    match term with
    | .closed _ | .var _ => none
    | .unary rule child =>
      child.nextRead.map (fun ⟨next, move⟩ => ⟨.unary rule next, .unary rule move⟩)
    | .binary rule left right =>
      (left.nextRead.map (fun ⟨next, move⟩ => ⟨.binary rule next right, .binaryLeft rule right move⟩)).orElse
        (fun _ => right.nextRead.map (fun ⟨next, move⟩ => ⟨.binary rule left next, .binaryRight rule left move⟩))
    | .compose base cap sides =>
      (cap.nextRead.map (fun ⟨next, move⟩ => ⟨.compose base next sides, .cap base sides move⟩)).orElse
        (fun _ => sides.nextRead.map (fun ⟨next, move⟩ => ⟨.compose base cap next, .sides base cap move⟩))
    | .system base points =>
      points.nextRead.map (fun ⟨next, move⟩ => ⟨.system base next, .points base move⟩)
    | .cut argument body =>
      (argument.nextRead.map (fun ⟨next, move⟩ => ⟨.cut next body, .cutArgument body move⟩)).orElse
        (fun _ => body.nextRead.map (fun ⟨next, move⟩ => ⟨.cut argument next, .cutBody argument move⟩))

def OpenLines.nextRead : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → Option {next // SourceLineReadStep lines next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextRead.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextRead.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

def OpenPoints.nextRead : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → Option {next // SourcePointReadStep points next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextRead.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextRead.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

end

private theorem found_left {left : Option A} {right : Unit → Option A} (found : left.isSome = true) :
    (left.orElse right).isSome = true := by
  cases left <;> simp_all

private theorem found_right {left : Option A} {right : Unit → Option A} (found : (right ()).isSome = true) :
    (left.orElse right).isSome = true := by
  cases left <;> simp_all

private theorem found_map {value : Option A} {f : A → B} (found : value.isSome = true) :
    (value.map f).isSome = true := by
  rw [Option.isSome_map]
  exact found

mutual

theorem SourceReadStep.search_complete : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → first.nextRead.isSome = true
  | _, _, _, _, _, .principal term positive checked => by
    rw [OpenExpr.nextRead.eq_def]
    apply found_left
    unfold OpenExpr.readHere
    rw [dite_eq_left positive]
    split
    · rename_i rejected
      rw [checked] at rejected
      cases rejected
    · rfl
  | _, _, _, _, _, .unary _ step => found_right (found_map step.search_complete)
  | _, _, _, _, _, .binaryLeft _ _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .binaryRight _ _ step => found_right (found_right (found_map step.search_complete))
  | _, _, _, _, _, .cap _ _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .sides _ _ step => found_right (found_right (found_map step.search_complete))
  | _, _, _, _, _, .points _ step => found_right (found_map step.search_complete)
  | _, _, _, _, _, .cutArgument _ step => found_right (found_left (found_map step.search_complete))
  | _, _, _, _, _, .cutBody _ step => found_right (found_right (found_map step.search_complete))

theorem SourceLineReadStep.search_complete : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → first.nextRead.isSome = true
  | _, _, _, _, _, .head _ _ step => found_left (found_map step.search_complete)
  | _, _, _, _, _, .tail _ _ step => found_right (found_map step.search_complete)

theorem SourcePointReadStep.search_complete : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → first.nextRead.isSome = true
  | _, _, _, _, _, .head _ _ step => found_left (found_map step.search_complete)
  | _, _, _, _, _, .tail _ _ step => found_right (found_map step.search_complete)

end

def OpenExpr.nextComputation (term : OpenExpr Γ family d) : Option {next // SourceComputationStep term next} :=
  (term.nextCut.map (fun ⟨next, step⟩ => ⟨next, .inl step⟩)).orElse
    (fun _ => term.nextRead.map (fun ⟨next, step⟩ => ⟨next, .inr step⟩))

theorem SourceComputationStep.search_complete {first next : OpenExpr Γ family d}
    (step : SourceComputationStep first next) : first.nextComputation.isSome = true := by
  rcases step with cut | read
  · apply found_left (found_map ?_)
    have present := first.nextCut_absent.trans cut.hasCut
    cases ready : first.nextCut <;> simp [ready] at present ⊢
  · exact found_right (found_map read.search_complete)

structure SourceComputationNormal (term : OpenExpr Γ family d) where
  normal : OpenExpr Γ family d
  path : SourceComputationSteps term normal
  terminal : normal.computationTerminal

/-- Normalize both ordinary cuts and checked source computations.
The result carries its actual contextual reduction and terminal proof. -/
def OpenExpr.normalizeComputations (term : OpenExpr Γ family d) : SourceComputationNormal term :=
  match found : term.nextComputation with
  | none => ⟨term, .refl _, fun next step => by
    have present := SourceComputationStep.search_complete step
    rw [found] at present
    cases present⟩
  | some ⟨next, step⟩ =>
    let rest := next.normalizeComputations
    ⟨rest.normal, .more step rest.path, rest.terminal⟩
termination_by term.computationRank
decreasing_by exact SourceComputationStep.decreases step

theorem SourceComputationNormal.sound {term : OpenExpr Γ family d} (normal : SourceComputationNormal term) :
    term.Same normal.normal :=
  sourceComputationSteps_sound normal.path

theorem OpenExpr.reaches_computationTerminal (term : OpenExpr Γ family d) :
    ∃ normal, SourceComputationSteps term normal ∧ normal.computationTerminal :=
  let result := term.normalizeComputations
  ⟨result.normal, result.path, result.terminal⟩

theorem sourceComputation_confluence_observed {term left right : OpenExpr Γ family d}
    (l : SourceComputationSteps term left) (r : SourceComputationSteps term right) :
    ∃ first next, SourceComputationSteps left first ∧ SourceComputationSteps right next ∧
      first.computationTerminal ∧ next.computationTerminal ∧ first.Same next := by
  obtain ⟨first, toFirst, firstDone⟩ := left.reaches_computationTerminal
  obtain ⟨next, toNext, nextDone⟩ := right.reaches_computationTerminal
  have fromLeft := (sourceComputationSteps_sound l).trans (sourceComputationSteps_sound toFirst)
  have fromRight := (sourceComputationSteps_sound r).trans (sourceComputationSteps_sound toNext)
  exact ⟨first, next, toFirst, toNext, firstDone, nextDone,
    OpenExpr.Same.of_observe (fun env {_} map =>
      ((fromLeft.observe env map).symm.trans (fromRight.observe env map)))⟩

namespace SourceComputationExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def atom : OpenExpr [] scalar 1 := .closed (.ordinary (.given 7))

private def composition : OpenExpr [] scalar 1 :=
  .compose () atom (.cons .top (.closed (.ordinary (.given 7))) .nil)

private def body : OpenExpr [scalar] scalar 1 :=
  .binary (checkedBody scalar scalar) (.var .here) (.var .here)

private def input : OpenExpr [] scalar 1 := composition.cut body

#guard (composition.closedRead : Option Nat) == some 7
#guard (input.closedRead : Option Nat) == some 7
#guard input.normalizeComputations.normal.nextComputation.isNone
#guard (input.normalizeComputations.normal.closedRead : Option Nat) == some 7

theorem cut_read_fork :
    SourceComputationSteps (composition.strictCutReduct body) atom ∧
      SourceComputationSteps (atom.cut body) atom := by
  refine ⟨.single (.inr (.principal _ (by decide) rfl)), ?_⟩
  exact .more (.inl (.principal atom body)) (.single (.inr (.principal _ (by decide) rfl)))

theorem input_fork :
    SourceComputationStep input (composition.strictCutReduct body) ∧
      SourceComputationStep input (atom.cut body) :=
  ⟨.inl (.principal composition body), .inr (.cutArgument body (.principal composition (by decide) rfl))⟩

end SourceComputationExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
