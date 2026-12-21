import CubicalOpenSourceCutWeight
import CubicalOpenSourceCutSoundness
import CubicalParallelOpenCutMachine

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)
open ReadyCuts (Task)

variable {Γ : List Family} {family source target : Family} {d e : Nat}

mutual

/-- Contract a strict principal cut in any ordinary expression position. -/
inductive SourceCutStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OpenExpr Γ family d → Prop
  | principal {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) family d) :
      SourceCutStep (.cut argument body) (argument.strictCutReduct body)
  | unary {Γ : List Family} {source family : Family} {d : Nat}
      (rule : Unary source family) {before after : OpenExpr Γ source d}
      (move : SourceCutStep before after) : SourceCutStep (.unary rule before) (.unary rule after)
  | binaryLeft {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) {before after : OpenExpr Γ source d}
      (right : OpenExpr Γ target d) (move : SourceCutStep before after) :
      SourceCutStep (.binary rule before right) (.binary rule after right)
  | binaryRight {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) (left : OpenExpr Γ source d)
      {before after : OpenExpr Γ target d} (move : SourceCutStep before after) :
      SourceCutStep (.binary rule left before) (.binary rule left after)
  | cap {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) {before after : OpenExpr Γ family d}
      (sides : OpenLines Γ family d) (move : SourceCutStep before after) :
      SourceCutStep (.compose base before sides) (.compose base after sides)
  | sides {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) (cap : OpenExpr Γ family d)
      {before after : OpenLines Γ family d} (move : SourceLineCutStep before after) :
      SourceCutStep (.compose base cap before) (.compose base cap after)
  | points {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code d) {before after : OpenPoints Γ family d}
      (move : SourcePointCutStep before after) : SourceCutStep (.system base before) (.system base after)
  | cutArgument {Γ : List Family} {source family : Family} {d : Nat}
      {before after : OpenExpr Γ source d} (body : OpenExpr (source :: Γ) family d)
      (move : SourceCutStep before after) : SourceCutStep (.cut before body) (.cut after body)
  | cutBody {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) {before after : OpenExpr (source :: Γ) family d}
      (move : SourceCutStep before after) : SourceCutStep (.cut argument before) (.cut argument after)

inductive SourceLineCutStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OpenLines Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family (d+1)}
      (tail : OpenLines Γ family d) (move : SourceCutStep before after) :
      SourceLineCutStep (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family (d+1))
      {before after : OpenLines Γ family d} (move : SourceLineCutStep before after) :
      SourceLineCutStep (.cons guard body before) (.cons guard body after)

inductive SourcePointCutStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OpenPoints Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family d}
      (tail : OpenPoints Γ family d) (move : SourceCutStep before after) :
      SourcePointCutStep (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family d)
      {before after : OpenPoints Γ family d} (move : SourcePointCutStep before after) :
      SourcePointCutStep (.cons guard body before) (.cons guard body after)

end

mutual

theorem SourceCutStep.decreases : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights < first.cutWeight weights
  | _, _, _, _, _, .principal argument body, weights => by
    simp only [OpenExpr.strictCutReduct, OpenExpr.cutWeight, OpenExpr.cutWeight_single]
    exact Nat.lt_succ_self _
  | _, _, _, _, _, .unary _ move, weights => move.decreases weights
  | _, _, _, _, _, .binaryLeft _ _ move, weights => Nat.add_lt_add_right (move.decreases weights) _
  | _, _, _, _, _, .binaryRight _ _ move, weights => Nat.add_lt_add_left (move.decreases weights) _
  | _, _, _, _, _, .cap _ _ move, weights => Nat.add_lt_add_right (move.decreases weights) _
  | _, _, _, _, _, .sides _ _ move, weights => Nat.add_lt_add_left (move.decreases weights) _
  | _, _, _, _, _, .points _ move, weights => move.decreases weights
  | _, _, _, _, _, @SourceCutStep.cutArgument _ _ _ _ first next body move, weights => by
    have head := move.decreases weights
    have inner := body.cutWeight_mono (weights.extend (next.cutWeight weights))
      (weights.extend (first.cutWeight weights)) (by
        intro family name
        cases name with
        | here => exact Nat.le_of_lt head
        | there _ => exact Nat.le_refl _)
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le head inner) 1
  | _, _, _, _, _, .cutBody argument move, weights => by
    have inner := move.decreases (weights.extend (argument.cutWeight weights))
    exact Nat.add_lt_add_right (Nat.add_lt_add_left inner _) 1

theorem SourceLineCutStep.decreases : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights < first.cutWeight weights
  | _, _, _, _, _, .head _ _ move, weights => Nat.add_lt_add_right (move.decreases weights) _
  | _, _, _, _, _, .tail _ _ move, weights => Nat.add_lt_add_left (move.decreases weights) _

theorem SourcePointCutStep.decreases : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights < first.cutWeight weights
  | _, _, _, _, _, .head _ _ move, weights => Nat.add_lt_add_right (move.decreases weights) _
  | _, _, _, _, _, .tail _ _ move, weights => Nat.add_lt_add_left (move.decreases weights) _

end

theorem SourceCutStep.stronglyNormalizing :
    WellFounded (fun next first : OpenExpr Γ family d => SourceCutStep first next) :=
  Subrelation.wf (fun move => move.decreases VariableWeights.zero)
    (measure (fun term : OpenExpr Γ family d => term.cutWeight VariableWeights.zero)).wf

theorem OpenLines.Same.refl (lines : OpenLines Γ family d) : lines.Same lines :=
  fun env {_} _ => (lines.instantiate env).elaborate_equivalent (fun _ _ => rfl)

theorem OpenPoints.Same.refl (points : OpenPoints Γ family d) : points.Same points :=
  fun env {_} _ => (points.instantiate env).elaborate_equivalent (fun _ _ => rfl)

mutual

theorem SourceCutStep.sound : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.Same next
  | _, _, _, _, _, .principal argument body => argument.strictCut_same body
  | _, _, _, _, _, .unary rule move => OpenExpr.Same.unary rule move.sound
  | _, _, _, _, _, .binaryLeft rule right move =>
    OpenExpr.Same.binary rule move.sound (OpenExpr.Same.refl right)
  | _, _, _, _, _, .binaryRight rule left move =>
    OpenExpr.Same.binary rule (OpenExpr.Same.refl left) move.sound
  | _, _, _, _, _, .cap _ sides move => OpenExpr.Same.compose rfl move.sound (OpenLines.Same.refl sides)
  | _, _, _, _, _, .sides _ cap move => OpenExpr.Same.compose rfl (OpenExpr.Same.refl cap) move.sound
  | _, _, _, _, _, .points _ move => OpenExpr.Same.system rfl move.sound
  | _, _, _, _, _, .cutArgument body move => OpenExpr.Same.cut move.sound (OpenExpr.Same.refl body)
  | _, _, _, _, _, .cutBody argument move => OpenExpr.Same.cut (OpenExpr.Same.refl argument) move.sound

theorem SourceLineCutStep.sound : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenLines.Same.cons rfl move.sound (OpenLines.Same.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenLines.Same.cons rfl (OpenExpr.Same.refl body) move.sound

theorem SourcePointCutStep.sound : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenPoints.Same.cons rfl move.sound (OpenPoints.Same.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenPoints.Same.cons rfl (OpenExpr.Same.refl body) move.sound

end

abbrev SourceCutSteps {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourceCutStep (Γ := Γ) (family := family) (d := d))

theorem sourceCutSteps_sound {first next : OpenExpr Γ family d} (steps : SourceCutSteps first next) :
    first.Same next := by
  induction steps with
  | refl term => exact OpenExpr.Same.refl term
  | more move _ ih => exact move.sound.trans ih

theorem sourceCutSteps_schedule_join {first next : OpenExpr Γ family d} (steps : SourceCutSteps first next)
    (env : Environment Γ d) (map : CubeSub d e)
    {left right : Task.State.{1,0} (ULift.{1} (Option (family.At e)))}
    (runLeft : Task.Steps (.prepare (first.parallelExecution env map)) left)
    (runRight : Task.Steps (.prepare (next.parallelExecution env map)) right) :
    ∃ final, Task.Steps left final ∧ Task.Steps right final :=
  (sourceCutSteps_sound steps).parallel_join env map runLeft runRight

mutual

def OpenExpr.cutFree : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → Bool
  | _, _, _, .closed _ | _, _, _, .var _ => true
  | _, _, _, .unary _ child => child.cutFree
  | _, _, _, .binary _ left right => left.cutFree && right.cutFree
  | _, _, _, .compose _ cap sides => cap.cutFree && sides.cutFree
  | _, _, _, .system _ points => points.cutFree
  | _, _, _, .cut _ _ => false

def OpenLines.cutFree : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → Bool
  | _, _, _, .nil => true
  | _, _, _, .cons _ body rest => body.cutFree && rest.cutFree

def OpenPoints.cutFree : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → Bool
  | _, _, _, .nil => true
  | _, _, _, .cons _ body rest => body.cutFree && rest.cutFree

end

mutual

/-- Choose the first redex, retaining a certificate of the contextual step. -/
def OpenExpr.nextCut : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → Option {next // SourceCutStep term next}
  | _, _, _, .closed _ | _, _, _, .var _ => none
  | _, _, _, .unary rule child =>
    child.nextCut.map (fun ⟨next, move⟩ => ⟨.unary rule next, .unary rule move⟩)
  | _, _, _, .binary rule left right =>
    (left.nextCut.map (fun ⟨next, move⟩ => ⟨.binary rule next right, .binaryLeft rule right move⟩)).orElse
      (fun _ => right.nextCut.map (fun ⟨next, move⟩ => ⟨.binary rule left next, .binaryRight rule left move⟩))
  | _, _, _, .compose base cap sides =>
    (cap.nextCut.map (fun ⟨next, move⟩ => ⟨.compose base next sides, .cap base sides move⟩)).orElse
      (fun _ => sides.nextCut.map (fun ⟨next, move⟩ => ⟨.compose base cap next, .sides base cap move⟩))
  | _, _, _, .system base points =>
    points.nextCut.map (fun ⟨next, move⟩ => ⟨.system base next, .points base move⟩)
  | _, _, _, .cut argument body => some ⟨argument.strictCutReduct body, .principal argument body⟩

def OpenLines.nextCut : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → Option {next // SourceLineCutStep lines next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextCut.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextCut.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

def OpenPoints.nextCut : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → Option {next // SourcePointCutStep points next}
  | _, _, _, .nil => none
  | _, _, _, .cons guard body rest =>
    (body.nextCut.map (fun ⟨next, move⟩ => ⟨.cons guard next rest, .head guard rest move⟩)).orElse
      (fun _ => rest.nextCut.map (fun ⟨next, move⟩ => ⟨.cons guard body next, .tail guard body move⟩))

end

private theorem absent_orElse (first : Option α) (next : Unit → Option α) :
    (first.orElse next).isNone = (first.isNone && (next ()).isNone) := by
  cases first <;> rfl

mutual

theorem OpenExpr.nextCut_absent : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → term.nextCut.isNone = term.cutFree
  | _, _, _, .closed _ | _, _, _, .var _ | _, _, _, .cut _ _ => rfl
  | _, _, _, .unary _ child => by
    simp only [OpenExpr.nextCut, Option.isNone_map, OpenExpr.cutFree, child.nextCut_absent]
  | _, _, _, .binary _ left right => by
    simp only [OpenExpr.nextCut, absent_orElse, Option.isNone_map, OpenExpr.cutFree,
      left.nextCut_absent, right.nextCut_absent]
  | _, _, _, .compose _ cap sides => by
    simp only [OpenExpr.nextCut, absent_orElse, Option.isNone_map, OpenExpr.cutFree,
      cap.nextCut_absent, sides.nextCut_absent]
  | _, _, _, .system _ points => by
    simp only [OpenExpr.nextCut, Option.isNone_map, OpenExpr.cutFree, points.nextCut_absent]

theorem OpenLines.nextCut_absent : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → lines.nextCut.isNone = lines.cutFree
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ body rest => by
    simp only [OpenLines.nextCut, absent_orElse, Option.isNone_map, OpenLines.cutFree,
      body.nextCut_absent, rest.nextCut_absent]

theorem OpenPoints.nextCut_absent : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → points.nextCut.isNone = points.cutFree
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ body rest => by
    simp only [OpenPoints.nextCut, absent_orElse, Option.isNone_map, OpenPoints.cutFree,
      body.nextCut_absent, rest.nextCut_absent]

end

mutual

theorem SourceCutStep.hasCut : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → first.cutFree = false
  | _, _, _, _, _, .principal _ _ => rfl
  | _, _, _, _, _, .unary _ move => move.hasCut
  | _, _, _, _, _, .binaryLeft _ _ move => by simp [OpenExpr.cutFree, move.hasCut]
  | _, _, _, _, _, .binaryRight _ _ move => by simp [OpenExpr.cutFree, move.hasCut]
  | _, _, _, _, _, .cap _ _ move => by simp [OpenExpr.cutFree, move.hasCut]
  | _, _, _, _, _, .sides _ _ move => by simp [OpenExpr.cutFree, move.hasCut]
  | _, _, _, _, _, .points _ move => move.hasCut
  | _, _, _, _, _, .cutArgument _ _ => rfl
  | _, _, _, _, _, .cutBody _ _ => rfl

theorem SourceLineCutStep.hasCut : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → first.cutFree = false
  | _, _, _, _, _, .head _ _ move => by simp [OpenLines.cutFree, move.hasCut]
  | _, _, _, _, _, .tail _ _ move => by simp [OpenLines.cutFree, move.hasCut]

theorem SourcePointCutStep.hasCut : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → first.cutFree = false
  | _, _, _, _, _, .head _ _ move => by simp [OpenPoints.cutFree, move.hasCut]
  | _, _, _, _, _, .tail _ _ move => by simp [OpenPoints.cutFree, move.hasCut]

end

theorem OpenExpr.cutFree_iff_terminal (term : OpenExpr Γ family d) :
    term.cutFree = true ↔ ∀ next, ¬SourceCutStep term next := by
  constructor
  · intro free next move
    exact Bool.noConfusion (free.symm.trans move.hasCut)
  · intro terminal
    rw [← term.nextCut_absent]
    cases term.nextCut with
    | none => rfl
    | some found => exact (terminal _ found.property).elim

structure SourceCutNormal (term : OpenExpr Γ family d) where
  normal : OpenExpr Γ family d
  steps : SourceCutSteps term normal
  cutFree : normal.cutFree = true

/-- Produce a cut-free source expression and its contraction sequence. -/
def OpenExpr.eliminateSourceCuts (term : OpenExpr Γ family d) : SourceCutNormal term :=
  match found : term.nextCut with
  | none =>
    ⟨term, .refl _, by rw [← term.nextCut_absent, found]; rfl⟩
  | some ⟨next, move⟩ =>
    let rest := next.eliminateSourceCuts
    ⟨rest.normal, .more move rest.steps, rest.cutFree⟩
termination_by term.cutWeight VariableWeights.zero
decreasing_by exact move.decreases VariableWeights.zero

theorem SourceCutNormal.sound {term : OpenExpr Γ family d} (normal : SourceCutNormal term) :
    term.Same normal.normal :=
  sourceCutSteps_sound normal.steps

/-- Divergent source schedules have cut-free descendants with the same
typed observations in every ordinary environment and signed chart. -/
theorem sourceCut_confluence_observed {term left right : OpenExpr Γ family d}
    (l : SourceCutSteps term left) (r : SourceCutSteps term right) :
    ∃ first next, SourceCutSteps left first ∧ SourceCutSteps right next ∧
      first.cutFree = true ∧ next.cutFree = true ∧ first.Same next := by
  let first := left.eliminateSourceCuts
  let next := right.eliminateSourceCuts
  have fromL := (sourceCutSteps_sound l).trans first.sound
  have fromR := (sourceCutSteps_sound r).trans next.sound
  exact ⟨first.normal, next.normal, first.steps, next.steps, first.cutFree, next.cutFree,
    OpenExpr.Same.of_observe (fun env {_} sub =>
      ((fromL.observe env sub).symm.trans (fromR.observe env sub)))⟩

namespace SourceCutExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def repeated (argument : OpenExpr Γ scalar d) : OpenExpr Γ scalar d :=
  .cut argument (.binary (checkedBody scalar scalar) (.var .here) (.var .here))

private def input : OpenExpr [] scalar 1 :=
  .compose () (repeated (.closed (.ordinary (.given 7))))
    (.cons (.literal 0 true)
      (repeated (.system () (.cons (.literal 1 true) (repeated (.closed (.ordinary (.given 7)))) .nil)))
      .nil)

private def invalid : OpenExpr [] scalar 1 :=
  .cut (.closed (.system (family := scalar) () .nil)) (.closed (.ordinary (.given 9)))

#guard input.eliminateSourceCuts.normal.cutFree
#guard (input.eliminateSourceCuts.normal.inferAt empty CubeSub.identity : Option Nat) == some 7
#guard (invalid.eliminateSourceCuts.normal.inferAt empty CubeSub.identity).isNone

end SourceCutExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
