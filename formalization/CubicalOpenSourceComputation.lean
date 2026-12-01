import CubicalOpenSourceReadback
import CubicalOpenSourceCutReduction

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)
open ReadyCuts (Task)

variable {Γ : List Family} {family : Family} {d e : Nat}

mutual

/-- A readback turns a positive-size subterm into a code atom.
A closed atom and an ordinary variable consume no readback budget. -/
def OpenExpr.readSize : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → Nat
  | _, _, _, .closed (.ordinary (.given _)) => 0
  | _, _, _, .closed _ => 1
  | _, _, _, .var _ => 0
  | _, _, _, .unary _ child => child.readSize + 1
  | _, _, _, .binary _ left right => left.readSize + right.readSize + 1
  | _, _, _, .compose _ cap sides => cap.readSize + sides.readSize + 1
  | _, _, _, .system _ points => points.readSize + 1
  | _, _, _, .cut argument body => argument.readSize + body.readSize + 1

def OpenLines.readSize : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → Nat
  | _, _, _, .nil => 0
  | _, _, _, .cons _ body rest => body.readSize + rest.readSize

def OpenPoints.readSize : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → Nat
  | _, _, _, .nil => 0
  | _, _, _, .cons _ body rest => body.readSize + rest.readSize

end

mutual

inductive SourceReadStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → OpenExpr Γ family d → Prop
  | principal {Γ : List Family} {family : Family} {d : Nat}
      (term : OpenExpr Γ family d) {code : family.Code d}
      (positive : 0 < term.readSize) (checked : term.closedRead = some code) :
      SourceReadStep term (.closed (.ordinary (.given code)))
  | unary {Γ : List Family} {source family : Family} {d : Nat}
      (rule : Unary source family) {before after : OpenExpr Γ source d}
      (move : SourceReadStep before after) : SourceReadStep (.unary rule before) (.unary rule after)
  | binaryLeft {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) {before after : OpenExpr Γ source d}
      (right : OpenExpr Γ target d) (move : SourceReadStep before after) :
      SourceReadStep (.binary rule before right) (.binary rule after right)
  | binaryRight {Γ : List Family} {source target family : Family} {d : Nat}
      (rule : Binary source target family) (left : OpenExpr Γ source d)
      {before after : OpenExpr Γ target d} (move : SourceReadStep before after) :
      SourceReadStep (.binary rule left before) (.binary rule left after)
  | cap {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) {before after : OpenExpr Γ family d}
      (sides : OpenLines Γ family d) (move : SourceReadStep before after) :
      SourceReadStep (.compose base before sides) (.compose base after sides)
  | sides {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code (d+1)) (cap : OpenExpr Γ family d)
      {before after : OpenLines Γ family d} (move : SourceLineReadStep before after) :
      SourceReadStep (.compose base cap before) (.compose base cap after)
  | points {Γ : List Family} {family : Family} {d : Nat}
      (base : family.context.Code d) {before after : OpenPoints Γ family d}
      (move : SourcePointReadStep before after) : SourceReadStep (.system base before) (.system base after)
  | cutArgument {Γ : List Family} {source family : Family} {d : Nat}
      {before after : OpenExpr Γ source d} (body : OpenExpr (source :: Γ) family d)
      (move : SourceReadStep before after) : SourceReadStep (.cut before body) (.cut after body)
  | cutBody {Γ : List Family} {source family : Family} {d : Nat}
      (argument : OpenExpr Γ source d) {before after : OpenExpr (source :: Γ) family d}
      (move : SourceReadStep before after) : SourceReadStep (.cut argument before) (.cut argument after)

inductive SourceLineReadStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → OpenLines Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family (d+1)}
      (tail : OpenLines Γ family d) (move : SourceReadStep before after) :
      SourceLineReadStep (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family (d+1))
      {before after : OpenLines Γ family d} (move : SourceLineReadStep before after) :
      SourceLineReadStep (.cons guard body before) (.cons guard body after)

inductive SourcePointReadStep : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → OpenPoints Γ family d → Prop
  | head {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) {before after : OpenExpr Γ family d}
      (tail : OpenPoints Γ family d) (move : SourceReadStep before after) :
      SourcePointReadStep (.cons guard before tail) (.cons guard after tail)
  | tail {Γ : List Family} {family : Family} {d : Nat}
      (guard : Dimension d) (body : OpenExpr Γ family d)
      {before after : OpenPoints Γ family d} (move : SourcePointReadStep before after) :
      SourcePointReadStep (.cons guard body before) (.cons guard body after)

end

mutual

theorem SourceReadStep.sound : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → first.Same next
  | _, _, _, _, _, .principal term _ checked => term.closedRead_sound checked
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

theorem SourceLineReadStep.sound : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenLines.Same.cons rfl move.sound (OpenLines.Same.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenLines.Same.cons rfl (OpenExpr.Same.refl body) move.sound

theorem SourcePointReadStep.sound : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → first.Same next
  | _, _, _, _, _, .head _ tail move => OpenPoints.Same.cons rfl move.sound (OpenPoints.Same.refl tail)
  | _, _, _, _, _, .tail _ body move => OpenPoints.Same.cons rfl (OpenExpr.Same.refl body) move.sound

end

mutual

theorem SourceReadStep.decreases : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → next.readSize < first.readSize
  | _, _, _, _, _, .principal _ positive _ => positive
  | _, _, _, _, _, .unary _ move => Nat.add_lt_add_right move.decreases 1
  | _, _, _, _, _, .binaryLeft _ _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_right move.decreases _) 1
  | _, _, _, _, _, .binaryRight _ _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_left move.decreases _) 1
  | _, _, _, _, _, .cap _ _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_right move.decreases _) 1
  | _, _, _, _, _, .sides _ _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_left move.decreases _) 1
  | _, _, _, _, _, .points _ move => Nat.add_lt_add_right move.decreases 1
  | _, _, _, _, _, .cutArgument _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_right move.decreases _) 1
  | _, _, _, _, _, .cutBody _ move =>
    Nat.add_lt_add_right (Nat.add_lt_add_left move.decreases _) 1

theorem SourceLineReadStep.decreases : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → next.readSize < first.readSize
  | _, _, _, _, _, .head _ _ move => Nat.add_lt_add_right move.decreases _
  | _, _, _, _, _, .tail _ _ move => Nat.add_lt_add_left move.decreases _

theorem SourcePointReadStep.decreases : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → next.readSize < first.readSize
  | _, _, _, _, _, .head _ _ move => Nat.add_lt_add_right move.decreases _
  | _, _, _, _, _, .tail _ _ move => Nat.add_lt_add_left move.decreases _

end

mutual

theorem SourceReadStep.cutWeight_le : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceReadStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights ≤ first.cutWeight weights
  | _, _, _, _, _, .principal _ _ _, _ => Nat.zero_le _
  | _, _, _, _, _, .unary _ move, weights => move.cutWeight_le weights
  | _, _, _, _, _, .binaryLeft _ _ move, weights => Nat.add_le_add_right (move.cutWeight_le weights) _
  | _, _, _, _, _, .binaryRight _ _ move, weights => Nat.add_le_add_left (move.cutWeight_le weights) _
  | _, _, _, _, _, .cap _ _ move, weights => Nat.add_le_add_right (move.cutWeight_le weights) _
  | _, _, _, _, _, .sides _ _ move, weights => Nat.add_le_add_left (move.cutWeight_le weights) _
  | _, _, _, _, _, .points _ move, weights => move.cutWeight_le weights
  | _, _, _, _, _, @SourceReadStep.cutArgument _ _ _ _ first next body move, weights => by
    have head := move.cutWeight_le weights
    have inner := body.cutWeight_mono (weights.extend (next.cutWeight weights))
      (weights.extend (first.cutWeight weights)) (by
        intro family name
        cases name with
        | here => exact head
        | there _ => exact Nat.le_refl _)
    exact Nat.add_le_add_right (Nat.add_le_add head inner) 1
  | _, _, _, _, _, .cutBody argument move, weights =>
    Nat.add_le_add_right (Nat.add_le_add_left (move.cutWeight_le (weights.extend (argument.cutWeight weights))) _) 1

theorem SourceLineReadStep.cutWeight_le : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineReadStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights ≤ first.cutWeight weights
  | _, _, _, _, _, .head _ _ move, weights => Nat.add_le_add_right (move.cutWeight_le weights) _
  | _, _, _, _, _, .tail _ _ move, weights => Nat.add_le_add_left (move.cutWeight_le weights) _

theorem SourcePointReadStep.cutWeight_le : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointReadStep first next → (weights : VariableWeights Γ) →
    next.cutWeight weights ≤ first.cutWeight weights
  | _, _, _, _, _, .head _ _ move, weights => Nat.add_le_add_right (move.cutWeight_le weights) _
  | _, _, _, _, _, .tail _ _ move, weights => Nat.add_le_add_left (move.cutWeight_le weights) _

end

abbrev SourceComputationStep (first next : OpenExpr Γ family d) : Prop :=
  SourceCutStep first next ∨ SourceReadStep first next

abbrev SourceComputationSteps {Γ : List Family} {family : Family} {d : Nat} :=
  ReductionPath (SourceComputationStep (Γ := Γ) (family := family) (d := d))

def OpenExpr.computationRank (term : OpenExpr Γ family d) : Nat × Nat :=
  (term.cutWeight VariableWeights.zero, term.readSize)

theorem SourceComputationStep.decreases {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) :
    Prod.Lex Nat.lt Nat.lt next.computationRank first.computationRank := by
  rcases move with cut | read
  · exact Prod.Lex.left _ _ (cut.decreases VariableWeights.zero)
  · have le := read.cutWeight_le VariableWeights.zero
    rcases Nat.lt_or_eq_of_le le with less | same
    · exact Prod.Lex.left _ _ less
    · unfold OpenExpr.computationRank
      rw [same]
      exact Prod.Lex.right _ read.decreases

theorem SourceComputationStep.stronglyNormalizing :
    WellFounded (fun next first : OpenExpr Γ family d => SourceComputationStep first next) :=
  Subrelation.wf (fun move => SourceComputationStep.decreases move)
    (InvImage.wf OpenExpr.computationRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem SourceComputationStep.sound {first next : OpenExpr Γ family d} (move : SourceComputationStep first next) :
    first.Same next := move.elim SourceCutStep.sound SourceReadStep.sound

theorem sourceComputationSteps_sound {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) : first.Same next := by
  induction path with
  | refl term => exact OpenExpr.Same.refl term
  | more move _ tail => exact (SourceComputationStep.sound move).trans tail

theorem sourceComputationSteps_schedule_join {first next : OpenExpr Γ family d}
    (path : SourceComputationSteps first next) (env : Environment Γ d) (map : CubeSub d e)
    {left right : Task.State.{1,0} (ULift.{1} (Option (family.At e)))}
    (runLeft : Task.Steps (.prepare (first.parallelExecution env map)) left)
    (runRight : Task.Steps (.prepare (next.parallelExecution env map)) right) :
    ∃ final, Task.Steps left final ∧ Task.Steps right final :=
  (sourceComputationSteps_sound path).parallel_join env map runLeft runRight

def OpenExpr.computationTerminal (term : OpenExpr Γ family d) : Prop :=
  ∀ next, ¬ SourceComputationStep term next

theorem OpenExpr.computationTerminal_cutFree {term : OpenExpr Γ family d}
    (terminal : term.computationTerminal) : term.cutFree = true :=
  (term.cutFree_iff_terminal).mpr (fun next cut => terminal next (.inl cut))

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
