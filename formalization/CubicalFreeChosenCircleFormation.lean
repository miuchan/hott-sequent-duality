import CubicalFreeCircleAnnotatedBoundary
import CubicalFreeChosenCircleReification

namespace NatCubical.Glue.Sections.FreeChosenCircleFormation

open BoundSides (CubeSub profileDimension)
open FreeChosenCircle (Syntax Rows Checked Valid ValidRows quote space)
open FreeCircleInterpretation (Compatible)
open ScheduledCircleSystems (WholeRow)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open FreeCircleAnnotatedBoundary (baseLanguage)
open JudgementCompiler (wallLine Overlap)

/-- An effective comparison on formed terms is sufficient to decide
formation of arbitrary finite terms in the extended circle syntax. -/
structure Comparison where
  equal : {d : Nat} → Checked d → Checked d → Bool
  correct : ∀ {d} (left right : Checked d),
    equal left right = true ↔ quote left.property = quote right.property

abbrev Comparison.language (comparison : Comparison) : Language where
  family := space
  Code := Checked
  denote term := quote term.property
  rename term sub := ⟨.pull sub term.val, .pull sub term.property⟩
  rename_denote _ _ := rfl
  equal := comparison.equal
  equal_iff := comparison.correct
  derivation term := .given (family := space) (quote term.property)

abbrev Comparison.over (comparison : Comparison) : CodedMap comparison.language baseLanguage where
  map := FreeCircleInterpretation.forget.{0,0} space
  encode _ := ()
  sound _ := rfl

private def rowValue {comparison : Comparison} (row : Row comparison.language d) : WholeRow space d :=
  ⟨row.guard, quote row.line.property⟩

def Comparison.table (comparison : Comparison) : (rows : Rows d) → ValidRows rows →
    List (Row comparison.language d)
  | .nil, _ => []
  | .cons guard line rest, typed =>
    let head : Valid line := by cases typed; assumption
    let tail : ValidRows rest := by cases typed; assumption
    ⟨profileDimension guard, ⟨line, head⟩⟩ :: comparison.table rest tail

theorem Comparison.table_values (comparison : Comparison) :
    (rows : Rows d) → (typed : ValidRows rows) →
      (comparison.table rows typed).map rowValue = FreeChosenCircle.quotientRows rows typed
  | .nil, _ => rfl
  | .cons _ _ rest, .cons _ tail => congrArg (_ :: ·) (comparison.table_values rest tail)

def Comparison.rawBox (comparison : Comparison) (cap : Checked d)
    (rows : Rows d) (typed : ValidRows rows) : RawBox comparison.language baseLanguage d :=
  ⟨(), cap, comparison.table rows typed⟩

private abbrev capValue (cap : Checked d) :
    ScheduledCircleMotive.Outcome (Map.identityMap space) d :=
  ⟨quote cap.property, quote cap.property, rfl⟩

private theorem compatible_iff (comparison : Comparison)
    (raw : RawBox comparison.language baseLanguage d) :
    RawBox.Valid comparison.over raw ↔ Compatible (capValue raw.cap) (raw.rows.map rowValue) := by
  let test := fun (left right : Row comparison.language d) =>
    Overlap (wallLine space (Extent.formula left.guard) (rowValue left).line)
      (wallLine space (Extent.formula right.guard) (rowValue right).line)
  constructor
  · intro valid
    have pair : raw.rows.Pairwise test := valid.agrees
    have flipped := pair.imp (by
      intro left right agrees
      change test right left
      exact fun sub rightActive leftActive => (agrees sub leftActive rightActive).symm)
    constructor
    · intro first firstIn next nextIn e sub firstActive nextActive
      obtain ⟨left, leftIn, rfl⟩ := List.mem_map.mp firstIn
      obtain ⟨right, rightIn, rfl⟩ := List.mem_map.mp nextIn
      exact List.Pairwise.forall_of_forall_of_flip
        (by intro row listed; exact fun sub _ _ => rfl)
        pair flipped leftIn rightIn sub firstActive nextActive
    · intro row listed e sub active
      obtain ⟨field, present, rfl⟩ := List.mem_map.mp listed
      exact valid.lower field present sub active
  · intro compatible
    constructor
    · rfl
    · intro row listed e sub active
      exact compatible.lower _ (List.mem_map_of_mem listed) sub active
    · intro row listed e sub active
      rfl
    · have pairs : raw.rows.Pairwise test := List.pairwise_of_forall_mem_list fun left leftIn right rightIn =>
        compatible.overlap _ (List.mem_map_of_mem leftIn) _ (List.mem_map_of_mem rightIn)
      exact pairs

theorem Comparison.boundary_iff (comparison : Comparison) {cap : Syntax d} {rows : Rows d}
    (lower : Valid cap) (sides : ValidRows rows) :
    (comparison.rawBox ⟨cap, lower⟩ rows sides).check comparison.over = true ↔
      ∀ alg : FreeChosenCircle.Algebra,
        Compatible (over := Map.identityMap alg.space) ⟨cap.read alg, cap.read alg, rfl⟩ (rows.read alg) := by
  rw [RawBox.check_iff, compatible_iff]
  change Compatible (capValue ⟨cap, lower⟩) ((comparison.table rows sides).map rowValue) ↔ _
  rw [comparison.table_values]
  constructor
  · intro checked alg
    have fit := FreeChosenCircle.map_compatible (FreeChosenCircle.interpretation alg) checked
    rw [FreeChosenCircle.observeRows] at fit
    exact fit
  · exact FreeChosenCircle.quotientRows_compatible lower sides

mutual

/-- Determine validity by testing actual generalized charts, without a
test over the class of all circle algebras. -/
def Comparison.decideValid (comparison : Comparison) : (term : Syntax d) → Decidable (Valid term)
  | .seed term checked => .isTrue (.seed term checked)
  | .pull sub body =>
    match comparison.decideValid body with
    | .isTrue valid => .isTrue (.pull sub valid)
    | .isFalse invalid => .isFalse (fun proposed => by cases proposed; exact invalid ‹_›)
  | .hcomp cap rows =>
    match comparison.decideValid cap, comparison.decideRows rows with
    | .isFalse bad, _ => .isFalse (fun proposed => by cases proposed; exact bad ‹_›)
    | .isTrue _, .isFalse bad => .isFalse (fun proposed => by cases proposed; exact bad ‹_›)
    | .isTrue lower, .isTrue sides =>
      if positive : (comparison.rawBox ⟨cap, lower⟩ rows sides).check comparison.over = true then
        .isTrue (.hcomp lower sides ((comparison.boundary_iff lower sides).mp positive))
      else
        .isFalse (fun proposed => by
          cases proposed with
          | hcomp _ _ laws => exact positive ((comparison.boundary_iff lower sides).mpr laws))
termination_by structural term => term

def Comparison.decideRows (comparison : Comparison) : (rows : Rows d) → Decidable (ValidRows rows)
  | .nil => .isTrue .nil
  | .cons _ line rest =>
    match comparison.decideValid line, comparison.decideRows rest with
    | .isTrue head, .isTrue tail => .isTrue (.cons head tail)
    | .isFalse bad, _ => .isFalse (fun proposed => by cases proposed; exact bad ‹_›)
    | .isTrue _, .isFalse bad => .isFalse (fun proposed => by cases proposed; exact bad ‹_›)
termination_by structural rows => rows

end

/-- The native equality test gives the effective checker on all
extended circle terms, including every signed substitution. -/
def comparison : Comparison where
  equal first next := FreeChosenCircleNormalization.compareCube (quote first.property) (quote next.property)
  correct first next := FreeChosenCircleNormalization.compareCube_exact (quote first.property) (quote next.property)

def check (term : Syntax d) : Bool :=
  @decide (Valid term) (comparison.decideValid term)

theorem check_iff (term : Syntax d) : check term = true ↔ Valid term := by
  letI : Decidable (Valid term) := comparison.decideValid term
  exact iff_of_eq (@decide_eq_true_eq (Valid term) _)

/-- The end-to-end interface for finite syntax. A malformed boundary is
rejected before evaluation. A formed input returns a checked expression
using only atoms and homogeneous composition. -/
def normalize? (term : Syntax d) (sub : CubeSub d e) : Option (Checked e) :=
  match comparison.decideValid term with
  | .isFalse _ => none
  | .isTrue typed => some (FreeChosenCircleReification.normalizeAt ⟨term, typed⟩ sub)

theorem normalize?_exact (term : Syntax d) (typed : Valid term) (sub : CubeSub d e) :
    ∃ result : Checked e, normalize? term sub = some result ∧
      FreeChosenCircleReification.CutFree result.val ∧
      quote result.property = FreeChosenCircle.substitute (quote typed) sub := by
  unfold normalize?
  split
  · rename_i invalid _
    exact False.elim (invalid typed)
  · rename_i checked _
    exact ⟨_, rfl, FreeChosenCircleReification.normalizeAt_cutFree ⟨term, checked⟩ sub,
      FreeChosenCircleReification.normalizeAt_exact ⟨term, checked⟩ sub⟩

theorem normalize?_rejected (term : Syntax d) (sub : CubeSub d e) :
    normalize? term sub = none ↔ ¬ Valid term := by
  unfold normalize?
  split
  · rename_i invalid _
    exact ⟨fun _ => invalid, fun _ => rfl⟩
  · rename_i typed _
    constructor
    · intro equality _
      cases equality
    · exact fun invalid => (invalid typed).elim

namespace Examples

private def base : Syntax d :=
  .seed (.atom .base) (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _)

private def loopAt (argument : BoundSides.Dimension d) : Syntax d :=
  .seed (.atom (.loop argument)) (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _)

private def emptyStage : Syntax 1 := .hcomp base .nil
private def wrongWall : Syntax 1 := .hcomp base (.cons [] (loopAt (.literal 1 true)) .nil)
private def fullWall : Syntax 1 := .hcomp base (.cons [] (loopAt (.literal 0 true)) .nil)
private def properWall : Syntax 1 :=
  .hcomp base (.cons [(0, true)] (loopAt (.literal 0 true)) .nil)

#guard check emptyStage
#guard !check wrongWall
#guard check fullWall
#guard check properWall
#guard !check (.pull (CubeSub.close false) wrongWall)
#guard (normalize? properWall (CubeSub.close true)).isSome
#guard (normalize? wrongWall CubeSub.identity).isNone

end Examples

end NatCubical.Glue.Sections.FreeChosenCircleFormation
