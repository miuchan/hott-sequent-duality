import SyntacticCwFHammockAdjoinTerminalHypercovers
import SyntacticCwFHammockReversalData

namespace SyntacticCwF.Hammock.AdjoinTerminal

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)
open Reversals (WeakArrow Reversal FibreMove CartesianAlong ReversalSystem)

universe u

noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C)
  (good : ∀ {A X Y}, C.Hom A X → C.Hom A Y → Prop)

/-- The old joint condition is preserved, and the new identity
    reversal has a tautological joint condition. -/
def extendedGood : ∀ {A X Y : (category C).Obj}, (category C).Hom A X → (category C).Hom A Y → Prop
  | some _, some _, some _, cover, exit => good cover exit
  | none, none, none, _, _ => True
  | _, _, _, _, _ => False

private def includeArrow (arrow : WeakArrow M) : WeakArrow (marking M) :=
  ⟨some arrow.source, some arrow.target, arrow.value, arrow.weak⟩

private def terminalArrow : WeakArrow (marking M) := ⟨none, none, PUnit.unit, trivial⟩

private inductive ArrowKind : WeakArrow (marking M) → Type (u+1)
  | old (arrow : WeakArrow M) : ArrowKind (includeArrow M arrow)
  | terminal : ArrowKind (terminalArrow M)

private def arrowKind (arrow : WeakArrow (marking M)) : ArrowKind M arrow := by
  rcases arrow with ⟨_ | _, _ | _, value, marked⟩
  · cases value
    exact .terminal
  · exact value.elim
  · contradiction
  · exact ArrowKind.old (⟨_, _, value, marked⟩ : WeakArrow M)

section Old

variable {arrow : WeakArrow M}

private abbrev Old := Reversal V.weak good arrow
private abbrev Lifted := Reversal (marking V).weak (extendedGood good) (includeArrow M arrow)
private abbrev oldFibre := Reversals.fibre V.weak good arrow
private abbrev liftedFibre := Reversals.fibre (marking V).weak (extendedGood good) (includeArrow M arrow)

private def includeReversal (r : Old M V good (arrow := arrow)) : Lifted M V good (arrow := arrow) :=
  ⟨some r.apex, r.cover, r.coverIn, r.exit, r.functional, r.unit, r.unitWeak, r.coverRead, r.exitRead⟩

private def readReversal (r : Lifted M V good (arrow := arrow)) : Old M V good (arrow := arrow) :=
  match r with
  | ⟨none, cover, _, _, _, _, _, _, _⟩ => cover.elim
  | ⟨some A, cover, coverIn, exit, functional, unit, unitWeak, coverRead, exitRead⟩ =>
    ⟨A, cover, coverIn, exit, functional, unit, unitWeak, coverRead, exitRead⟩

private def includeMove {a b : Old M V good (arrow := arrow)} (move : FibreMove a b) :
    FibreMove (includeReversal M V good a) (includeReversal M V good b) :=
  ⟨move.apex, move.cover, move.exit, move.unit⟩

private def readMove {a b : Lifted M V good (arrow := arrow)} (move : FibreMove a b) :
    FibreMove (readReversal M V good a) (readReversal M V good b) := by
  rcases a with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
  · exact cover.elim
  · rcases b with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
    · exact cover.elim
    · exact ⟨move.apex, move.cover, move.exit, move.unit⟩

private def includeFibre : Functor (oldFibre M V good (arrow := arrow)) (liftedFibre M V good (arrow := arrow)) where
  obj := includeReversal M V good
  map := includeMove M V good
  map_id _ := rfl
  map_comp _ _ := rfl

private def readFibre : Functor (liftedFibre M V good (arrow := arrow)) (oldFibre M V good (arrow := arrow)) where
  obj := readReversal M V good
  map := readMove M V good
  map_id r := by
    rcases r with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
    · exact cover.elim
    · rfl
  map_comp {a b c} first next := by
    rcases a with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
    · exact cover.elim
    · rcases b with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
      · exact cover.elim
      · rcases c with ⟨_ | _, cover, _, _, _, _, _, _, _⟩
        · exact cover.elim
        · rfl

private theorem liftedRead :
    (readFibre M V good (arrow := arrow)).comp (includeFibre M V good) = Nerve.identity _ := by
  refine Functor.ext_pointwise ?_ ?_
  · rintro ⟨_ | _, cover, _, _, _, _, _, _, _⟩
    · exact cover.elim
    · rfl
  · rintro ⟨_ | _, cover, _, _, _, _, _, _, _⟩ ⟨_ | _, nextCover, _, _, _, _, _, _, _⟩ move
    · exact cover.elim
    · exact cover.elim
    · exact nextCover.elim
    · rfl

private def oldContraction (contract : Contraction (oldFibre M V good (arrow := arrow))) :
    Contraction (liftedFibre M V good (arrow := arrow)) :=
  contract.retractAlong (readFibre M V good) (includeFibre M V good) (liftedRead M V good ▸ .refl _)

end Old

section Cartesian

variable {first next : WeakArrow M}

private def includeSquare (square : WeakArrow.Square first next) :
    WeakArrow.Square (includeArrow M first) (includeArrow M next) :=
  ⟨square.source, square.target, square.sourceWeak, square.targetWeak, square.commutes⟩

private def readSquare (square : WeakArrow.Square (includeArrow M first) (includeArrow M next)) :
    WeakArrow.Square first next :=
  ⟨square.source, square.target, square.sourceWeak, square.targetWeak, square.commutes⟩

private theorem squareRead (square : WeakArrow.Square (includeArrow M first) (includeArrow M next)) :
    includeSquare M (readSquare M square) = square := by
  cases square
  rfl

private def includeCartesian (square : WeakArrow.Square first next) (target : Old M V good (arrow := next))
    (old : CartesianAlong square target) : CartesianAlong (includeSquare M square) (includeReversal M V good target) where
  pull := includeReversal M V good old.pull
  comparison := old.comparison
  cover := old.cover
  exit := old.exit
  unit := old.unit
  lift {source} h a b c := by
    rcases source with ⟨_ | _, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
    · exact cover.elim
    · let source : Old M V good (arrow := first) :=
        ⟨_, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
      exact includeMove M V good (old.lift (source := source) h a b c)
  lift_factors {source} h a b c := by
    rcases source with ⟨_ | _, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
    · exact cover.elim
    · let source : Old M V good (arrow := first) :=
        ⟨_, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
      exact old.lift_factors (source := source) h a b c
  lift_unique {source} h a b c other reads := by
    rcases source with ⟨_ | _, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
    · exact cover.elim
    · let source : Old M V good (arrow := first) :=
        ⟨_, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
      let candidate : FibreMove source old.pull := ⟨other.apex, other.cover, other.exit, other.unit⟩
      have unique := old.lift_unique (source := source) h a b c candidate reads
      exact FibreMove.ext (congrArg (fun map : FibreMove source old.pull => map.apex) unique)

private def oldCartesian (system : ReversalSystem M V.weak good)
    (square : WeakArrow.Square (includeArrow M first) (includeArrow M next)) (target : Lifted M V good (arrow := next)) :
    CartesianAlong square target := by
  rcases target with ⟨_ | _, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
  · exact cover.elim
  · let target : Old M V good (arrow := next) :=
      ⟨_, cover, covered, exit, valid, sectionMap, sectionWeak, sectionCover, sectionExit⟩
    exact squareRead M square ▸ includeCartesian M V good (readSquare M square) target
      (system.cartesian (readSquare M square) target)

end Cartesian

section Terminal

private abbrev Top := Reversal (marking V).weak (extendedGood good) (terminalArrow M)
private abbrev topFibre := Reversals.fibre (marking V).weak (extendedGood good) (terminalArrow M)

private def unitReversal : Top M V good :=
  ⟨none, PUnit.unit, trivial, PUnit.unit, trivial, PUnit.unit, trivial, rfl, rfl⟩

private theorem topNamed (r : Top M V good) : r = unitReversal M V good := by
  rcases r with ⟨_ | _, cover, coverIn, exit, functional, sectionMap, weakness, coverRead, exitRead⟩
  · cases cover
    cases exit
    cases sectionMap
    rfl
  · contradiction

private def topContraction : Contraction (topFibre M V good) where
  center := unitReversal M V good
  homotopy := .step (Nerve.transformationHomotopy {
    component r := topNamed M V good r ▸ (topFibre M V good).id (unitReversal M V good)
    natural {first next} move := by
      apply Reversals.FibreMove.ext
      have a := topNamed M V good first
      have b := topNamed M V good next
      cases a
      cases b
      exact Subsingleton.elim (α := PUnit) _ _ })

private def topCartesian (square : WeakArrow.Square (terminalArrow M) (terminalArrow M)) (target : Top M V good) :
    CartesianAlong square target := by
  rw [topNamed M V good target]
  refine {
    pull := unitReversal M V good
    comparison := PUnit.unit
    cover := Subsingleton.elim (α := PUnit) _ _
    exit := Subsingleton.elim (α := PUnit) _ _
    unit := Subsingleton.elim (α := PUnit) _ _
    lift := ?_
    lift_factors := ?_
    lift_unique := ?_ }
  · intro source _ _ _ _
    rw [topNamed M V good source]
    exact (topFibre M V good).id _
  · intros
    exact Subsingleton.elim (α := PUnit) _ _
  · intros
    apply FibreMove.ext
    exact Subsingleton.elim (α := PUnit) _ _

end Terminal

/-- Chosen reversals extend through a formally adjoined terminal.
    Every weak square stays in an original component or at the new identity. -/
def reversals (old : ReversalSystem M V.weak good) :
    ReversalSystem (marking M) (marking V).weak (extendedGood good) where
  contracts arrow := by
    cases arrowKind M arrow with
    | terminal => exact topContraction M V good
    | old arrow => exact oldContraction M V good (old.contracts arrow)
  cartesian {first next} square target := by
    cases arrowKind M first with
    | terminal =>
      cases arrowKind M next with
      | terminal => exact topCartesian M V good square target
      | old _ => exact square.source.elim
    | old _ =>
      cases arrowKind M next with
      | terminal => exact False.elim square.sourceWeak
      | old _ => exact oldCartesian M V good old square target

end
end SyntacticCwF.Hammock.AdjoinTerminal
