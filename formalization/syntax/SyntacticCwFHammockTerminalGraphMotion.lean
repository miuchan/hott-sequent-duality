import SyntacticCwFHammockRoofPostNaturality
import CubicalSignatureSimplicialNerveHomotopyWhiskering

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
  (postcomp)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open SignatureCocycleNerveInitiality (constant)
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialNerveHomotopyWhiskering (post_value congr_value)
open SignatureSimplicialRealization (Simplicial)

universe u v

variable {C : SortCategory.{u,u}} (M : Marking C)
  (W : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  {X Y Z : C.Obj} (f : C.Hom X Y) (covers : W f) (identity : W (C.id Y))
  (readMark : ∀ {A B : C.Obj} (arrow : C.Hom A B), W arrow → M.weak arrow)

/-- A roof with the original comparison in both horizontal legs. -/
def terminalReturnRoof : Cocycle (D := C) W Y Y := ⟨X, f, f, covers⟩

/-- The graph of the identity at the new terminal object. -/
def terminalGraphRoof (r : C.Hom Y Z) : Cocycle (D := C) W Y Z := ⟨Y, C.id Y, r, identity⟩

/-- The actual roof refinement into the graph of the specified forward leg. -/
def terminalGraphRefinement (r : C.Hom Y Z) :
    Cocycle.Refinement (D := C) W
      ⟨X, f, C.thenDo f r, covers⟩ (terminalGraphRoof W identity r) :=
  ⟨f, C.then_id f, rfl⟩

private def returnRefinement :
    Cocycle.Refinement (D := C) W (terminalReturnRoof W f covers) (terminalGraphRoof W identity (C.id Y)) :=
  ⟨f, C.then_id f, C.then_id f⟩

/-- Turn a single refinement into the corresponding constant
    natural transformation on any source category. -/
def constantRefinement {D : SortCategory.{v,v}} {P Q : Cocycle (D := C) W Y Z}
    (step : Cocycle.Refinement W P Q) :
    Transformation (constant D (Cocycle.category W Y Z) P) (constant D (Cocycle.category W Y Z) Q) where
  component _ := step
  natural _ := Cocycle.Refinement.ext W ((C.id_then _).trans (C.then_id _).symm)

private abbrev pointSimplex (D : SortCategory.{v,v}) (x : D.Obj) (n : Nat) :=
  (Simplicial.vertex (D := D) x).apply (n := n) PUnit.unit

variable (refinementMarked : ∀ {P Q : Cocycle (D := C) W Y Y}, (step : Cocycle.Refinement W P Q) → M.weak step.value)
  {D : SortCategory.{u,u}} (d : D.Obj)

private abbrev returnMotion (D : SortCategory.{u,u}) :=
  constantRefinement W (D := D) (returnRefinement W f covers identity)

private def returnEdge : Nerve.Simplex (Cocycle.category (D := C) W Y Y) 1 :=
  (Nerve.transformationHomotopy (returnMotion W f covers identity D)).value
    (pointSimplex D d 1) (Nerve.OrdinalMap.identity 1)

private theorem terminalRows (i : Fin 2) : i = 0 ∨ i = 1 := by
  have small := i.isLt
  have value : i.val = 0 ∨ i.val = 1 := by omega
  exact value.imp Fin.ext Fin.ext

private theorem returnColumn :
    apexColumn M W refinementMarked (returnEdge W f covers identity d) = markedArrowColumn M f (readMark f covers) := by
  apply Column.ext
  apply Functor.ext_pointwise
  · intro i
    rcases terminalRows i with rfl | rfl <;> rfl
  · intro i j step
    rcases terminalRows i with rfl | rfl <;> rcases terminalRows j with rfl | rfl
    · rfl
    · exact heq_of_eq (C.id_then f)
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · rfl

private def returnLeg :
    Column.Hom (markedArrowColumn M f (readMark f covers)) (Column.constant M 1 Y) where
  component := Fin.cases f (fun _ => C.id Y)
  natural {i j} step := by
    rcases terminalRows i with rfl | rfl <;> rcases terminalRows j with rfl | rfl
    · exact (C.id_then f).trans (C.then_id f).symm
    · rfl
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · rfl

private theorem returnLeg_marked :
    (Column.marking M 1).weak (returnLeg M W f covers readMark) := fun i =>
  Fin.cases (motive := fun i => M.weak ((returnLeg M W f covers readMark).component i))
    (readMark f covers) (fun _ => M.identity Y) i

private theorem twoLegs_eq {n : Nat} {P Q : Column M n} (same : P = Q)
    {back : Column.Hom P (Column.constant M n Y)} {front : Column.Hom P (Column.constant M n Z)}
    {back' : Column.Hom Q (Column.constant M n Y)} {front' : Column.Hom Q (Column.constant M n Z)}
    (marked : (Column.marking M n).weak back) (marked' : (Column.marking M n).weak back')
    (left : HEq back back') (right : HEq front front') :
    (Word.cons (M := Column.marking M n) .backward ⟨back, marked⟩ (.cons .forward front (.nil _))) =
      .cons .backward ⟨back', marked'⟩ (.cons .forward front' (.nil _)) := by
  cases same
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

private theorem returnWord :
    word M W refinementMarked readMark (returnEdge W f covers identity d) =
      .cons .backward ⟨returnLeg M W f covers readMark, returnLeg_marked M W f covers readMark⟩
        (.cons .forward (returnLeg M W f covers readMark) (.nil _)) := by
  have middle := returnColumn M W f covers identity readMark refinementMarked d
  have left := Column.hom_heq (left := leftLeg M W refinementMarked (returnEdge W f covers identity d))
    (right := returnLeg M W f covers readMark) middle rfl (fun i => by rcases terminalRows i with rfl | rfl <;> rfl)
  have right := Column.hom_heq (left := rightLeg M W refinementMarked (returnEdge W f covers identity d))
    (right := returnLeg M W f covers readMark) middle rfl (fun i => by rcases terminalRows i with rfl | rfl <;> rfl)
  exact twoLegs_eq M middle _ _ left right

/-- Refining the two occurrences of a marked map to an identity
    reads the actual backward-forward hammock contraction. -/
private theorem terminalReturnMotion_value {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (toHammock M W refinementMarked readMark).apply
      ((Nerve.transformationHomotopy (returnMotion W f covers identity D)).value
        (pointSimplex D d n) time) =
      (backwardForward M f (readMark f covers)).value PUnit.unit time := by
  have read : (Nerve.transformationHomotopy (returnMotion W f covers identity D)).value
      (pointSimplex D d n) time = Nerve.restrict (returnEdge W f covers identity d) time :=
    (Nerve.transformationHomotopy (returnMotion W f covers identity D)).natural
      (pointSimplex D d 1) (Nerve.OrdinalMap.identity 1) time
  refine (congrArg (toHammock M W refinementMarked readMark).apply read).trans ?_
  refine ((toHammock M W refinementMarked readMark).natural time (returnEdge W f covers identity d)).trans ?_
  change (restriction M time).map (Word.reduce (word M W refinementMarked readMark (returnEdge W f covers identity d))) = _
  exact congrArg (fun raw => (restriction M time).map (Word.reduce raw))
    (returnWord M W f covers identity readMark refinementMarked d)

private theorem refinement_heq {a b a' b' : Cocycle (D := C) W Y Z}
    {left : Cocycle.Refinement W a b} {right : Cocycle.Refinement W a' b'}
    (source : a = a') (target : b = b') (value : HEq left.value right.value) : HEq left right := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext W (eq_of_heq value))

private theorem post_constant (r : C.Hom Y Z) {old : Cocycle (D := C) W Y Y} {new : Cocycle (D := C) W Y Z}
    (same : (post W Y r).obj old = new) :
    (constant D (Cocycle.category W Y Y) old).comp (post W Y r) = constant D (Cocycle.category W Y Z) new := by
  cases same
  apply Functor.ext_pointwise (fun _ => rfl)
  intro a b _
  exact heq_of_eq ((post W Y r).map_id old)

include refinementMarked in
/-- Refining the moved graph into the literal graph is exactly the
    backward-forward hammock contraction postcomposed by the same
    original forward leg, in every simplicial degree. -/
theorem terminalGraphMotion_value (r : C.Hom Y Z)
    (markedAfter : ∀ {P Q : Cocycle (D := C) W Y Z}, (step : Cocycle.Refinement W P Q) → M.weak step.value)
    {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (toHammock M W markedAfter readMark).apply
      ((Nerve.transformationHomotopy (constantRefinement (D := D) W (terminalGraphRefinement W f covers identity r))).value
        (pointSimplex D d n) time) =
      (postPoint M Y (forward M r)).apply ((backwardForward M f (readMark f covers)).value PUnit.unit time) := by
  let view := post W Y r
  let before := returnMotion W f covers identity D
  let after := constantRefinement (D := D) W (terminalGraphRefinement W f covers identity r)
  let x := pointSimplex D d n
  have start : view.obj (terminalReturnRoof W f covers) = (Cocycle.mk X f (C.thenDo f r) covers) := rfl
  have finish : view.obj (terminalGraphRoof W identity (C.id Y)) = terminalGraphRoof W identity r := by
    change (Cocycle.mk Y (C.id Y) (C.thenDo (C.id Y) r) identity) = Cocycle.mk Y (C.id Y) r identity
    exact congrArg (fun leg => Cocycle.mk Y (C.id Y) leg identity) (C.id_then r)
  have component (z : D.Obj) : HEq ((postcomp before view).component z) (after.component z) :=
    refinement_heq W start finish HEq.rfl
  have rows := (congr_value (postcomp before view) after (post_constant W (D := D) r start)
    (post_constant W (D := D) r finish) component x time).symm.trans (post_value before view x time)
  have postReads := toHammock_post M W refinementMarked markedAfter readMark r
  have entrance := congrArg (fun m => m.apply ((Nerve.transformationHomotopy before).value x time)) postReads
  exact (congrArg (toHammock M W markedAfter readMark).apply rows).trans
    (entrance.trans (congrArg (postPoint M Y (forward M r)).apply
      (terminalReturnMotion_value M W f covers identity readMark refinementMarked d time)))

end SyntacticCwF.Hammock.RoofWords
