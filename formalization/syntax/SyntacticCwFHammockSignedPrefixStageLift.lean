import SyntacticCwFHammockAlternatingBackwardBoundary
import SyntacticCwFHammockAlternatingRawNames
import SyntacticCwFHammockMarkedTailRelativeFactorLift
import SyntacticCwFHammockPrefixFiltration
import SyntacticCwFHammockCoherentCells

namespace SyntacticCwF.Hammock.SignedPrefixStageLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject)
open SignatureSimplicialDiagramCompletion (completed kan completeInverse)
open SignatureSimplicialDiagramCompletion renaming map → completeMap
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open Word.FinalForward (before decompose)
open AlternatingColumnIndices (signedIndex signedDrawing extend column render)
open AlternatingBackwardBoundary
  (SignsAlternate backwards signedBoundary boundaryRestrictionTrivial signedBoundary_iff_length backward_length)
open CoherentSection (testDiagram testProjection testTarget)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

set_option maxHeartbeats 2000000

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev weight := RepresentableWeight.weight M X
abbrev stage (width : Nat) := restrictTo (weight M X) (PrefixFiltration.shapes M X width)
abbrev intoWeight (width : Nat) := intoSubobject (weight M X) (PrefixFiltration.shapes M X width)

variable (signs : List Direction)

abbrev prior := signedIndex M X signs
abbrev index := extend M (prior M X signs) .backward
abbrev draw := backwards M (signedDrawing M X signs)
abbrev raw := MarkedTail.tailBar M (prior M X signs).domains
abbrev rawBoundary := MarkedTailRelative.tailOn M (prior M X signs).domains (signedBoundary M X signs)
abbrev boundaryInclusion := MarkedTailRelative.inclusion M (prior M X signs).domains (signedBoundary M X signs)
abbrev write := render M (index M X signs) X (draw M X signs)
abbrev renderWeight := compose (write M X signs) (RepresentableWeight.comparison M X)

private abbrev rawWord {Y : C.Obj} {n : Nat} (s : Simplex (index M X signs).domains Y n) :=
  (draw M X signs).word s.1

private theorem prefix_read {Y : C.Obj} {n : Nat} (s : Simplex (index M X signs).domains Y n) :
    (((renderWeight M X signs).component Y).apply s).1 =
      (decompose (Word.reduce (rawWord M X signs s))).1 :=
  PrefixFiltration.appendForward (rawWord M X signs s) (RepresentableDegrees.nameLast M s.2)

private theorem widthBound {Y : C.Obj} {n : Nat} (s : Simplex (index M X signs).domains Y n) :
    (before (((renderWeight M X signs).component Y).apply s).1).length ≤ signs.length + 1 := by
  rw [prefix_read]
  exact Nat.le_trans (PrefixFiltration.beforeLength (Word.reduce (rawWord M X signs s)).val)
    (Nat.le_trans (Word.length_reduce_le _) (Nat.le_of_eq (backward_length M X signs s.1)))

private theorem backwardLast {D : SortCategory.{u,u}} {K : Marking D} {a b c : D.Obj}
    (w : Word K a b) (f : Edge K .backward b c) :
    Word.FinalForward.lastSign (w.append (.cons .backward f (Word.nil (M := K) c))) = some .backward := by
  induction w with
  | nil => rfl
  | cons d g tail ih =>
    change (Word.FinalForward.lastSign (tail.append (.cons .backward f (Word.nil (M := K) c)))).orElse
      (fun _ => some d) = some .backward
    rw [ih]
    rfl

theorem width_of_reduced {Y : C.Obj} {n : Nat} (s : Simplex (index M X signs).domains Y n)
    (reduced : (rawWord M X signs s).IsReduced) :
    (before (((renderWeight M X signs).component Y).apply s).1).length = signs.length + 1 := by
  let q : RepresentableDegrees.Generator M X n :=
    ⟨column M (index M X signs) s.1, ⟨⟨rawWord M X signs s, reduced⟩,
      fun fails => Direction.noConfusion (Option.some.inj ((backwardLast _ _).symm.trans fails))⟩⟩
  have rendered : ((write M X signs).component Y).apply s = RepresentableDegrees.write M X ⟨q, s.2⟩ := rfl
  have reads := (congrArg (RepresentableDegrees.read M X) rendered).trans (RepresentableDegrees.read_write M X ⟨q, s.2⟩)
  exact (congrArg (fun pt => (before pt.1).length) reads).trans (backward_length M X signs s.1)

/-- The width-decreasing boundary is the preimage of the original
    previous subweight under the actual normalized renderer. -/
theorem inBoundary_iff {Y : C.Obj} {n : Nat} (s : Simplex (index M X signs).domains Y n)
    (alternates : SignsAlternate (signs ++ [.backward])) :
    (signedBoundary M X signs).holds s.1 ↔
      (before (((renderWeight M X signs).component Y).apply s).1).length ≤ signs.length := by
  constructor
  · intro inside
    rw [prefix_read]
    exact Nat.le_trans (PrefixFiltration.beforeLength (Word.reduce (rawWord M X signs s)).val)
      ((signedBoundary_iff_length M X signs s.1 alternates).mp inside)
  · intro short
    classical
    by_cases inside : (signedBoundary M X signs).holds s.1
    · exact inside
    · have alternating : (rawWord M X signs s).Alternating :=
        (AlternatingBackwardBoundary.alternating_iff_signs _).mpr
          ((AlternatingBackwardBoundary.backward_signs M X signs s.1).symm ▸ alternates)
      have reduced := (Word.isReduced_iff _).mpr ⟨alternating, inside⟩
      rw [width_of_reduced M X signs s reduced] at short
      omega

/-- Render the new last-backward chart into the next original width. -/
def newChart : Transformation (raw M X signs) (stage M X (signs.length + 1)) where
  component Y := ⟨fun s => ⟨((renderWeight M X signs).component Y).apply s, widthBound M X signs s⟩,
    fun a s => Subtype.ext (((renderWeight M X signs).component Y).natural a s)⟩
  natural f := Simplicial.Map.ext fun s => Subtype.ext (congrArg (fun k => k.apply s) ((renderWeight M X signs).natural f))

theorem newChart_reads :
    compose (newChart M X signs) (intoWeight M X (signs.length + 1)) = renderWeight M X signs := rfl

/-- Exact rendering of the attaching boundary into the previous width. -/
def boundaryToPrior (alternates : SignsAlternate (signs ++ [.backward])) :
    Transformation (rawBoundary M X signs) (stage M X signs.length) where
  component Y := ⟨fun s => ⟨((renderWeight M X signs).component Y).apply s.val,
    (inBoundary_iff M X signs s.val alternates).mp s.property⟩,
    fun a s => Subtype.ext (((renderWeight M X signs).component Y).natural a s.val)⟩
  natural f := Simplicial.Map.ext fun s => Subtype.ext (congrArg (fun k => k.apply s.val) ((renderWeight M X signs).natural f))

theorem boundary_reads (alternates : SignsAlternate (signs ++ [.backward])) :
    compose (boundaryToPrior M X signs alternates) (intoWeight M X signs.length) =
      compose (boundaryInclusion M X signs) (renderWeight M X signs) := rfl

variable (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev change := completeMap (d.maps M X)
private abbrev receiving := compose (write M X signs) (testTarget M X)

/-- Reading through the original weight comparison recovers the
    complete target of the rendered new chart. -/
theorem receiving_reads :
    compose (renderWeight M X signs) (CoherentCells.weightTarget M X) = receiving M X signs := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n s
  exact congrArg ((testTarget M X).component Y).apply
    (RepresentableDegrees.write_read M X (((write M X signs).component Y).apply s))

/-- Extend an exact lift on the previous width across this whole signed
    chart, holding the prescribed boundary simplex at every degree. -/
def extendChart (alternates : SignsAlternate (signs ++ [.backward]))
    (lower : Transformation (stage M X signs.length) (testDiagram M X d))
    (reads : compose lower (testProjection M X d) = compose (intoWeight M X signs.length) (CoherentCells.weightTarget M X)) :
    MarkedTailRelativeFactorLift.Extension (boundaryInclusion M X signs) (change M X d)
      (receiving M X signs) (compose (boundaryToPrior M X signs alternates) lower) :=
  MarkedTailRelativeFactorLift.extend (boundaryInclusion M X signs) (change M X d) (receiving M X signs)
    (compose (boundaryToPrior M X signs alternates) lower)
    ((congrArg (compose (boundaryToPrior M X signs alternates)) reads).trans
      ((congrArg (fun t => compose t (CoherentCells.weightTarget M X)) (boundary_reads M X signs alternates)).trans
        (congrArg (compose (boundaryInclusion M X signs)) (receiving_reads M X signs))))
    (boundaryRestrictionTrivial M (signedDrawing M X signs) (completed (roofs M X))
      (kan (roofs M X)) (fun f marked => completeInverse _ (locality f marked)))
    (boundaryRestrictionTrivial M (signedDrawing M X signs) (completed (DerivedRoofEntrance.completed M X))
      (kan (DerivedRoofEntrance.completed M X)) (fun f marked => completeInverse _ (DerivedRoofEntrance.markedTarget M X f marked)))

end
end SyntacticCwF.Hammock.SignedPrefixStageLift
