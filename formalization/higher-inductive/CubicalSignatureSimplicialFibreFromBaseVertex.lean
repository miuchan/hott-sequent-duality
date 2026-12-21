import CubicalSignatureSimplicialNamedHomotopyFibre
import CubicalSignatureSimplicialCompletedPullback

namespace NatCubical.Glue.Sections.SignatureSimplicialFibreFromBaseVertex

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialCompletionInversion (inverseFromLifts)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialDependentSections
  (pullback left right pullMap baseChangeKan pullbackLeftLifts hornUnitPullbackLifts)
open SignatureSimplicialSequentialFibrationExtension (extendToHornCompletion)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialHornCompletion (factorizes left_lifts right_kan)
open SignatureSimplicialNamedHomotopyFibre (pathFactor projection completed boundary fibre)

universe u
noncomputable section

abbrev Kan := @SignatureSimplicialHorn.Kan

abbrev Anodyne {A B : Simplicial.{u}} (map : Simplicial.Map A B) :=
  ∀ {U V : Simplicial.{u}} (test : Simplicial.Map U V), Kan test → Lifts map test

private def realizedAnodyne {A B : Simplicial.{u}} (map : Simplicial.Map A B) (lifts : Anodyne map) :
    Inverse (nativeRealization.functor.map map) :=
  inverseFromLifts map basicProducts (fun test witness => lifts test (Classical.choice witness))

variable {A B C E : Simplicial.{u}}

/-- Swap the two coordinates of the literal pointwise pullback. -/
def swap (q : Simplicial.Map E B) (g : Simplicial.Map A B) :
    Simplicial.Map (pullback q g) (pullback g q) where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

def swapInverse (q : Simplicial.Map E B) (g : Simplicial.Map A B) :
    Inverse (E := Simplicial.category) (swap q g) :=
  ⟨swap g q, rfl, rfl⟩

section Pullback

variable (q : Simplicial.Map E B) {g : Simplicial.Map A B} {h : Simplicial.Map C B}
  (i : Simplicial.Map A C) (fits : i.thenMap h = g)

private def bracket :
    Simplicial.Map (pullback q g) (pullback (right q h) i) where
  apply point := ⟨(⟨(point.val.1, i.apply point.val.2),
    point.property.trans (congrArg (fun map : Simplicial.Map A B => map.apply point.val.2) fits).symm⟩,
    point.val.2), rfl⟩
  natural shape point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (i.natural shape point.val.2))) rfl)

private def unbracket :
    Simplicial.Map (pullback (right q h) i) (pullback q g) where
  apply point := ⟨(point.val.1.val.1, point.val.2), point.val.1.property.trans
    ((congrArg h.apply point.property).trans (congrArg (fun map : Simplicial.Map A B => map.apply point.val.2) fits))⟩
  natural _ _ := rfl

private theorem bracket_unbracket :
    (bracket q i fits).thenMap (unbracket q i fits) = Simplicial.Map.identity (pullback q g) := rfl

private theorem unbracket_bracket :
    (unbracket q i fits).thenMap (bracket q i fits) = Simplicial.Map.identity (pullback (right q h) i) :=
  Simplicial.Map.ext (fun point => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl point.property.symm)) rfl))

/-- Change the other base of a Kan map along an actual anodyne
    inclusion. The original two-coordinate map is inverted, by the
    literal associativity isomorphism of its two pullbacks. -/
def realizedPullAnodyne (kan : Kan q) (anodyne : Anodyne i) :
    Inverse (nativeRealization.functor.map (pullMap q i fits)) := by
  let localProjection := right q h
  let middleMap := bracket q i fits
  let forgetBase := left localProjection i
  have first : Inverse (nativeRealization.functor.map middleMap) :=
    nativeRealization.strictInverse middleMap (unbracket q i fits)
      (bracket_unbracket q i fits) (unbracket_bracket q i fits)
  have second : Inverse (nativeRealization.functor.map forgetBase) :=
    realizedAnodyne forgetBase (fun test testKan =>
      pullbackLeftLifts localProjection i (baseChangeKan q h kan) anodyne test testKan)
  change Inverse (nativeRealization.functor.map (middleMap.thenMap forgetBase))
  exact nativeRealization.composed first second

end Pullback

section Vertex

variable {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) (point : Simplicial.Map Simplicial.Point Y)

/-- Complete the actual named vertex as a Kan map over the old
    base, by attaching its original horns. -/
abbrev enlargedVertex := SignatureSimplicialHornCompletion.replaced point
abbrev vertexUnit := SignatureSimplicialHornCompletion.left point
abbrev vertexProjection := SignatureSimplicialHornCompletion.right point

abbrev strictFibre := pullback f point
abbrev enlargedFibre := pullback f (vertexProjection point)

/-- Base change of the actual vertex completion along the original
    map. This is the sole extra inversion premise in the global
    comparison below. -/
def enlarge :
    Simplicial.Map (strictFibre f point) (enlargedFibre f point) :=
  pullMap f (vertexUnit point) (factorizes point)

private abbrev Ycompletion := (SignatureSimplicialKanHomotopyCategory.complete Y).val

abbrev extension := extendToHornCompletion (Simplicial.point Y) (vertexProjection point) (right_kan point)

abbrev extendedVertex := (extension point).total
abbrev extendedProjection := (extension point).projection

private def intoExtended : Simplicial.Map (enlargedVertex point) (extendedVertex point) :=
  (extension point).into.thenMap (right (unit Y) (extendedProjection point))

private theorem intoExtended_reads :
    (intoExtended point).thenMap (extendedProjection point) = (vertexProjection point).thenMap (unit Y) := by
  apply Simplicial.Map.ext
  intro rank x
  have equality := (congrArg (fun map : Simplicial.Map _ _ => map.apply x) (extension point).reads)
  exact ((extension point).into.apply x).property.symm.trans (congrArg (unit Y).apply equality)

private def intoExtendedAnodyne : Anodyne (intoExtended point) := by
  intro U V test testKan
  let old := extension point
  let fromBase :=
    Lifts.compose (Lifts.alongInverse (swap (unit Y) old.projection) (swap old.projection (unit Y)) rfl rfl)
      (hornUnitPullbackLifts (Simplicial.point Y) old.projection old.kan test testKan)
  exact Lifts.compose (Lifts.alongInverse old.into old.onto.inv old.onto.forward_inv old.onto.inv_forward) fromBase

private def extendedPoint : Simplicial.Map Simplicial.Point (extendedVertex point) :=
  (vertexUnit point).thenMap (intoExtended point)

private theorem extendedPoint_reads :
    (extendedPoint point).thenMap (extendedProjection point) = boundary point :=
  (congrArg (vertexUnit point).thenMap (intoExtended_reads point)).trans
    (congrArg (·.thenMap (unit Y)) (factorizes point))

private def extendedPointAnodyne : Anodyne (extendedPoint point) := fun test testKan =>
  Lifts.compose (left_lifts point test testKan) (intoExtendedAnodyne point test testKan)

private abbrev beforeFactor := pullback (extendedProjection point) (completed f)
private abbrev afterFactor := pullback (projection f) (extendedProjection point)

private def before : Simplicial.Map (enlargedFibre f point) (beforeFactor f point) where
  apply x :=
    ⟨((intoExtended point).apply x.val.2, x.val.1),
      (congrArg (fun map : Simplicial.Map _ _ => map.apply x.val.2) (intoExtended_reads point)).trans
        (congrArg (unit Y).apply x.property.symm)⟩
  natural shape x := Subtype.ext (Prod.ext ((intoExtended point).natural shape x.val.2) rfl)

private def oldCoordinates {rank : Nat} (x : (beforeFactor f point).grade rank) :
    (pullback (unit Y) (extendedProjection point)).grade rank :=
  ⟨(f.apply x.val.2, x.val.1), x.property.symm⟩

private theorem readExtended {rank : Nat} (x : (beforeFactor f point).grade rank) :
    (extension point).into.apply ((extension point).onto.inv.apply (oldCoordinates f point x)) =
      oldCoordinates f point x :=
  congrArg (fun map : Simplicial.Map _ _ => map.apply _) (extension point).onto.inv_forward

private def beforeBack : Simplicial.Map (beforeFactor f point) (enlargedFibre f point) where
  apply x := by
    let old := (extension point).onto.inv.apply (oldCoordinates f point x)
    have original : (vertexProjection point).apply old = f.apply x.val.2 :=
      (congrArg (fun map : Simplicial.Map _ _ => map.apply old) (extension point).reads).symm.trans
        (congrArg (fun coordinate => coordinate.val.1) (readExtended f point x))
    exact ⟨(x.val.2, old), original.symm⟩
  natural shape x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have reads : oldCoordinates f point ((beforeFactor f point).restrict shape x) =
          (pullback (unit Y) (extendedProjection point)).restrict shape (oldCoordinates f point x) :=
        Subtype.ext (Prod.ext (f.natural shape x.val.2) rfl)
      exact (congrArg (extension point).onto.inv.apply reads).trans
        ((extension point).onto.inv.natural shape (oldCoordinates f point x))

private theorem before_then_back :
    (before f point).thenMap (beforeBack f point) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n x
  have coordinates : oldCoordinates f point ((before f point).apply x) = (extension point).into.apply x.val.2 :=
    Subtype.ext (Prod.ext
      (x.property.trans (congrArg (fun map : Simplicial.Map _ _ => map.apply x.val.2) (extension point).reads).symm)
      rfl)
  exact Subtype.ext (Prod.ext rfl
    ((congrArg (extension point).onto.inv.apply coordinates).trans
      (congrArg (fun map : Simplicial.Map _ _ => map.apply x.val.2) (extension point).onto.forward_inv)))

private theorem back_then_before :
    (beforeBack f point).thenMap (before f point) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => Subtype.ext (Prod.ext (congrArg (fun y => y.val.2) (readExtended f point x)) rfl)

private def after : Simplicial.Map (beforeFactor f point) (afterFactor f point) :=
  (pullMap (extendedProjection point) (pathFactor f) (factorizes (completed f))).thenMap
    (swap (extendedProjection point) (projection f))

private def realizedToAfter : Inverse (nativeRealization.functor.map ((before f point).thenMap (after f point))) := by
  let q := extendedProjection point
  let p := projection f
  let ext := extension point
  let intro := pathFactor f
  let swapInv := swapInverse q p
  exact nativeRealization.composed
    (nativeRealization.strictInverse _ (beforeBack f point) (before_then_back f point) (back_then_before f point))
    (nativeRealization.composed
      (realizedPullAnodyne q intro (factorizes (completed f)) ext.kan (fun test kan => left_lifts (completed f) test kan))
      (nativeRealization.strictInverse _ swapInv.inv swapInv.forward_inv swapInv.inv_forward))

private def fibreIntoAfter : Simplicial.Map (fibre f point) (afterFactor f point) :=
  pullMap (projection f) (extendedPoint point) (extendedPoint_reads point)

private def realizedFibreIntoAfter : Inverse (nativeRealization.functor.map (fibreIntoAfter f point)) :=
  realizedPullAnodyne (projection f) (extendedPoint point) (extendedPoint_reads point) (right_kan (completed f))
    (extendedPointAnodyne point)

/-- The canonical strict-fibre map into the chosen Kan homotopy
    fibre, retaining the original factor image and named point. -/
def strictToHomotopy : Simplicial.Map (strictFibre f point) (fibre f point) :=
  ⟨fun x => ⟨((pathFactor f).apply x.val.1, x.val.2),
      (congrArg (fun map : Simplicial.Map _ _ => map.apply x.val.1) (factorizes (completed f))).trans
        (congrArg (unit Y).apply x.property)⟩,
    fun shape x => Subtype.ext (Prod.ext ((pathFactor f).natural shape x.val.1) rfl)⟩

/-- Both routes retain exactly the same original factor value and
    the same named point in the enlarged base. -/
theorem wholeComparison :
    (strictToHomotopy f point).thenMap (fibreIntoAfter f point) =
      (enlarge f point).thenMap ((before f point).thenMap (after f point)) := rfl

/-- Global reduction of the homotopy-fibre comparison to inversion
    of the pullback of the actual base vertex completion. All
    further Kan comparisons use the original selected factors. -/
def realizedStrictToHomotopy (vertexInverted : Inverse (nativeRealization.functor.map (enlarge f point))) :
    Inverse (nativeRealization.functor.map (strictToHomotopy f point)) := by
  let eval := nativeRealization.functor
  have square :=
    (eval.map_comp (strictToHomotopy f point) (fibreIntoAfter f point)).symm.trans
      ((congrArg eval.map (wholeComparison f point)).trans (eval.map_comp (enlarge f point) _))
  exact InvertibleSquare.top square vertexInverted (realizedFibreIntoAfter f point) (realizedToAfter f point)

end Vertex
end
end NatCubical.Glue.Sections.SignatureSimplicialFibreFromBaseVertex
