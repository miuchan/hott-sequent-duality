import CubicalSignatureSimplicialKanRealization
import CubicalSignatureLocalizationTransformations
import CubicalSignatureSimplicialFibrantTests
import CubicalSignatureSimplicialKanFibrationInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialHorn (inclusion)
open SignatureSimplicialKanHomotopyCategory (KanComplex complete unit completeMap_reads completeKanInverse quotient category
  completion_homotopy extension_unique)
open SignatureSimplicialCompletionCylinder (fromBasicProducts)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialHomotopyCategory (homClass homClass_eq_iff)

universe u v w

noncomputable section

private abbrev KanMap {A B : Simplicial.{u}} := @SignatureSimplicialHorn.Kan A B

private abbrev Monic {A B : Simplicial.{u}} (f : Simplicial.Map A B) :=
  ∀ d, Function.Injective (f.apply (n := d))

private abbrev Anodyne {A B : Simplicial.{u}} (f : Simplicial.Map A B) :=
  ∀ {E T : Simplicial.{u}} (p : Simplicial.Map E T), KanMap p → Lifts f p

/-- This test only concerns Kan fibrations between Kan complexes, and
    considers their actual arrows in the Kan homotopy quotient. -/
abbrev FibrationInversionOnKan :=
  ∀ {E T : KanComplex.{u}} (p : Simplicial.Map E.val T.val), KanMap p →
    Inverse (E := category) (quotient.map p) →
      ∀ {A B : Simplicial.{u}} (i : Simplicial.Map A B), Monic i → Lifts i p

private def kanSource {A B : Simplicial.{u}} (p : Simplicial.Map A B) (kan : KanMap p)
    (target : KanMap (Simplicial.point B)) : KanMap (Simplicial.point A) :=
  SignatureSimplicialFibrantTests.composeKan p (Simplicial.point B) kan target

private def invertedOfAnodyne {A B : Simplicial.{u}} (f : Simplicial.Map A B) (anodyne : Anodyne f) :
    Inverse (E := category) (evaluation.map f) :=
  SignatureSimplicialCompletionInversion.inverseFromLifts f basicProducts
    (fun test witness => anodyne test (Classical.choice witness))

private def removeFirst {D : SortCategory.{v,w}} {a b c : D.Obj} {i : D.Hom a b} {p : D.Hom b c}
    (initial : Inverse i) (composite : Inverse (D.thenDo i p)) : Inverse p := by
  let backwards : Inverse initial.inv := ⟨i, initial.inv_forward, initial.forward_inv⟩
  have reads : D.thenDo initial.inv (D.thenDo i p) = p :=
    (D.assoc _ _ _).symm.trans ((congrArg (fun f => D.thenDo f p) initial.inv_forward).trans (D.id_then p))
  exact reads ▸ composeInverse backwards composite

/-- On Kan complexes, the natural comparison with their actual
    completions identifies the homotopy quotient's invertible maps. -/
def quotientInverse {A B : KanComplex.{u}} (f : Simplicial.Map A.val B.val)
    (inverted : Inverse (E := category) (evaluation.map f)) : Inverse (E := category) (quotient.map f) := by
  let oldUnit : category.Hom A (complete A.val) := homClass (unit A.val)
  let newUnit : category.Hom B (complete B.val) := homClass (unit B.val)
  have square : category.thenDo (quotient.map f) newUnit = category.thenDo oldUnit (evaluation.map f) :=
    congrArg homClass (completeMap_reads f).symm
  exact GuardedCarrierReflection.InvertibleSquare.top square
    (completeKanInverse (fromBasicProducts basicProducts) A)
    (completeKanInverse (fromBasicProducts basicProducts) B) inverted

open SignatureSimplicialHornCompletion (left right replaced right_kan left_injective left_lifts factorizes)

/-- The anodyne completion of the target makes the right factor Kan
    on both sides. Reflect inversion there, split that factor, and
    restrict the lifts to the original target. -/
private def liftsThroughKanTarget (reflects : FibrationInversionOnKan.{u}) {A B E T : Simplicial.{u}}
    (f : Simplicial.Map A B) (mono : Monic f) (inverted : Inverse (E := category) (evaluation.map f))
    (K : KanComplex.{u}) (toKan : Simplicial.Map B K.val) (monoToKan : Monic toKan) (liftsToKan : Anodyne toKan)
    (test : Simplicial.Map E T) (kan : KanMap test) (fibrant : KanMap (Simplicial.point T)) : Lifts f test := fun square => by
  let lifted := f.thenMap toKan
  let i := left lifted
  let p := right lifted
  let middle : KanComplex := ⟨replaced lifted, ⟨kanSource p (right_kan lifted) (Classical.choice K.property)⟩⟩
  have toKanInv := invertedOfAnodyne toKan liftsToKan
  have liftedInv : Inverse (E := category) (evaluation.map lifted) :=
    (evaluation.map_comp f toKan).symm ▸ composeInverse inverted toKanInv
  let iInv := invertedOfAnodyne i (fun q property => left_lifts lifted q property)
  have whole : Inverse (E := category) (category.thenDo (evaluation.map i) (evaluation.map p)) :=
    ((congrArg evaluation.map (factorizes lifted).symm).trans (evaluation.map_comp i p)) ▸ liftedInv
  let split := reflects (E := middle) (T := K) p (right_kan lifted)
    (quotientInverse (A := middle) (B := K) p (removeFirst iInv whole)) lifted
    (fun n => (monoToKan n).comp (mono n))
    (⟨i, Simplicial.Map.identity K.val, factorizes lifted⟩ : Square lifted p)
  let bottom := liftsToKan (Simplicial.point T) fibrant
    (⟨square.bottom, Simplicial.point K.val, rfl⟩ : Square toKan (Simplicial.point T))
  have commutes : square.top.thenMap test = i.thenMap (p.thenMap bottom.map) :=
    square.commutes.trans ((congrArg f.thenMap bottom.readsTop).symm.trans
      (congrArg (fun map => map.thenMap bottom.map) (factorizes lifted).symm))
  let liftedTop := left_lifts lifted test kan
    (⟨square.top, p.thenMap bottom.map, commutes⟩ : Square i test)
  exact ⟨toKan.thenMap (split.map.thenMap liftedTop.map),
    (congrArg (fun map => map.thenMap liftedTop.map) split.readsTop).trans liftedTop.readsTop,
    (congrArg (fun map => toKan.thenMap (split.map.thenMap map)) liftedTop.readsBottom).trans
      ((congrArg (fun map => toKan.thenMap (map.thenMap bottom.map)) split.readsBottom).trans bottom.readsTop)⟩

/-- The bottom map into a Kan target extends across the actual horn
    completion of the original target. -/
def liftsWithKanTarget (reflects : FibrationInversionOnKan.{u}) {A B : Simplicial.{u}}
    (f : Simplicial.Map A B) (mono : Monic f) (inverted : Inverse (E := category) (evaluation.map f))
    {E T : Simplicial.{u}} (test : Simplicial.Map E T) (kan : KanMap test) (fibrant : KanMap (Simplicial.point T)) :
    Lifts f test :=
  liftsThroughKanTarget reflects f mono inverted (complete B) (unit B)
    (left_injective (Simplicial.point B)) (fun p property => left_lifts (Simplicial.point B) p property)
    test kan fibrant

/-- The ordinary model laws needed for the realization all use
    fibrations with Kan codomain. The pushout-product test stays within
    this class under the actual relative internal hom. -/
def rules (reflects : FibrationInversionOnKan.{u}) : SignatureSimplicialReedyComparison.OrdinaryRules evaluation where
  tests := SignatureSimplicialFibrantTests.FibrantTests
  inverseFromLifts f lifts := SignatureSimplicialFibrantTests.inverseFromLifts basicProducts f lifts
  liftsFromInverseMono {_ _} f mono inverted {_ _} test marked :=
    liftsWithKanTarget reflects f mono inverted test (Classical.choice marked.1) (Classical.choice marked.2)
  boundaryProduct n C lifts := SignatureSimplicialFibrantTests.boundaryProduct basicProducts n C lifts

def realization (reflects : FibrationInversionOnKan.{u}) : Realization.{u,u+1,u} category :=
  SignatureSimplicialReedyComparison.realization (rules reflects)
    (completion_homotopy (fromBasicProducts basicProducts))

/-- The actual Kan-completion realization needs no supplied recognition
    theorem. The vertical contraction for inverted Kan fibrations is
    constructed by the two ordinary triangle fillers. -/
def nativeRealization : Realization.{u,u+1,u} category :=
  realization (fun {_ _} p kan inverse {_ _} i mono =>
    SignatureSimplicialKanFibrationInversion.liftsOfInverse p kan inverse i mono)

private def kanPoint : KanComplex.{u} := ⟨Simplicial.Point,
  ⟨fun _ _ => ⟨Simplicial.point _, Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _),
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩⟩⟩

/-- An invertible realized map to the point gives an actual contraction
    of the entire Kan completion in every simplicial degree. -/
theorem completedContraction (X : Simplicial.{u})
    (inverted : Inverse (E := category) (evaluation.map (Simplicial.point X))) :
    ∃ centre : Simplicial.Map Simplicial.Point (complete X).val,
      Nonempty (Simplicial.Homotopy ((Simplicial.point (complete X).val).thenMap centre)
        (Simplicial.Map.identity (complete X).val)) := by
  let intoPoint : category.Hom (complete X) kanPoint := homClass (Simplicial.point (complete X).val)
  let unitPoint : category.Hom kanPoint (complete Simplicial.Point) := homClass (unit Simplicial.Point)
  let candidate : category.Hom kanPoint (complete X) := category.thenDo unitPoint inverted.inv
  have reads : category.thenDo intoPoint unitPoint = evaluation.map (Simplicial.point X) :=
    extension_unique (fromBasicProducts basicProducts) (K := complete Simplicial.Point)
      ((Simplicial.point (complete X).val).thenMap (unit Simplicial.Point)) _ (completeMap_reads (Simplicial.point X)).symm
  have cancels : category.thenDo intoPoint candidate = category.id (complete X) :=
    (category.assoc intoPoint unitPoint inverted.inv).symm.trans
      ((congrArg (fun map => category.thenDo map inverted.inv) reads).trans inverted.forward_inv)
  obtain ⟨centre, names⟩ := Quotient.exists_rep candidate
  have contracted : homClass ((Simplicial.point (complete X).val).thenMap centre) =
      homClass (Simplicial.Map.identity (complete X).val) :=
    (congrArg (category.thenDo intoPoint) names).trans cancels
  exact ⟨centre, SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := complete X)
    (homClass_eq_iff.mp contracted)⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction
