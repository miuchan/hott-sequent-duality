import CubicalSignatureSimplicialHornGridAttachment
import CubicalSignatureSimplicialCompletionInversion
import CubicalSignatureSimplicialMonoProduct

namespace NatCubical.Glue.Sections.SignatureSimplicialKanRealization

open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialKanHomotopyCategory (completion completion_homotopy)
open SignatureSimplicialCompletionCylinder (fromBasicProducts)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialHornProductReduction (KanTests ordinaryRules)
open SignatureSimplicialReedyComparison (Against)
open SignatureSimplicialFiltrationLifting (Lifts Square)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)

universe u

noncomputable abbrev evaluation := completion (fromBasicProducts basicProducts.{u})

/-- The remaining recognition condition for the actual Kan completion.
    It asserts the ordinary lifting property for an inverted mono. -/
abbrev MonoReflection :=
  ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
    (∀ n, Function.Injective (f.apply (n := n))) → Inverse (evaluation.map f) → Against KanTests f

/-- The usual other form of the recognition condition. An inverted
    Kan fibration has right lifts against the ordinary monomorphisms. -/
abbrev FibrationReflection :=
  ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
    SignatureSimplicialHorn.Kan f → Inverse (evaluation.map f) →
      ∀ {C D : Simplicial.{u}} (mono : Simplicial.Map C D),
        (∀ n, Function.Injective (mono.apply (n := n))) → Lifts mono f

/-- Reduces mono recognition to the Kan-fibration case by the actual
    horn completion of the arrow. The resulting section is used to
    restrict an actual lift for the left factor. -/
noncomputable def monoReflectionOfFibrations (reflects : FibrationReflection.{u}) : MonoReflection.{u} :=
  fun {_ B} f mono inverted {_ _} test testKan square => by
    let i := SignatureSimplicialHornCompletion.left f
    let p := SignatureSimplicialHornCompletion.right f
    let C := SignatureSimplicialKanHomotopyCategory.category
    let leftInverse := SignatureSimplicialCompletionInversion.inverseFromLifts i basicProducts
      (fun other witness => SignatureSimplicialHornCompletion.left_lifts f other (Classical.choice witness))
    let inversePrefix : Inverse leftInverse.inv := ⟨evaluation.map i, leftInverse.inv_forward, leftInverse.forward_inv⟩
    have factor := SignatureSimplicialHornCompletion.factorizes f
    have comparison : C.thenDo leftInverse.inv (evaluation.map f) = evaluation.map p :=
      (congrArg (C.thenDo leftInverse.inv) ((congrArg evaluation.map factor.symm).trans (evaluation.map_comp i p))).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun h => C.thenDo h (evaluation.map p)) leftInverse.inv_forward).trans (C.id_then _)))
    let split := reflects p (SignatureSimplicialHornCompletion.right_kan f)
      (comparison ▸ composeInverse inversePrefix inverted) f mono
      (⟨i, Simplicial.Map.identity B, factor⟩ : Square f p)
    let lifted := SignatureSimplicialHornCompletion.left_lifts f test (Classical.choice testKan)
      (⟨square.top, p.thenMap square.bottom,
        square.commutes.trans (congrArg (fun h => h.thenMap square.bottom) factor.symm)⟩ : Square i test)
    exact ⟨split.map.thenMap lifted.map,
      (congrArg (fun h => h.thenMap lifted.map) split.readsTop).trans lifted.readsTop,
      (congrArg split.map.thenMap lifted.readsBottom).trans
        (congrArg (fun h => h.thenMap square.bottom) split.readsBottom)⟩

/-- It suffices to check that inverted Kan fibrations fill the ordinary
    boundaries in every dimension. The native skeletal lifting theorem
    supplies their lifts against arbitrary monomorphisms. -/
abbrev BoundaryReflection :=
  ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
    SignatureSimplicialHorn.Kan f → Inverse (evaluation.map f) →
      ∀ n, Lifts (SignatureBisimplicialSkeletalAttachment.boundaryInclusion.{u} n) f

noncomputable def monoReflectionOfBoundaryTests (reflects : BoundaryReflection.{u}) : MonoReflection.{u} :=
  monoReflectionOfFibrations (fun {_ _} f kan inverted {_ _} mono injective =>
    SignatureSimplicialMonoProduct.monoLiftsFromBoundaries (reflects f kan inverted) mono injective)

/-- All other realization laws, including the mixed and relative cell
    comparisons derived from them, use the actual native horn fillings. -/
noncomputable def realization (reflects : MonoReflection.{u}) :
    Realization.{u,u+1,u} SignatureSimplicialKanHomotopyCategory.category :=
  SignatureSimplicialReedyComparison.realization
    (ordinaryRules evaluation (fun f => SignatureSimplicialCompletionInversion.inverseFromLifts f basicProducts)
      reflects basicProducts)
    (completion_homotopy (fromBasicProducts basicProducts))

end NatCubical.Glue.Sections.SignatureSimplicialKanRealization
