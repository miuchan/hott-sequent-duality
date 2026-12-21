import CubicalSignatureSimplicialWeightRelativeStages
import CubicalSignatureSimplicialDiagramExponent
import CubicalSignatureSimplicialFibrationRecognition

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightRestriction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping
  (Diagram evaluate evaluate_preparametrize parametrize_evaluate evaluate_parametrize parametrize reparametrize pre)
open SignatureSimplicialDiagramExponent
  (evaluate_pre transpose untranspose untranspose_transpose transpose_untranspose untranspose_pre untranspose_restrict)
open SignatureSimplicialRepresentableWeight (Weight diagram)
open SignatureSimplicialWeightSkeleta (intoSubobject)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) (chart : Subobject W.shapes) (H : Diagram.{u,u} C)

/-- A shape subobject of a represented weight gives a genuine Kan
    restriction on strict natural mapping spaces. The proof retains the
    whole map on the given chart, not just its degree-zero data. -/
def preKan (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (pre (G := H) (intoSubobject W chart)) := fun horn request => by
  let i := SignatureSimplicialHorn.inclusion.{u} horn
  let f := intoSubobject W chart
  let p := SignatureSimplicialDiagramExponent.restrictPower i H
  let upper := transpose (evaluate request.top)
  let named := transpose (evaluate request.bottom)
  have agrees : compose (SignatureSimplicialDiagramExponent.tensorMap f _) (evaluate request.top) =
      compose (reparametrize _ i) (evaluate request.bottom) :=
    (evaluate_pre f request.top).symm.trans
      ((congrArg evaluate request.commutes).trans (evaluate_preparametrize i request.bottom))
  have folded : untranspose (compose named p) = untranspose (compose f upper) :=
    (untranspose_restrict i named).trans
      ((congrArg (compose (reparametrize _ i)) (untranspose_transpose _)).trans
        (agrees.symm.trans ((congrArg (compose (SignatureSimplicialDiagramExponent.tensorMap f _))
          (untranspose_transpose _).symm).trans (untranspose_pre f upper).symm)))
  have over : compose named p = compose f upper :=
    (transpose_untranspose _).symm.trans ((congrArg transpose folded).trans (transpose_untranspose _))
  let chosen := SignatureSimplicialWeightRelativeStages.extendTrivial W chart p upper
    (fun Y => SignatureSimplicialHornExponent.restrictionTrivial (H.obj Y) (kan Y) horn) named over
  let full := untranspose chosen.val
  let result := parametrize full
  have extendHorn : compose (reparametrize (diagram W) i) full = evaluate request.top :=
    (untranspose_restrict i chosen.val).symm.trans
      ((congrArg untranspose chosen.property.2).trans (untranspose_transpose _))
  have extendChart : compose (SignatureSimplicialDiagramExponent.tensorMap f _) full = evaluate request.bottom :=
    (untranspose_pre f chosen.val).symm.trans
      ((congrArg untranspose chosen.property.1).trans (untranspose_transpose _))
  have pointName := evaluate_parametrize full
  have top : evaluate (i.thenMap result) = evaluate request.top :=
    (evaluate_preparametrize i result).trans ((congrArg (compose (reparametrize _ i)) pointName).trans extendHorn)
  have bottom : evaluate (result.thenMap (pre f)) = evaluate request.bottom :=
    (evaluate_pre f result).trans ((congrArg (compose (SignatureSimplicialDiagramExponent.tensorMap f _)) pointName).trans extendChart)
  exact ⟨result,
    (parametrize_evaluate _).symm.trans ((congrArg parametrize top).trans (parametrize_evaluate _)),
    (parametrize_evaluate _).symm.trans ((congrArg parametrize bottom).trans (parametrize_evaluate _))⟩

def preTrivial (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (known : Inverse (nativeRealization.functor.map (pre (G := H) (intoSubobject W chart)))) :
    SignatureSimplicialTrivialExtension.Trivial (pre (G := H) (intoSubobject W chart)) :=
  fun {_ _} i mono => SignatureSimplicialFibrationRecognition.trivialOfInverted _ (preKan W chart H kan) known i mono

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightRestriction
