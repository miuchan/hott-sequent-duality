import CubicalSignatureNativeSignedSpanGluePartKan
import CubicalSignatureNativeFibrewiseSmallGlue

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanSmallGlue

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeSignedSpanGlueData
  (face sign endpoint endpoint_sign partProjection partLift ambient data faceTest sign_presented partProjection_exact)
open SignatureNativeSignedSpanGluePartKan (partKan)
open SignatureNativeFibrewiseSmallGlue (SmallFibres fibrantGlue smallIso)
open SignatureNativeRelativeKanSmallness (SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A) (span : EndpointSpan ends)
  (sections : ∀ side, Arrow (ends side) span.apex)

abbrev raw := data ends span sections

private def strip {C : Context.{u}} {F : Displayed.{u+1,u} C} {d : Nat} (point : F.total.At d)
    (parameter : C.At d) (same : point.1 = parameter) : F.fibre parameter :=
  cast (congrArg F.fibre same) point.2

private theorem strip_reads {C : Context.{u}} {F : Displayed.{u+1,u} C} {d : Nat} (point : F.total.At d)
    (parameter : C.At d) (same : point.1 = parameter) :
    (⟨parameter, strip point parameter same⟩ : F.total.At d) = point := by
  obtain ⟨base, value⟩ := point
  change base = parameter at same
  cases same
  rfl

private abbrev earlier {d e : Nat} (parameter : (Cylinder A).At d) (sub : CubeSub d e) :=
  ((Cylinder A).restrict parameter sub).1

section Pieces

variable {d : Nat} {parameter : (Cylinder A).At d} (value : (raw ends span sections).Value parameter)
  {e : Nat} (sub : CubeSub d e) (active : (face A).holds ((Cylinder A).restrict parameter sub))

private abbrev signed := (⟨(Cylinder A).restrict parameter sub, active⟩ : (face A).context.At e)
private abbrev side := sign A (signed sub active)

private theorem atSlot : (partProjection ends).apply (value.pieces sub active) =
    (endpoint A (side sub active)).apply (earlier parameter sub) :=
  (Subtype.ext (value.piece_at sub active)).trans (endpoint_sign A (signed sub active)).symm

private def pieceName : ((ends (side sub active)).family.total).At e :=
  (partLift ends (side sub active)).lift (earlier parameter sub) (value.pieces sub active)
    (atSlot ends span sections value sub active)

private theorem pieceName_base : (pieceName ends span sections value sub active).1 = earlier parameter sub :=
  (partLift ends (side sub active)).lift_parameter (earlier parameter sub) (value.pieces sub active)
    (atSlot ends span sections value sub active)

private theorem pieceName_reads :
    (SignatureNativeSignedSpanGlueData.partChart ends (side sub active)).value.apply (pieceName ends span sections value sub active) =
      value.pieces sub active :=
  (partLift ends (side sub active)).lift_value (earlier parameter sub) (value.pieces sub active)
    (atSlot ends span sections value sub active)

end Pieces

private abbrev Coordinates {d : Nat} (parameter : (Cylinder A).At d) : Type u :=
  (ambient ends span).family.fibre parameter ×
    (∀ {e : Nat} (sub : CubeSub d e) (active : (face A).holds ((Cylinder A).restrict parameter sub)),
      (ends (side sub active)).family.fibre (earlier parameter sub))

private def coordinates {d : Nat} {parameter : (Cylinder A).At d} (value : (raw ends span sections).Value parameter) :
    Coordinates ends span parameter :=
  (strip value.base parameter value.base_at,
    fun {_} sub active => strip (pieceName ends span sections value sub active) (earlier parameter sub)
      (pieceName_base ends span sections value sub active))

private theorem coord_injective {d : Nat} (parameter : (Cylinder A).At d) :
    Function.Injective (coordinates ends span sections (parameter := parameter)) := by
  intro first next same
  apply Data.Value.ext_components
  · exact (strip_reads first.base parameter first.base_at).symm.trans
      ((congrArg (fun code : Coordinates ends span parameter => (⟨parameter, code.1⟩ : (ambient ends span).family.total.At d)) same).trans
        (strip_reads next.base parameter next.base_at))
  · intro e sub active
    let chart := SignatureNativeSignedSpanGlueData.partChart ends (side sub active)
    let namedFirst := pieceName ends span sections first sub active
    let namedNext := pieceName ends span sections next sub active
    have named : namedFirst = namedNext :=
      (strip_reads namedFirst (earlier parameter sub) (pieceName_base ends span sections first sub active)).symm.trans
        ((congrArg (fun code : Coordinates ends span parameter => (⟨earlier parameter sub, code.2 sub active⟩ :
          (ends (side sub active)).family.total.At e)) same).trans
          (strip_reads namedNext (earlier parameter sub) (pieceName_base ends span sections next sub active)))
    exact (pieceName_reads ends span sections first sub active).symm.trans
      ((congrArg chart.value.apply named).trans (pieceName_reads ends span sections next sub active))

/-- Both a raw ambient value and all signed pieces are determined by
    small fibre coordinates, even over a large actual old arity. -/
theorem small : SmallFibres (raw ends span sections) := by
  intro d parameter
  let code := Coordinates ends span parameter
  have names : SmallAt.{u,u} code := ⟨⟨code, id, fun value => ⟨value, rfl⟩⟩⟩
  exact SmallAt.of_injective (coordinates ends span sections) (coord_injective ends span sections parameter) names

def rawPartKan : Kan Cofibrations.original (raw ends span sections).partFaceOver :=
  (partProjection_exact ends span sections).symm ▸ partKan ends

/-- The small displayed cylinder over the old arity is the resized
    original CCHM Glue, prior to signed Kan realignment. -/
def model (extension : Data.FibreExtension (data := raw ends span sections) (cof := Cofibrations.original)) :
    Fibrant.{u+1,u} (Cylinder A) :=
  fibrantGlue (raw ends span sections) (small ends span sections) (ambient ends span).kan (rawPartKan ends span sections)
    (faceTest A) (sign_presented A) extension

def chart := smallIso (raw ends span sections) (small ends span sections)

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanSmallGlue
