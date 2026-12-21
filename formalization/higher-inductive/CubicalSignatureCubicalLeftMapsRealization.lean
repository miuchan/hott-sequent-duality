import CubicalSignatureCubicalElementsAdjunction
import CubicalSignatureCubicalCylinderRealization
import CubicalSignatureNativeRelativeKanBoxWeak
import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureSimplicialFibrationRecognition

namespace NatCubical.Glue.Sections.SignatureCubicalLeftMapsRealization

open SignatureIdentityCompiler (Context)
open SignatureCubicalElementsAdjunction
  (elementMap singular singularMap transpose untranspose transpose_source transpose_target
    transpose_untranspose untranspose_transpose untranspose_source untranspose_target)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Stage)
open SignatureNativeRelativeKanBoxSignature (BoxCylinder Boundary signature base boundaryMap boundary_over)
open SignatureNativeRelativeKanBoxAlgebras (readChoices kan)
open SignatureNativeRelativeKanBoxWeak (guardInverse attaching attachingInverse attaching_mono)
open SignatureNativeKanLeftLifting
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialHornProductReduction (KanTests)
open SignatureSimplicialReedyComparison (Against)
open SignatureSimplicialHornGridAttachment (basicProducts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)

universe u
noncomputable section

variable {E B : Simplicial.{u+1}} (p : Simplicial.Map E B) (fibrant : SignatureSimplicialHorn.Kan p)

private abbrev display : Object (singular B) := ⟨singular E, singularMap p⟩
private abbrev capWall := ((signature (singular B)).includeGuard (display p)).val

private def request : Square (elementMap (capWall p)) p where
  top := untranspose (boundaryMap (display p))
  bottom := untranspose (base (display p))
  commutes := (untranspose_target (boundaryMap (display p)) p).symm.trans
    ((congrArg untranspose (boundary_over (display p))).trans
      (untranspose_source (capWall p) (base (display p))))

private def filled : SignatureSimplicialFiltrationLifting.Filler (request p) :=
  let boundary := capWall p
  let weak := SignatureCubicalCylinderRealization.realizedInverse (guardInverse (display p))
  let mono := SignatureCubicalSimplexCoordinates.nerveMap_injective
    ((signature (singular B)).guard_mono (display p))
  SignatureSimplicialFibrationRecognition.monoReflection (elementMap boundary) mono weak p ⟨fibrant⟩ (request p)

/-- A simplicial Kan fibration supplies whole original cap-and-wall
    fillers after transposition. The chosen operation is one cubical
    map on the presheaf of all boxes, so its restrictions are uniform. -/
def singularAlgebra : Algebra (signature (singular B)) where
  carrier := display p
  operation := ⟨transpose (filled p fibrant).map,
    (transpose_target (filled p fibrant).map p).symm.trans
      ((congrArg transpose (filled p fibrant).readsBottom).trans (transpose_untranspose (base (display p))))⟩
  agrees := (transpose_source (capWall p) (filled p fibrant).map).symm.trans
    ((congrArg transpose (filled p fibrant).readsTop).trans (transpose_untranspose (boundaryMap (display p))))

def singularKan : Kan Cofibrations.original (singularMap p) :=
  kan (readChoices (singularAlgebra p fibrant))

variable {S T : Context.{u}} (i : Map S T)

/-- The right adjoint turns any actual Kan test into an original
    cubical filling problem. Transposition preserves both triangles. -/
def realizedLifts (lifts : Lifts i) : Against KanTests (elementMap i) := by
  intro A B over kanTest square
  let cap := transpose square.top
  let goal := transpose square.bottom
  have agrees : cap.thenMap (singularMap over) = i.thenMap goal :=
    (transpose_target square.top over).symm.trans
      ((congrArg transpose square.commutes).trans (transpose_source i square.bottom))
  let solution := lifts (singularMap over) (singularKan over (Classical.choice kanTest)) cap goal agrees
  let chosen := Classical.choose solution
  have reads := Classical.choose_spec solution
  exact ⟨untranspose chosen,
    (untranspose_source i chosen).symm.trans ((congrArg untranspose reads.1).trans (untranspose_transpose square.top)),
    (untranspose_target chosen over).symm.trans ((congrArg untranspose reads.2).trans (untranspose_transpose square.bottom))⟩

/-- An original cubical left lifting map is inverted by native Kan
    realization of its actual cube-element nerve. -/
def realizedInverse (lifts : Lifts i) : Inverse (nativeRealization.functor.map (elementMap i)) :=
  SignatureSimplicialCompletionInversion.inverseFromLifts (elementMap i) basicProducts (realizedLifts i lifts)

/-- This is the actual support-ordinal native completion unit, not
    merely a comparison at any specified finite cut. -/
def relativeCompletionInverse {A : Context.{u}} (seed : Object A) :
    Inverse (nativeRealization.functor.map (elementMap (SignatureNativeRelativeKanCompletion.seedUnit seed).val)) :=
  realizedInverse _ (completion seed)

/-- The small representative has the same verified weak unit. -/
def smallCompletionInverse {A : Context.{u}} (seed : Object A)
    (smallBase : SignatureNativeRelativeKanSmallness.Small.{u} A)
    (smallSeed : SignatureNativeRelativeKanSmallness.Small.{u} seed.total) :
    Inverse (nativeRealization.functor.map
      (elementMap (SignatureNativeRelativeKanSmallness.nativeSeedUnit seed smallBase smallSeed))) :=
  realizedInverse _ (nativeCompletion seed smallBase smallSeed)

end
end NatCubical.Glue.Sections.SignatureCubicalLeftMapsRealization
