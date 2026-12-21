import CubicalSignatureNativeRelativeKanMappingUniform
import CubicalSignatureNativeVariableBaseAttachmentLifting

namespace NatCubical.Glue.Sections.SignatureNativeCompletionCornerLifts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeChart nativeSeedUnit nativeSeedUnit_reads)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePointedChoiceFilling (maps postcompose)
open SignatureNativeGuardedCellCorners (precompose)
open SignatureNativeVariableBaseAttachmentLifting (Requests corner evaluate transpose transpose_evaluate)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section
set_option maxHeartbeats 1500000

variable {A : Context.{u}} (seed : Object A) (base : Small.{u} A) (input : Small.{u} seed.total)

abbrev completed := (nativeModel seed base input).family.total
abbrev insert := nativeSeedUnit seed base input

section Faces

variable {K U V : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K) (over : Map U V)

private abbrev seedOn (K : Context.{u}) := tensor (insert seed base input) (Map.identityMap K)
private abbrev faceOn := tensor (Map.identityMap (completed seed base input)) (inclusion face)

private abbrev smallToLarge (K : Context.{u}) := tensor (nativeChart seed base input).forward (Map.identityMap K)
private abbrev largeToSmall (K : Context.{u}) := tensor (nativeChart seed base input).backward (Map.identityMap K)

/-- The actual small native completion admits all the same relative
parameter-face lifts as the unreified free seed. -/
theorem liftAgainst (side : Map (Product (completed seed base input) (faceContext face)) U)
    (goal : Map (Product (completed seed base input) K) V) (start : Map (Product seed.total K) U)
    (sideOver : side.thenMap over = (faceOn seed base input face).thenMap goal)
    (startOver : start.thenMap over = (seedOn seed base input K).thenMap goal)
    (agrees : (seedOn seed base input (faceContext face)).thenMap side =
      (tensor (Map.identityMap seed.total) (inclusion face)).thenMap start)
    (kan : Kan Cofibrations.original over) :
    ∃ value : Map (Product (completed seed base input) K) U,
      value.thenMap over = goal ∧ (faceOn seed base input face).thenMap value = side ∧
        (seedOn seed base input K).thenMap value = start := by
  let largeSide := (largeToSmall seed base input (faceContext face)).thenMap side
  let largeGoal := (largeToSmall seed base input K).thenMap goal
  have largeSideOver : largeSide.thenMap over =
      (SignatureNativeRelativeKanMappingFaces.faceAlong seed face).thenMap largeGoal :=
    congrArg (largeToSmall seed base input (faceContext face)).thenMap sideOver
  have largeStartOver : start.thenMap over = (SignatureNativeRelativeKanMappingFaces.seedAlong seed K).thenMap largeGoal := startOver
  have largeAgrees : (SignatureNativeRelativeKanMappingFaces.seedAlong seed (faceContext face)).thenMap largeSide =
      (tensor (Map.identityMap seed.total) (inclusion face)).thenMap start := agrees
  obtain ⟨selected, selectedOver, selectedFace, selectedSeed⟩ :=
    SignatureNativeRelativeKanMappingFaces.liftAgainst seed face over largeSide largeGoal start
      largeSideOver largeStartOver largeAgrees kan
  have returns {D W : Context.{u}} (name : Map (Product (completed seed base input) D) W) :
      (smallToLarge seed base input D).thenMap ((largeToSmall seed base input D).thenMap name) = name :=
    Map.equal_of_apply_eq fun point => congrArg name.apply
      (Prod.ext ((nativeChart seed base input).backward_forward point.1) rfl)
  have keepSeed : (seedOn seed base input K).thenMap (smallToLarge seed base input K) =
      SignatureNativeRelativeKanMappingFaces.seedAlong seed K :=
    Map.equal_of_apply_eq fun point => Prod.ext
      (congrArg (fun map => map.apply point.1) (nativeSeedUnit_reads seed base input)) rfl
  exact ⟨(smallToLarge seed base input K).thenMap selected,
    (congrArg (smallToLarge seed base input K).thenMap selectedOver).trans (returns goal),
    (congrArg (smallToLarge seed base input (faceContext face)).thenMap selectedFace).trans (returns side),
    (congrArg (fun map => map.thenMap selected) keepSeed).trans selectedSeed⟩

end Faces

section Corner

variable {U V : Context.{u}} (over : Map U V)

private def goalMap : Map (Requests (insert seed base input) over) (maps (completed seed base input) V) :=
  ⟨fun request => request.val.1, fun _ _ => rfl⟩

private def seedMap : Map (Requests (insert seed base input) over) (maps seed.total U) :=
  ⟨fun request => request.val.2, fun _ _ => rfl⟩

/-- Both the specified entire target map and its seed lift may vary
through the parameter. Only the original CCHM Kan operation is used. -/
theorem corner_faces (kan : Kan Cofibrations.original over) : FaceLifts (corner (insert seed base input) over) := by
  intro K face side goal fits
  let wanted := evaluate (goal.thenMap (goalMap seed base input over))
  let kept := evaluate (goal.thenMap (seedMap seed base input over))
  let wall := evaluate side
  have onWall : wall.thenMap over = (faceOn seed base input face).thenMap wanted := by
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg (fun map => (map.apply point.2).val.1.apply (point.1, genericCube d)) fits
  have onSeed : kept.thenMap over = (seedOn seed base input K).thenMap wanted := by
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg (fun map => map.apply (point.1, genericCube d)) (goal.apply point.2).property
  have agree : (seedOn seed base input (faceContext face)).thenMap wall =
      (tensor (Map.identityMap seed.total) (inclusion face)).thenMap kept := by
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg (fun map => (map.apply point.2).val.2.apply (point.1, genericCube d)) fits
  obtain ⟨value, atBase, atWall, atSeed⟩ := liftAgainst seed base input face over wall wanted kept onWall onSeed agree kan
  refine ⟨transpose value, ?_, ?_⟩
  · have alongFace : (inclusion face).thenMap (transpose value) = transpose ((faceOn seed base input face).thenMap value) := by
      apply Map.equal_of_apply_eq
      intro d point
      apply Map.equal_of_apply_eq
      intro e atProbe
      exact congrArg (fun probe => value.apply (atProbe.1, probe))
        (congrArg (fun map => map.apply atProbe.2) (nameMap_natural (inclusion face) point)).symm
    exact alongFace.trans ((congrArg transpose atWall).trans (transpose_evaluate side))
  · apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun map => map.apply point) ((congrArg transpose atBase).trans
        (transpose_evaluate (goal.thenMap (goalMap seed base input over)))))
      (congrArg (fun map => map.apply point) ((congrArg transpose atSeed).trans
        (transpose_evaluate (goal.thenMap (seedMap seed base input over)))))

def corner_uniform (kan : Kan Cofibrations.original over) :
    UniformFillers (over := corner (insert seed base input) over) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform _ (corner_faces seed base input over kan)

/-- The fixed or parameterized fibre of relative lifts contracts in
all cube degrees, retaining the entire prescribed seed and target maps. -/
def contracted (kan : Kan Cofibrations.original over) {K : Context.{u}}
    (request : Map K (Requests (insert seed base input) over)) :
    ContractedFibres ((corner (insert seed base input) over).pullbackProjection request) :=
  ((corner_uniform seed base input over kan).pullback request).contractedFibres

end Corner

end
end NatCubical.Glue.Sections.SignatureNativeCompletionCornerLifts
