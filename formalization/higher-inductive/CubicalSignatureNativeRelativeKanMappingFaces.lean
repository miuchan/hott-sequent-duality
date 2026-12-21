import CubicalSignatureNativeLeftMapFaces

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanMappingFaces

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativePrefixRelativeMapSpaces (Product tensor Space restrict)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts contractedOfFaceLifts)

universe u

noncomputable section

variable {A : Context.{u}} (seed : Object A)

private abbrev R := (free seed).carrier

section Lifting

variable {K U V : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K) (over : Map U V)

abbrev seedAlong (K : Context.{u}) := tensor (seedUnit seed).val (Map.identityMap K)
abbrev faceAlong := tensor (Map.identityMap (R seed).total) (inclusion face)

variable (side : Map (Product (R seed).total (faceContext face)) U)
  (goal : Map (Product (R seed).total K) V) (start : Map (Product seed.total K) U)


/-- The completed seed lifts prescribed maps against every original
    Kan map, relative to any original cofibrant parameter face. The
    full target map and the entire maps on the face and seed are fixed. -/
theorem liftAgainst
    (sideOver : side.thenMap over = (faceAlong seed face).thenMap goal)
    (startOver : start.thenMap over = (seedAlong seed K).thenMap goal)
    (fits : (seedAlong seed (faceContext face)).thenMap side =
      (tensor (Map.identityMap seed.total) (inclusion face)).thenMap start)
    (kan : Kan Cofibrations.original over) : ∃ selected : Map (Product (R seed).total K) U,
    selected.thenMap over = goal ∧ (faceAlong seed face).thenMap selected = side ∧
      (seedAlong seed K).thenMap selected = start :=
  SignatureNativeLeftMapFaces.liftProduct (seedUnit seed).val (SignatureNativeKanLeftLifting.completion seed)
    face over kan side goal start sideOver startOver fits

end Lifting

variable (target : Object A)

/-- Restriction of arbitrary relative maps along the actual completion
    unit needs no preservation of chosen target fillers. -/
def restriction : Map (Space (R seed).project target.project) (Space seed.project target.project) :=
  restrict seed.project target.project (R seed).project (seedUnit seed).val (seedUnit seed).property

/-- Restriction into a chosen Kan target lifts every original parameter face. -/
theorem faceLifts (kan : Kan Cofibrations.original target.project) : FaceLifts (restriction seed target) :=
  SignatureNativeLeftMapFaces.faceLifts (seedUnit seed) (SignatureNativeKanLeftLifting.completion seed) target kan

def contracted (kan : Kan Cofibrations.original target.project) :
    PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators.ContractedFibres
      (restriction seed target) :=
  contractedOfFaceLifts (restriction seed target) (faceLifts seed target kan)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanMappingFaces
