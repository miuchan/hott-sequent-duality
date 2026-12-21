import CubicalSignatureNativeSmallGuardedCellCompletion
import CubicalSignatureNativeRelativeKanMappingUniform

namespace NatCubical.Glue.Sections.SignatureNativeSmallGuardedOrdinaryMapping

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (base oldLeg newLeg includeGuard guardValue seedOver index fits request_seed request_cell)
open SignatureNativePrefixGuardedCellFree (targetFibre pulledRequest pulledRequest_reads seedUnit cellUnit)
open SignatureNativePrefixCellFreeComparison (restrictionMap)
open SignatureNativePrefixRelativeMapSpaces (Space atZero fromZero restrict_zero)
open SignatureNativeRelativeKanMappingUniform (uniformOfIso)
open SignatureNativeRelativeKanSmallness (Small nativeChart nativeChart_over)
open SignatureNativeSmallGuardedCellCompletion (replacement attachment_small unit_reads)
open SignatureNativeSaturatedGuardedCells (raw)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion) (X : C.Obj)
  (smallBase : Small.{u} (D.space X)) (smallInput : Small.{u} (rule.input.space X))

private abbrev chosenSmall := replacement rule X smallBase smallInput

private def source : Object (D.space X) :=
  ⟨(chosenSmall rule X smallBase smallInput).family.family.total, (chosenSmall rule X smallBase smallInput).family.family.projection⟩

private def incoming : Move (raw rule X) (source rule X smallBase smallInput) :=
  ⟨(chosenSmall rule X smallBase smallInput).unitMap.value,
    Map.equal_of_apply_eq (chosenSmall rule X smallBase smallInput).unitMap.over⟩

variable (target : Model rule) (f : C.Hom X target.old)

private def targetSlice : Object (D.space X) :=
  ⟨(targetFibre rule X target f).family.total, (targetFibre rule X target f).family.projection⟩

abbrev restriction := restrictionMap (includeGuard rule X) (guardValue rule X) (seedOver (entry := entry) X)
  (index rule X) (fits rule X) (source rule X smallBase smallInput).project (targetSlice rule X target f).project
  (chosenSmall rule X smallBase smallInput).unitMap

/-- The actual small guarded replacement has uniform whole extension
    in the original slice, for the actual chosen Kan target. -/
def uniform : UniformFillers (over := restriction rule X smallBase smallInput target f) Cofibrations.original :=
  uniformOfIso (raw rule X) (targetSlice rule X target f)
    (small := source rule X smallBase smallInput)
    (nativeChart (raw rule X) smallBase (attachment_small rule X smallBase smallInput))
    (nativeChart_over (raw rule X) smallBase (attachment_small rule X smallBase smallInput))
    (incoming rule X smallBase smallInput) (unit_reads rule X smallBase smallInput) (targetFibre rule X target f).kan

def contracted : ContractedFibres (restriction rule X smallBase smallInput target f) :=
  (uniform rule X smallBase smallInput target f).contractedFibres

private abbrev requestVertex := fromZero (base rule X) (targetSlice rule X target f).project
  ⟨(pulledRequest rule X target f).value, Map.equal_of_apply_eq (pulledRequest rule X target f).over⟩

private abbrev choiceCube := (contracted rule X smallBase smallInput target f).centre.apply (requestVertex rule X target f)

private def inSlice := atZero (source rule X smallBase smallInput).project (targetSlice rule X target f).project
  (choiceCube rule X smallBase smallInput target f)

private theorem reads_in_slice : (chosenSmall rule X smallBase smallInput).unitMap.value.thenMap
    (inSlice rule X smallBase smallInput target f).val = (pulledRequest rule X target f).value := by
  have read := (contracted rule X smallBase smallInput target f).sectionAt (requestVertex rule X target f)
  exact (restrict_zero (base rule X) (targetSlice rule X target f).project
      (source rule X smallBase smallInput).project (chosenSmall rule X smallBase smallInput).unitMap.value
      (incoming rule X smallBase smallInput).property (choiceCube rule X smallBase smallInput target f)).symm.trans
    (congrArg (fun cube => (atZero (base rule X) (targetSlice rule X target f).project cube).val) read)

private abbrev intoTarget := ((entry.family target.old).family.reindexFamilyMap (D.change f)).value

/-- The centre yields a map to the actual target over the prescribed
    earlier arrow of models. This is an ordinary relative map. -/
def extension : FamilyMap (source rule X smallBase smallInput).project (entry.family target.old).family.projection (D.change f) :=
  ⟨(inSlice rule X smallBase smallInput target f).val.thenMap (intoTarget rule X target f), fun point =>
    (((entry.family target.old).family.reindexFamilyMap (D.change f)).over
      ((inSlice rule X smallBase smallInput target f).val.apply point)).trans
      (congrArg (D.change f).apply (congrArg (fun map => map.apply point) (inSlice rule X smallBase smallInput target f).property))⟩

private theorem extension_attachment : (chosenSmall rule X smallBase smallInput).unitMap.value.thenMap
    (extension rule X smallBase smallInput target f).value =
    (SignatureNativePrefixGuardedCellAttachment.request rule X target f).value :=
  (congrArg (fun map => map.thenMap (intoTarget rule X target f)) (reads_in_slice rule X smallBase smallInput target f)).trans
    (pulledRequest_reads rule X target f)

theorem extension_seed : (seedUnit rule X (chosenSmall rule X smallBase smallInput)).thenMap
    (extension rule X smallBase smallInput target f).value = (entry.change f).value :=
  (congrArg (oldLeg rule X).thenMap (extension_attachment rule X smallBase smallInput target f)).trans (request_seed rule X target f)

theorem extension_cell : (cellUnit rule X (chosenSmall rule X smallBase smallInput)).thenMap
    (extension rule X smallBase smallInput target f).value = (rule.input.change f).thenMap target.value :=
  (congrArg (newLeg rule X).thenMap (extension_attachment rule X smallBase smallInput target f)).trans (request_cell rule X target f)

end
end NatCubical.Glue.Sections.SignatureNativeSmallGuardedOrdinaryMapping
