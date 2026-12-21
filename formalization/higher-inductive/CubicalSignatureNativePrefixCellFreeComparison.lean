import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativePrefixCoherentLoopLifting

namespace NatCubical.Glue.Sections.SignatureNativePrefixCellFreeComparison

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (pushout seed cell Cocone)
open SignatureNativePrefixCellAttachmentCubes (CubeBoundary)
open SignatureNativePrefixRelativeMapSpaces (Space SliceMap atZero fromZero restrict restrict_zero)
open SignatureNativePrefixLoopPairLifting (Mono PairLifts restrictionLifts)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

variable {A K S D R E : Context.{u}}
  (guard : Map K D) (boundary : Map K S)
  (overS : Map S A) (overD : Map D A) (fits : boundary.thenMap overS = guard.thenMap overD)
  (overR : Map R A) (overE : Map E A)

/-- The original guarded attaching diagram computes the actual cubical
    pushout in the slice, retaining both source legs. -/
abbrev attachmentOver := SignatureNativePrefixCellAttachment.over guard boundary overS overD fits

variable (replacement : FamilyMap (attachmentOver guard boundary overS overD fits) overR (Map.identityMap A))

theorem replacement_over :
    replacement.value.thenMap overR = attachmentOver guard boundary overS overD fits :=
  Map.equal_of_apply_eq replacement.over

/-- Restriction of the entire relative mapping presheaf, rather than
    merely classification of its set of vertices. -/
def restrictionMap : Map (Space overR overE) (Space (attachmentOver guard boundary overS overD fits) overE) :=
  restrict _ overE overR replacement.value (replacement_over guard boundary overS overD fits overR replacement)

/-- In every degree the fibre equation can be checked on the whole
    original seed and cell mapping cubes. -/
theorem restricts_iff {rank : Nat} (cube : (Space overR overE).At rank)
    (target : (Space (attachmentOver guard boundary overS overD fits) overE).At rank) :
    (restrictionMap guard boundary overS overD fits overR overE replacement).apply cube = target ↔
      let lifted := CubeBoundary.read guard boundary fits
        ((restrictionMap guard boundary overS overD fits overR overE replacement).apply cube)
      let given := CubeBoundary.read guard boundary fits target
      lifted.old = given.old ∧ lifted.added = given.added := by
  constructor
  · intro agrees
    exact ⟨congrArg (fun cube => (CubeBoundary.read guard boundary fits cube).old) agrees,
      congrArg (fun cube => (CubeBoundary.read guard boundary fits cube).added) agrees⟩
  · intro agrees
    let actual := (restrictionMap guard boundary overS overD fits overR overE replacement).apply cube
    exact (CubeBoundary.name_read guard boundary fits actual).symm.trans
      ((congrArg (CubeBoundary.name guard boundary fits)
        (CubeBoundary.ext guard boundary agrees.1 agrees.2)).trans
        (CubeBoundary.name_read guard boundary fits target))

variable (mono : Mono replacement.value) (pairs : PairLifts overR overE replacement.value)

/-- Any monic replacement with the actual product-union lifting
    property has contractible extension fibres in every degree. -/
def contract :
    ContractedFibres (restrictionMap guard boundary overS overD fits overR overE replacement) :=
  contractedOfLifts _
    (restrictionLifts (attachmentOver guard boundary overS overD fits) overR overE replacement.value
      (replacement_over guard boundary overS overD fits overR replacement) mono pairs)

variable (request : Cocone guard boundary overS overD overE)

abbrev targetVertex :=
  let chosen := Cocone.name guard boundary fits request
  fromZero (attachmentOver guard boundary overS overD fits) overE
    ⟨chosen.value, Map.equal_of_apply_eq chosen.over⟩

/-- The centre of the extension fibre is an ordinary map preserving
    the entire specified seed and attached cell. -/
def extend : SliceMap overR overE :=
  atZero overR overE ((contract guard boundary overS overD fits overR overE replacement mono pairs).centre.apply
    (targetVertex guard boundary overS overD fits overE request))

theorem extends_attachment :
    replacement.value.thenMap (extend guard boundary overS overD fits overR overE replacement mono pairs request).val =
      (Cocone.name guard boundary fits request).value := by
  let answer := contract guard boundary overS overD fits overR overE replacement mono pairs
  let vertex := targetVertex guard boundary overS overD fits overE request
  have observed := congrArg (fun cube => (atZero (attachmentOver guard boundary overS overD fits) overE cube).val)
    (answer.sectionAt vertex)
  exact (restrict_zero (attachmentOver guard boundary overS overD fits) overE overR replacement.value
    (replacement_over guard boundary overS overD fits overR replacement) (answer.centre.apply vertex)).symm.trans observed

theorem extends_seed :
    ((seed guard boundary).thenMap replacement.value).thenMap
      (extend guard boundary overS overD fits overR overE replacement mono pairs request).val = request.onSeed :=
  congrArg (seed guard boundary).thenMap
    (extends_attachment guard boundary overS overD fits overR overE replacement mono pairs request)

theorem extends_cell :
    ((cell guard boundary).thenMap replacement.value).thenMap
      (extend guard boundary overS overD fits overR overE replacement mono pairs request).val = request.onCell :=
  congrArg (cell guard boundary).thenMap
    (extends_attachment guard boundary overS overD fits overR overE replacement mono pairs request)

/-- At rank zero, belonging to the restriction fibre is exactly the
    pair of original strict equations on the seed and the cell. -/
theorem vertex_iff (cube : (Space overR overE).At 0) :
    (restrictionMap guard boundary overS overD fits overR overE replacement).apply cube =
        targetVertex guard boundary overS overD fits overE request ↔
      ((seed guard boundary).thenMap (replacement.value.thenMap (atZero overR overE cube).val) = request.onSeed) ∧
      ((cell guard boundary).thenMap (replacement.value.thenMap (atZero overR overE cube).val) = request.onCell) := by
  let rawOver := attachmentOver guard boundary overS overD fits
  let target := targetVertex guard boundary overS overD fits overE request
  let result := (restrictionMap guard boundary overS overD fits overR overE replacement).apply cube
  constructor
  · intro agrees
    have compared : replacement.value.thenMap (atZero overR overE cube).val = (Cocone.name guard boundary fits request).value :=
      congrArg (fun field => (atZero rawOver overE field).val) agrees
    exact ⟨congrArg (seed guard boundary).thenMap compared, congrArg (cell guard boundary).thenMap compared⟩
  · intro reads
    have compared : atZero rawOver overE result = atZero rawOver overE target := by
      apply Subtype.ext
      exact SignatureNativePrefixCellAttachment.ext guard boundary reads.1 reads.2
    exact (SignatureNativePrefixRelativeMapSpaces.fromZero_atZero rawOver overE result).symm.trans
      ((congrArg (fromZero rawOver overE) compared).trans
        (SignatureNativePrefixRelativeMapSpaces.fromZero_atZero rawOver overE target))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCellFreeComparison
