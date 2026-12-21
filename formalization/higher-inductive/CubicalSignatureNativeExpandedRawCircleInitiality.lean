import CubicalSignatureNativeCheckedLoopAttachmentModels
import CubicalSignatureNativeSmallAttachmentInitialPrefix
import CubicalSignatureNativeEmptySeedContinuationExample

namespace NatCubical.Glue.Sections.SignatureNativeExpandedRawCircleInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCheckedLoopAttachmentModels (attached)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeSmallAttachmentInitialPrefix (localizedInitial)
open SignatureNativeSmallAttachmentCompletion (raw candidates)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentModels (category Marked)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallKanForward (forward_id)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

abbrev circle := attached (site P)

private theorem smallBase (_ : P.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

private abbrev smallCircle (X : P.models.Obj) := raw_small (site P) X (smallBase P X)

private abbrev pick := candidates (attached := circle P) (smallBase P) (smallCircle P)

private theorem candidate_marked {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    Marked (circle P) ((pick P).map f) := by
  let first := (pick P).obj X
  let next := (pick P).map f
  let identity := SignatureNativePrefixUniverseModels.Arrow.id first.display
  have reads : next.value = Map.identityMap first.total :=
    congrArg FamilyMap.value (forward_id (X := (raw (circle P) X).carrier) (smallBase P X) (smallCircle P X))
  have same : matchingMap next.display = matchingMap identity :=
    Map.equal_of_apply_eq fun probe => Subtype.ext (Prod.ext (congrArg (fun map => map.apply probe) reads) rfl)
  exact ⟨marked, ⟨same.symm ▸ identityUniform first.display⟩⟩

abbrev model (start : P.models.Obj) := (pick P).obj start

/-- The actual free circle attachment extends each given localized
    initial base model, with the original display and its full marks. -/
def initial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localized (circle P)) (model P start) :=
  localizedInitial (circle P) (smallBase P) (smallCircle P)
    (fun f marked => Localization.inverts (D := category (circle P)) (Marked (circle P))
      ((pick P).map f) (candidate_marked P f marked)) prior

end
end NatCubical.Glue.Sections.SignatureNativeExpandedRawCircleInitiality
