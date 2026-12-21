import CubicalSignatureNativeAttachmentMatchingLift
import CubicalSignatureNativeExpandedPointLoopRoofTransfer

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopEarlierRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeExpandedRawCircleInitiality (circle model)
open SignatureNativeEmptySeedContinuationExample (site)
open SignatureNativeCheckedLoopKanCompletion (raw_small)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeSmallAttachmentCompletion (raw)
open SignatureNativeAttachmentRoofCompletion (matchingSeed contractFromEarlier EarlierRoofRetraction retractToEarlier)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

private theorem smallPoint (_ : P.models.Obj) : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

private abbrev smallCircle (X : P.models.Obj) := raw_small (site P) X (smallPoint P X)

private def identityChart (A : Context.{u}) : Iso A A :=
  ⟨Map.identityMap A, Map.identityMap A, fun _ => rfl, fun _ => rfl⟩

/-- The raw name in every original earlier matching object lifts.
    The one-point clock and its complete loop have identity transport. -/
theorem matchingLifts {start X : P.models.Obj} (leg : P.models.Hom X start) :
    Lifts (matchingSeed (model P start) leg).project :=
  SignatureNativeAttachmentMatchingLift.loop (site P) (model P start) leg
    (identityChart onePoint.{u+1}) rfl
    (nativeCompletion (raw (circle P) start).carrier (smallPoint P start) (smallCircle P start))

/-- The full outgoing roof nerve is a simplicial homotopy retract of
    its predecessor, including when only the realization is contractible. -/
def rawRetraction {start : P.models.Obj}
    (target : SignatureNativeSmallAttachmentModels.Model (circle P)) :
    EarlierRoofRetraction (model P start) target :=
  retractToEarlier (model P start) (smallPoint P) target (smallCircle P)
    (fun f _ => @matchingLifts _ P _ _ f)

/-- The full nerve contraction continues across the actual free circle
    from an earlier model with contracted outgoing marked roof nerves. -/
def rawInitial {start : P.models.Obj} (earlier : InitialAt P.Marked start) :
    InitialAt (Marked (circle P)) (model P start) :=
  fun target => contractFromEarlier (model P start) (smallPoint P) target
    (smallCircle P) (fun f _ => @matchingLifts _ P _ _ f) (earlier target.old)

/-- A contraction at every earlier roof nerve carries over to the
    exact written point and loop under its original marked roof nerves. -/
def checkedInitial (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)
    (earlier : InitialAt stage.old.Marked stage.center) :
    InitialAt (native stage.old host reflexive).Marked
      (SignatureNativeExpandedPointLoopInitiality.model stage host reflexive) :=
  SignatureNativeExpandedPointLoopRoofTransfer.checkedInitial stage host reflexive (rawInitial stage.old earlier)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopEarlierRoofs
