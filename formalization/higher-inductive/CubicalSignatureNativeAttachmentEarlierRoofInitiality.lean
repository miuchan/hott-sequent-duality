import CubicalSignatureNativeAttachmentRoofCompletion
import CubicalSignatureNativeSmallAttachmentCandidateBaseChange
import CubicalSignatureNativeSmallAttachmentPrefix
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentEarlierRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentCandidateBaseChange (matchingChart pulled pulledCandidate pulled_reads pulled_name_lifts
  rawComparison rawComparisonIso)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativeSmallAttachmentPrefix (extend)
open SignatureNativeAttachmentRoofCompletion (matchingSeed contractFromEarlier EarlierRoofRetraction retractToEarlier)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts comp)
open SignatureNativeKanLeftFrobenius (of_iso)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureCocycleNerveInitiality (InitialAt)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

theorem matchingSeed_reads {X : P.models.Obj} (source : Model attached) (left : P.models.Hom X source.old) :
    (pulled attached source left).name.value.thenMap (matchingChart attached source left).forward =
      (matchingSeed source left).project := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  exact Prod.ext (congrArg (fun map => map.apply point) (pulled_reads attached source left))
    ((pulled attached source left).name.over point)

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  (raw : ∀ X : P.models.Obj, Small.{u} (attached.total X))

/-- The earlier roof can be lifted when the raw attachment is Cartesian
    along its left leg and that leg has a Kan change of arity. -/
theorem matchingSeed_lifts {X Y : P.models.Obj} (left : P.models.Hom X Y)
    (relative : Kan Cofibrations.original (arity.change left))
    (cartesian : TotalPullback (arity.change left) (attached.project Y) (attached.project X) (attached.map left).value) :
    Lifts (matchingSeed (candidate base (raw Y)) left).project := by
  have rawLifts : Lifts (rawComparison attached left) := of_iso (rawComparisonIso attached left cartesian)
  let chart := matchingChart attached (candidate base (raw Y)) left
  have completeLifts : Lifts (pulledCandidate attached base raw left).name.value :=
    pulled_name_lifts attached base raw left relative rawLifts
  have corresponding : Lifts ((pulledCandidate attached base raw left).name.value.thenMap chart.forward) :=
    comp completeLifts (of_iso chart)
  exact no_implicit_lambda% (@Eq.mp _ _
    (congrArg (fun map => Lifts map) (matchingSeed_reads attached (candidate base (raw Y)) left)) (@corresponding))

variable {Y : P.models.Obj}
  (relative : ∀ {X : P.models.Obj} (left : P.models.Hom X Y), P.Marked left → Kan Cofibrations.original (arity.change left))
  (cartesian : ∀ {X : P.models.Obj} (left : P.models.Hom X Y), P.Marked left →
    TotalPullback (arity.change left) (attached.project Y) (attached.project X) (attached.map left).value)

/-- This simplicial retraction also applies when only the realization
    of the earlier roof nerve is known to be weakly contractible. -/
def candidateRetraction (target : Model attached) : EarlierRoofRetraction (candidate base (raw Y)) target :=
  retractToEarlier (candidate base (raw Y)) base target raw
    (fun f mark => matchingSeed_lifts attached base raw f (relative f mark) (cartesian f mark))

/-- Every original outgoing cocycle nerve of the completed attachment
    contracts when the same holds in the earlier prefix. -/
def candidateOutgoing (motion : Motion attached) (prior : InitialAt (C := P.models) P.Marked Y) :
    InitialAt (C := (extend attached motion).models) (extend attached motion).Marked (candidate base (raw Y)) :=
  fun target => contractFromEarlier (candidate base (raw Y)) base target raw
    (fun f mark => matchingSeed_lifts attached base raw f (relative f mark) (cartesian f mark)) (prior target.old)

/-- The new candidate is a model of the extended native prefix with
    the actual marked roof contractions as its higher initiality data. -/
def extendInitial (motion : Motion attached)
    (relative : ∀ {X Y : P.models.Obj} (left : P.models.Hom X Y), P.Marked left → Kan Cofibrations.original (arity.change left))
    (cartesian : ∀ {X Y : P.models.Obj} (left : P.models.Hom X Y), P.Marked left →
      TotalPullback (arity.change left) (attached.project Y) (attached.project X) (attached.map left).value)
    (prior : SignatureNativeRawRoofInitiality.Model P) : SignatureNativeRawRoofInitiality.Model (extend attached motion) :=
  ⟨candidate base (raw prior.object), candidateOutgoing attached base raw relative cartesian motion prior.outgoing⟩

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentEarlierRoofInitiality
