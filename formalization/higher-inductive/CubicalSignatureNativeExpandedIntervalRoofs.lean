import CubicalSignatureNativeExpandedIntervalInitiality
import CubicalSignatureNativeAttachmentEarlierRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead Admission rule inputSmall inputCartesian seedCartesian)
open SignatureNativeExpandedAttachmentSite (expandedMeaning expandedMeaning_motion)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedEndpointIdentity (next compiled)
open SignatureNativeExpandedIntervalAttachment (Endpoints)
open SignatureNativeExpandedIntervalModels (geometry geometric Realizes)
open SignatureNativeExpandedIntervalInitiality (rawModel model model_reads model_retains_base)
open SignatureNativeExpandedIntervalEquivalence (equivalence realization_marks)
open SignatureNativeExpandedIntervalModelMaps (read_marks)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeAttachmentEarlierRoofInitiality (matchingSeed_lifts)
open SignatureNativeAttachmentRoofCompletion (contractFromEarlier)
open SignatureCocycleNerveInitiality (InitialAt transfer)
open SignatureNativeRawRoofInitiality (Model)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
variable {written : RawType} {formed : TypeForm scope.total}
variable (head : CheckedHead.{u,v} host site written formed) (ready : Admission head) (boundary : Endpoints (rule head))

include ready in
private theorem nameSmall (X : P.models.Obj) : Small.{u} ((geometry head boundary).total X) :=
  SignatureNativeExpandedIntervalAttachment.small (rule head) boundary
    (displayedSmall (head.seed.family X).family (ready.result.small X)) (inputSmall head ready X)

/-- Normalize actual marked roofs of the completed guarded seed and
signed interval through their original left matching objects. Both
independently specified endpoint sections participate in the raw
Cartesian comparison. -/
def rawInitial {start : P.models.Obj} (prior : InitialAt P.Marked start) :
    InitialAt (C := geometric head boundary) (Marked (geometry head boundary)) (rawModel head ready boundary start) :=
  fun target => contractFromEarlier (rawModel head ready boundary start) ready.result.small target (nameSmall head ready boundary)
    (fun f marked => matchingSeed_lifts (geometry head boundary) ready.result.small (nameSmall head ready boundary) f
      (ready.result.uniform f marked).kan (SignatureNativeExpandedIntervalAttachment.cartesian (rule head) boundary f
        (inputCartesian head ready f marked) (seedCartesian head ready f marked))) (prior target.old)

variable {first last : RawTerm}
variable (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
variable (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)
variable (realization : Realizes head lower upper boundary)

/-- The precise identity continuation selected by the original checked
presentation has contracted outgoing roofs, in all simplex degrees.
Previously checked prefix models may themselves have only roof initiality. -/
def checkedInitial {start : P.models.Obj} (prior : InitialAt P.Marked start) :
    InitialAt (next head lower upper ready.result.supports).Marked
      (model head ready boundary lower upper realization start) := by
  intro target
  let eqv := equivalence head lower upper boundary realization ready.result.supports
  let actual := next head lower upper ready.result.supports
  let source := model head ready boundary lower upper realization start
  have reads : eqv.backward.obj source = rawModel head ready boundary start :=
    model_reads head ready boundary lower upper realization start
  exact transfer (Marked (geometry head boundary)) actual.Marked actual.hypercovers eqv.forward eqv.backward
    (fun f marked => (realization_marks head lower upper boundary realization ready.result.supports f).mpr marked)
    (fun f marked => (read_marks head lower upper boundary realization ready.result.supports f).mp marked)
    eqv.counit source target (actual.isoMarked (eqv.counitInverse source))
    (reads.symm ▸ rawInitial head ready boundary prior (eqv.backward.obj target))

/-- The actual compiled endpoint continuation carries the roof-initial
model, retaining the original guarded declaration and both endpoint reads. -/
def compiledModel (prior : Model P) : Model (compiled head lower upper ready.result.supports).finalPrefix :=
  ⟨model head ready boundary lower upper realization prior.object,
    checkedInitial head ready boundary lower upper realization prior.outgoing⟩

theorem compiledModel_retains (prior : Model P) :
    (compiledModel head ready boundary lower upper realization prior).object.old.old = prior.object :=
  model_retains_base head ready boundary lower upper realization prior.object

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalRoofs
