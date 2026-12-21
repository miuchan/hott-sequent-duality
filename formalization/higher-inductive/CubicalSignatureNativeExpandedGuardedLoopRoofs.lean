import CubicalSignatureNativeExpandedGuardedLoopInitiality
import CubicalSignatureNativeAttachmentEarlierRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeExpandedGuardedLoopRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead Admission rule inputSmall inputCartesian seedCartesian)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedAttachmentIdentity (next)
open SignatureNativeExpandedLoopModels (geometry geometric)
open SignatureNativeExpandedLoopEquivalence (equivalence realization_marks)
open SignatureNativeExpandedLoopModelMaps (read_marks)
open SignatureNativeExpandedGuardedLoopInitiality (rawModel model model_reads compiled model_retains_base)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentModels (Marked)
open SignatureNativeAttachmentEarlierRoofInitiality (matchingSeed_lifts)
open SignatureNativeAttachmentRoofCompletion (contractFromEarlier)
open SignatureCocycleNerveInitiality (InitialAt transfer)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : SignatureKaposiKovacsSyntax.RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed) (ready : Admission head)

include ready in
private theorem smallName (X : P.models.Obj) : Small.{u} ((geometry head).total X) :=
  SignatureNativeExpandedLoopAttachment.small (rule head)
    (displayedSmall (head.seed.family X).family (ready.result.small X)) (inputSmall head ready X)

/-- The completed attachment of the old seed, guarded point, and full
    loop has the complete higher mapping-space calculation. The original
    guarded boundary is retained by the Cartesian comparison on marks. -/
def rawInitial {start : P.models.Obj} (prior : InitialAt P.Marked start) :
    InitialAt (Marked (geometry head)) (rawModel head ready start) :=
  fun target => contractFromEarlier (rawModel head ready start) ready.result.small target (smallName head ready)
    (fun f marked => matchingSeed_lifts (geometry head) ready.result.small (smallName head ready) f
      (ready.result.uniform f marked).kan (SignatureNativeExpandedLoopAttachment.cartesian (rule head) f
        (inputCartesian head ready f marked) (seedCartesian head ready f marked))) (prior target.old)

variable (reflexive : Reflexive host)

/-- The original guarded constructor and its written loop continuation
    inherit the entire outgoing marked nerves, rather than only the
    ordinary universal property of their completed model. -/
def checkedInitial {start : P.models.Obj} (prior : InitialAt P.Marked start) :
    InitialAt (next head reflexive ready.result.supports).Marked (model head ready reflexive start) := by
  intro target
  let eqv := equivalence head reflexive ready.result.supports
  let actual := next head reflexive ready.result.supports
  let source := model head ready reflexive start
  have reads : eqv.backward.obj source = rawModel head ready start := model_reads head ready reflexive start
  exact transfer (Marked (geometry head)) actual.Marked actual.hypercovers eqv.forward eqv.backward
    (fun f mark => (realization_marks head reflexive ready.result.supports f).mpr mark)
    (fun f mark => (read_marks head reflexive ready.result.supports f).mp mark)
    eqv.counit source target (actual.isoMarked (eqv.counitInverse source))
    (reads.symm ▸ rawInitial head ready prior (eqv.backward.obj target))

/-- The exact prefix returned by the written loop compiler, equipped
    with the original universal model and its outgoing roof contractions. -/
def compiledModel (prior : SignatureNativeRawRoofInitiality.Model P) :
    SignatureNativeRawRoofInitiality.Model (compiled head ready reflexive).finalPrefix :=
  ⟨model head ready reflexive prior.object, checkedInitial head ready reflexive prior.outgoing⟩

theorem compiledModel_retains (prior : SignatureNativeRawRoofInitiality.Model P) :
    (compiledModel head ready reflexive prior).object.old.old = prior.object :=
  model_retains_base head ready reflexive prior.object

end
end NatCubical.Glue.Sections.SignatureNativeExpandedGuardedLoopRoofs
