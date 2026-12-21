import CubicalSignatureNativeHeadRoofAdmission
import CubicalSignatureNativeCoveredRealizedInitiality
import CubicalSignatureNativeCodeLineRealizedInitiality
import CubicalSignatureNativeEndpointRealizedAdmission
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeLegacyRealizedAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature checkSignature)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Leaf Checked)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativeRawTapeCompiler (Head Tape Resolver compile)
open SignatureNativeRealizedInitiality (HeadAdmission Outgoing Admitted alongFree universeHead ofContraction)
open SignatureNativeRawRoofInitiality (sortStep)
open SignatureNativeHeadRoofAdmission (Admission installHead)
open SignatureNativeCodeLineRealizedInitiality (representedHead namedHead selected selected_retains propagate)
open SignatureNativeCoveredRealizedInitiality (carrierOutgoing)
open SignatureNativeEndpointRealizedAdmission (represented resolved represented_field resolved_field)
open SignatureSimplicialRealization (Realization)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)

universe u v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)
  {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {start : P.models.Obj}

section Lowered

variable {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

private def lowerLeaf (leaf : Leaf host P recipe site)
    (ready : SignatureNativeLoweredRoofCompilation.Admission start leaf) :
    Σ field : leaf.next.models.Obj, PLift ((ancestor leaf).functor.obj field = start) ×
      (Outgoing eval P start → Outgoing eval leaf.next field) := by
  cases leaf with
  | «universe» _ =>
    let step := sortStep site.input
    exact ⟨step.free.obj start, ⟨rfl⟩, fun prior => (alongFree eval step ⟨start, prior⟩).outgoing⟩
  | decoded _ data =>
    exact ⟨SignatureNativeLoweredGuardedRoofs.field data.guard.rule start ready.down.down, ⟨rfl⟩,
      fun prior => carrierOutgoing eval data.guard.rule ready.down.down prior⟩
  | identity _ data =>
    exact ⟨selected ready, ⟨selected_retains ready⟩,
      fun prior => propagate eval ready (SignatureNativeMixedCodeLineEvaluated.adjoin P data.operations).hypercovers prior⟩
  | namedIdentity _ data =>
    exact ⟨selected ready, ⟨selected_retains ready⟩, fun prior => propagate eval ready data.next.hypercovers prior⟩

private theorem lowerLeaf_field (leaf : Leaf host P recipe site)
    (prior : SignatureNativeRawRoofInitiality.Model P)
    (ready : SignatureNativeLoweredRoofCompilation.Admission prior.object leaf) :
    (lowerLeaf eval leaf ready).1 = (SignatureNativeLoweredRoofCompilation.installLeaf leaf prior ready).object := by
  cases leaf with
  | «universe» _ => rfl
  | decoded _ _ => rfl
  | identity _ _ => cases ready <;> rfl
  | namedIdentity _ _ => cases ready <;> rfl

/-- All terminal leaves of the original lowered head retain its
    installed field and propagate realized initiality. -/
def lowered (head : Checked (host := host) site written)
    (ready : SignatureNativeLoweredRoofCompilation.Admission start head.result.leaf) :
    HeadAdmission eval (Head.lowered head) start :=
  let result := lowerLeaf eval head.result.leaf ready
  ⟨result.1, result.2.1.down, result.2.2⟩

theorem lowered_field (head : Checked (host := host) site written)
    (prior : SignatureNativeRawRoofInitiality.Model P)
    (ready : SignatureNativeLoweredRoofCompilation.Admission prior.object head.result.leaf) :
    (lowered eval head ready).field = (SignatureNativeLoweredRoofCompilation.installHead head prior ready).object :=
  lowerLeaf_field eval head.result.leaf prior ready

end Lowered

/-- Every existing geometric admission provides the realized property
    at the same checked head, from realized initiality of its source. -/
def head (selectedHead : Head host site written) (ready : Admission start selectedHead) :
    HeadAdmission eval selectedHead start := by
  cases selectedHead with
  | «universe» => exact universeHead eval site start
  | lowered found => exact lowered eval found ready
  | represented found => exact represented eval found ready
  | resolvedEndpoint found => exact resolved eval found ready
  | codeLine found => exact representedHead eval found ready
  | namedCodeLine found => exact namedHead eval found ready
  | resolvedCodeLine lower upper => exact SignatureNativeCodeLineRealizedInitiality.resolvedHead eval lower upper ready

theorem head_field (selectedHead : Head host site written)
    (prior : SignatureNativeRawRoofInitiality.Model P) (ready : Admission prior.object selectedHead) :
    (head eval selectedHead ready).field = (installHead selectedHead prior ready).object := by
  cases selectedHead with
  | «universe» => rfl
  | lowered found => exact lowered_field eval found prior ready
  | represented found => exact represented_field eval found prior ready
  | resolvedEndpoint found => exact resolved_field eval found prior ready
  | codeLine found => cases ready <;> rfl
  | namedCodeLine found => cases ready <;> rfl
  | resolvedCodeLine _ _ => cases ready <;> rfl

section Tape

variable {last : Scope.{u}} {finish : Site Q.paths last} {source : RawSignature}
  {tape : Tape host site source finish} {prior : SignatureNativeRawRoofInitiality.Model P}

omit start in
/-- Reuse an existing geometric admission for a whole checked tape,
    preserving its intermediate selected fields. -/
def admitted (legacy : SignatureNativeHeadRoofAdmission.Admitted host tape prior) :
    Admitted eval host tape prior.object := by
  clear start
  induction legacy with
  | nil prior => exact .nil _ prior.object
  | @cons _ _ _ _ _ _ _ _ selectedHead _ prior ready _ rest =>
    exact .cons (head eval selectedHead ready) ((head_field eval selectedHead prior ready).symm ▸ rest)

private theorem final_cast {first next : P.models.Obj} (same : first = next)
    (ready : Admitted eval host tape first) :
    ((same ▸ ready : Admitted eval host tape next).choices).finalModel = ready.choices.finalModel := by
  cases same
  rfl

theorem admitted_field (legacy : SignatureNativeHeadRoofAdmission.Admitted host tape prior) :
    (admitted eval legacy).choices.finalModel = legacy.model.object := by
  induction legacy with
  | nil _ => rfl
  | @cons _ _ _ _ _ _ _ _ selectedHead _ prior ready tail rest =>
    exact (final_cast eval (head_field eval selectedHead prior ready).symm (admitted eval tail)).trans rest

/-- Run the original compiler with its existing head certificates and
    obtain concrete Kan initiality for the very same installed model. -/
theorem compile_native (legacy : SignatureNativeHeadRoofAdmission.Admitted host tape prior)
    (resolver : Resolver B host) (state : resolver.State site) (fits : tape.Fits resolver state) :
    compile resolver site state source =
      some ⟨Q, last, finish, tape, tape.finalState resolver state⟩ ∧
    checkSignature host scope source = some last ∧
    ∃ model : SignatureNativeRealizedInitiality.Model nativeRealization.{u+1} Q,
      model.object = legacy.model.object ∧ tape.replay.restriction.functor.obj model.object = prior.object := by
  let verified := admitted nativeRealization.{u+1} legacy
  let previous := ofContraction nativeRealization.{u+1} prior
  exact ⟨tape.compile_replays resolver state fits, tape.checks, verified.model nativeRealization.{u+1} previous.outgoing,
    admitted_field nativeRealization.{u+1} legacy, verified.choices.retains⟩

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeLegacyRealizedAdmission
