import CubicalSignatureNativeFullGuardedJTape
import CubicalSignatureNativeMixedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeResolvedEndpointInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint Head)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (argument)
open SignatureNativeFullGuardedJTape (resolved compiledHead continuation)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeMixedTelescopeInitiality (InitialModel EmptyInput Carries endpoint sort contractRaw)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

section Resolved

variable {source : RawTerm} (found : ResolvedEndpoint host site source) (start : InitialModel P)
  (empty : EmptyInput start found.rule.input)

def next : InitialModel found.next :=
  endpoint start found.rule found.names found.fibres found.supported found.matching empty

/-- Apply the existing empty-input initiality proof at the exact
    resolved endpoint installed by the ordinary decoded head. -/
def carry {tail : Telescope found.next Q} {last : InitialModel Q}
    (rest : Carries tail (next found start empty) last) :
    Carries ((Head.resolvedEndpoint found).prepend tail) start last :=
  .endpointGuard empty rest

end Resolved

section Continuation

variable {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (before : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) {annotation : RawTerm} (written : CheckedRefl before annotation)
  (choices : Choices B host) (slots : CodeSlots host site) (start : InitialModel P)
  (empty : EmptyInput start site.input)

include empty in
private theorem resolved_empty : EmptyInput start (resolved before face written).rule.input :=
  fun value => empty (((argument before face).map start.object).apply value)

private abbrev firstInitial :=
  next (resolved before face written) start (resolved_empty before face written start empty)

/-- When the original argument is empty at the reached initial model,
    the actual installed identity and next universe carry that model to
    a strict initial model of the compiled continuation. -/
def carryContinuation :
    Σ last : InitialModel (continuation before face written choices slots).finalPrefix,
      Carries (continuation before face written choices slots).tape.models start last :=
  let last := sort (firstInitial before face written start empty) (compiledHead before face written).bound.input
  ⟨last, carry (resolved before face written) start (resolved_empty before face written start empty) (.sort (.finish last))⟩

/-- Contract the marked roof nerve of the actual compiler continuation in
    every simplicial degree under the stated reached-emptiness condition. -/
def contractContinuation (target : (continuation before face written choices slots).finalPrefix.models.Obj) :=
  contractRaw (continuation before face written choices slots)
    (carryContinuation before face written choices slots start empty).2 target

end Continuation

end
end NatCubical.Glue.Sections.SignatureNativeResolvedEndpointInitiality
