import CubicalSignatureNativeFullGuardedJBind
import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJTape

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativeGuardedLocalizedJReflexivity (jSource identitySource declared_checks)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint Head Result compile)
open SignatureNativeCodeSlotResolver (Choices resolver underResolvedEndpoint underResolvedEndpoint_complete)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeFullGuardedJReflexivity (rule resolution presentation)
open SignatureNativeFullGuardedJInstallation (names terminalFibres endpointSupport inputSupported)
open SignatureNativeFullGuardedJBind (formed bound bound_old originalSelection installedValue fresh fresh_reads)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixRestrictions (identity_motion)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base)

private abbrev rawJ := jSource (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof)
private abbrev source := identitySource (domain := domain) (first := first) (motive := motive) (method := method)
  (last := last) (proof := proof)

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

/-- Expose the installed compact identity to the ordinary decoded head
entry, keeping the actual original checker formation and bound chart. -/
def resolved : ResolvedEndpoint host site (source (domain := domain) (first := first) (motive := motive)
    (method := method) (last := last) (proof := proof) annotation) where
  result := (resolution earlier face).arity
  display := (presentation earlier face).endpoint
  motion := (presentation earlier face).motions
  rule := rule earlier face
  names := names earlier face
  fibres := terminalFibres earlier face
  supported := inputSupported earlier face
  matching := endpointSupport earlier face (inputSupported earlier face)
  formed := formed earlier written
  checked := .decode (declared_checks earlier written)
  bound := bound earlier face written
  argument := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := site.input) f.old⟩
  profile _ := rfl
  lexical := bound_old earlier face written

private def candidateAt (tag : RawTerm) : Option (ResolvedEndpoint host site
    (source (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) tag)) :=
  (SignatureNativeLocalizedJReflexivity.read earlier tag).map (resolved earlier face)

/-- The local query matches the original written identity at the current
site and runs the original annotation and J-result conversion check. -/
def query (raw : RawTerm) : Option (ResolvedEndpoint host site raw) := by
  classical
  exact match raw with
  | .memberIdentity tag left right =>
    if leftAt : left = rawJ (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) then
      if rightAt : right = rawJ (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) then
        leftAt.symm ▸ rightAt.symm ▸ candidateAt earlier face tag
      else none
    else none
  | _ => none

theorem query_replays : query earlier face
    (source (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) annotation) =
    some (resolved earlier face written) := by
  classical
  simp [query, source, identitySource, candidateAt, SignatureNativeLocalizedJReflexivity.read_replays earlier written]

abbrev rawSignature : RawSignature :=
  [.decode (source (domain := domain) (first := first) (motive := motive) (method := method)
    (last := last) (proof := proof) annotation), .typeUniverse]

abbrev compiledHead := Head.resolvedEndpoint (resolved earlier face written)

abbrev secondHead : Head host (compiledHead earlier face written).bound .typeUniverse := .universe

variable (choices : Choices B host) (slots : CodeSlots host site)

/-- The original raw compiler installs the resolved identity and then
compiles the next written declaration at its actual new lexical site. -/
def continuation : Result (resolver choices) site
    (rawSignature (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) (annotation := annotation)) :=
  let first := compiledHead earlier face written
  let next := secondHead earlier face written
  ⟨next.next, _, next.bound, .cons first (.cons next (.nil next.bound)),
    (underResolvedEndpoint (resolved earlier face written) slots).underUniverse⟩

theorem compiler_runs (ordinary : SignatureNativeCodeSlotResolver.represented choices slots
    (source (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) annotation) = none)
    (reads : choices.resolvedEndpoint slots
    (source (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) annotation) = some (resolved earlier face written)) :
    compile (resolver choices) site slots
    (rawSignature (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) (annotation := annotation)) = some (continuation earlier face written choices slots) := by
  let current := resolved earlier face written
  have accepted : (resolver choices).resolvedEndpoint slots
      (source (domain := domain) (first := first) (motive := motive) (method := method)
        (last := last) (proof := proof) annotation) = some current := reads
  let next := secondHead earlier face written
  let tail : Result (resolver choices) (Head.resolvedEndpoint current).bound [.typeUniverse] :=
    ⟨next.next, _, next.bound, .cons next (.nil next.bound), (underResolvedEndpoint current slots).underUniverse⟩
  have runs : compile (resolver choices) (Head.resolvedEndpoint current).bound
      ((resolver choices).advance slots (Head.resolvedEndpoint current)) [.typeUniverse] = some tail := rfl
  exact SignatureNativeRawTapeCompiler.compile_resolvedEndpoint_cons (resolver choices) slots ordinary accepted runs

theorem continuation_codes (covers : slots.Complete) : (continuation earlier face written choices slots).state.Complete :=
  CodeSlots.Complete.underUniverse (underResolvedEndpoint (resolved earlier face written) slots)
    (underResolvedEndpoint_complete (resolved earlier face written) slots covers)

/-- After continuing the written signature, the proof introduced by its
first declaration is still the original decoded value at slot one. -/
theorem continuation_lookup :
    RawTerm.elaborate host (continuation earlier face written choices slots).finalScope (.variable 1) =
      some (Value.weaken (baseProjection (scope := scope.bind (formed earlier written)) .universeType)
        (Value.boundVariable (TypeAt.here (formed earlier written)))) := rfl

/-- At the reached site, slot one still observes the actual compact
proof of the first installed model, including its entire lexical cube. -/
theorem continuation_proof_reads (X : (continuation earlier face written choices slots).finalPrefix.models.Obj) :
    (((continuation earlier face written choices slots).finalSite.chart X).thenMap
      (baseProjection (scope := scope.bind (formed earlier written)) .universeType)).thenMap
      (observeMember (fresh earlier written)) =
    (installedValue earlier face (originalSelection earlier face) X.old).thenMap
      (Russell.classifyTotal ((presentation earlier face).family X.old.old)).value :=
  (congrArg (fun map => map.thenMap (observeMember (fresh earlier written)))
    (SignatureNativePrefixUniverseSource.reads_old (bound earlier face written) X)).trans
    (fresh_reads earlier face written (originalSelection earlier face) X.old)

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJTape
