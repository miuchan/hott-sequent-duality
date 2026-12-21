import CubicalSignatureNativeRequestDriver
import CubicalSignatureNativeComputationSamples
import CubicalSignatureNativeParameterClassifier
import CubicalSignatureNativeResultCatalogue

namespace NatCubical.Glue.Sections.SignatureNativeRequestSources

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureCheckedComputationSources (Marks)
open SignatureConstructorObservation (Configuration)
open SignatureFormedNativeCallReplay (SamplesAlong)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located)
open SignatureNativeComputationSamples (Sample readSample readSample_replay)
open SignatureNativeParameterClassifier (Policy Covers)
open SignatureNativeResultCatalogue (Alternatives Realization catalog resolve_iff)
open SignatureNativeRequestDriver (Packet Reader inferAt inferAt_presence)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (initial : State.{m} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations

/-- Metadata at original computation marks. Native locations supply the context for result realizations. -/
structure SitePolicy where
  grade : Index → J.Obj × Nat
  operands : Index → Policy SortLabel VarLabel
  result : Index → SortLabel
  realizations : ∀ position (located : Place position),
    Alternatives sorts current.carrier located.val.2.binder.scope (result position)

variable (policy : SitePolicy (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations)
  (config : Configuration current.stage.compiled.headers.interleaved current.carrier)
  (labels : SignatureInferredParameters.Labels VarLabel)

private abbrev catalogue (position : Index) (located : Place position) :=
  catalog sorts current.carrier located.val.2.binder.scope (policy.result position)
    (policy.realizations position located)

/-- The request passes the actual sampled cube to the existing inference, along with classifiers
    generated from written origins and candidates generated from the one written result name. -/
def packet (position : Index) (located : Place position)
    (sample : Sample config located.val.1.context (policy.grade position)) :
    Packet current initial locations position located :=
  ⟨SignatureNativeParameterClassifier.request (policy.operands position) labels located.val.2
      sample.parameter sortEq (catalogue current initial locations policy position located),
    SignatureNativeParameterClassifier.request_provides (policy.operands position) labels located.val.2
      sample.parameter sortEq (catalogue current initial locations policy position located)⟩

def reader : Reader (environment := environment) (external := external) (full := full)
    (supplier := supplier) (output := output) current initial locations :=
  fun position located => (readSample config located.val.1.context (policy.grade position)).map
    (packet current initial locations policy config labels position located)

theorem reader_replay (position : Index) (located : Place position)
    (sample : Sample config located.val.1.context (policy.grade position)) :
    reader current initial locations policy config labels position located =
      some (packet current initial locations policy config labels position located sample) := by
  unfold reader
  rw [readSample_replay sample]
  rfl

/-- Forward availability of the written sample constructs the target request. Its actual
    parameter cube maps to the old sample, even when the target's result catalogue differs. -/
theorem reader_recheck (position : Index) (located : Place position)
    {Γ : SignatureIdentityCompiler.Context.{m}}
    (change : Map located.val.1.context Γ) (samples : SamplesAlong config change)
    (old : Sample config Γ (policy.grade position)) :
    ∃ value : Sample config located.val.1.context (policy.grade position),
      reader current initial locations policy config labels position located =
        some (packet current initial locations policy config labels position located value) ∧
      change.apply value.val = old.val := by
  obtain ⟨value, _, aligned⟩ := old.recheck change samples
  exact ⟨value, reader_replay current initial locations policy config labels position located value, aligned⟩

theorem packet_infers_iff (position : Index) (located : Place position)
    (sample : Sample config located.val.1.context (policy.grade position)) :
    (packet current initial locations policy config labels position located sample).request.infer.isSome ↔
      Covers environment sorts located.val.1 (policy.operands position) labels ∧
      ∃ (named : sorts.Reference (policy.result position))
        (realization : Realization current.carrier located.val.2.binder.scope named.val),
        realization ∈ policy.realizations position located named ∧
          environment.localCompiler.identity.converts located.val.2.motive.code realization.code := by
  let available := catalogue current initial locations policy position located
  let host := environment.localCompiler.identity
  let motive := located.val.2.motive.code
  exact (SignatureNativeParameterClassifier.request_iff (policy.operands position) labels located.val.2
    sample.parameter sortEq available).trans (and_congr Iff.rfl
      ((SignatureInferredResultSorts.resolve_iff host motive sortEq available).symm.trans
        (resolve_iff sorts current.carrier located.val.2.binder.scope (policy.result position)
          (policy.realizations position located) host motive sortEq)))

/-- The driver accepts exactly when the native locator, sample, retained operand reads and
    conversion of the result motive succeed at the same original address. -/
theorem inferAt_iff (position : Index) :
    (inferAt current initial locations (reader current initial locations policy config labels) position).isSome ↔
    ∃ located : Place position,
      (config.point located.val.1.context (policy.grade position).1 (policy.grade position).2).isSome ∧
      Covers environment sorts located.val.1 (policy.operands position) labels ∧
      ∃ (named : sorts.Reference (policy.result position))
        (realization : Realization current.carrier located.val.2.binder.scope named.val),
        realization ∈ policy.realizations position located named ∧
          environment.localCompiler.identity.converts located.val.2.motive.code realization.code := by
  rw [inferAt_presence]
  constructor
  · rintro ⟨located, chosen, ready, inferred⟩
    unfold reader at ready
    obtain ⟨sample, _, eq⟩ := Option.map_eq_some_iff.mp ready
    subst chosen
    exact ⟨located, Option.isSome_of_eq_some sample.property,
      (packet_infers_iff current initial locations policy config labels position located sample).mp inferred⟩
  · rintro ⟨located, available, covered⟩
    let sample : Sample config located.val.1.context (policy.grade position) :=
      ⟨_, (Option.some_get available).symm⟩
    exact ⟨located, packet current initial locations policy config labels position located sample,
      reader_replay current initial locations policy config labels position located sample,
      (packet_infers_iff current initial locations policy config labels position located sample).mpr covered⟩

end
end NatCubical.Glue.Sections.SignatureNativeRequestSources
