import CubicalSignatureAdmittedLocatorReplay
import CubicalSignatureFormedBasedSourceReplay

namespace NatCubical.Glue.Sections.SignatureAdmittedBasedReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler (Binder)
open SignatureSurface
open SignatureBasedJReplay (InputsWithOutput coreReadWithOutput)
open SignatureBasedSourceReindex (binderOf forgetMap)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureAdmittedLexicalReplay (BasedRecursion CoreReplay)
open SignatureAdmittedLocatorReplay (BinderReplay formedBinderReplay)
open SignatureFormedValueReplay (ValueChart CoreChart)
open SignatureFormedMotiveReplay (motiveScope)
open SignatureFormedBasedSourceReplay (jReplay_of_children betaReplay_of_children)
open SignatureMemberConversionReplay (ConversionReplay)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (condition : MapCondition.{u})

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "HostAt" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter HostAt external
set_option hygiene false in
local notation "Check" => coreReadWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "Scope" => ReachedScope ValueChart condition

/-- Admit the canonical motive square for the point actually read at
the two reached lexical states. -/
def MotiveSupport : Prop :=
  ∀ {old next : State.{u} Value} (scope : Scope old next)
    {point : Raw} {first : Synthesized old.context} {shifted : Synthesized next.context}
    {binder : Binder old.context},
    Check old.context old.locals point = some first →
    Check next.context next.locals point = some shifted →
    CoreChart scope.change first shifted → Binding.fromPoint first = some binder →
    condition (forgetMap scope.change binder).value

variable (converts : ConversionReplay HostAt HostAt)

variable (support : MotiveSupport registry environment external full supplier output condition)

include support in
/-- The locator opens the very same admitted binder as the recursive
elaborator. -/
theorem binderReplay :
    BinderReplay registry environment external full supplier output ValueChart condition CoreChart :=
  formedBinderReplay registry environment external full supplier output condition support

private def reachedMotive {old next : State.{u} Value} (scope : Scope old next)
    {point motive method : Raw}
    (inputs : InputsWithOutput registry environment external full supplier Adapter output
      old.context old.locals point motive method)
    (replayPoint : CoreReplay registry environment external full supplier output ValueChart CoreChart condition point) :
    Scope (old.based Adapter inputs.binder) (next.based Adapter (binderOf scope.change inputs.binder)) := by
  refine ⟨motiveScope HostAt external scope.scope inputs.binder, ?_⟩
  obtain ⟨shifted, found, chart⟩ := replayPoint scope inputs.start inputs.pointRead
  exact support scope inputs.pointRead found chart inputs.binderRead

include converts support in
/-- Both native based rules use proper child replies. The selected
point admits the opened motive context before the motive is rechecked. -/
theorem basedRecursion :
    BasedRecursion registry environment external full supplier output ValueChart CoreChart condition := by
  constructor
  · intro point motive method endpoint proof replayPoint replayMotive replayMethod replayEndpoint replayProof
    intro old next scope selected
    cases selected with
    | elimination original =>
      let opened := reachedMotive registry environment external full supplier output condition support scope original.inputs replayPoint
      exact jReplay_of_children converts scope.scope original
        (replayPoint scope) (replayMotive opened) (replayMethod scope) (replayEndpoint scope) (replayProof scope)
  · intro point motive method replayPoint replayMotive replayMethod
    intro old next scope selected
    cases selected with
    | computation original =>
      let opened := reachedMotive registry environment external full supplier output condition support scope original.inputs replayPoint
      exact betaReplay_of_children converts scope.scope original
        (replayPoint scope) (replayMotive opened) (replayMethod scope)

end
end NatCubical.Glue.Sections.SignatureAdmittedBasedReplay
