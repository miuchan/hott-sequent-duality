import CubicalSignatureFormedMotiveReplay
import CubicalSignatureFormedBetaReplay
import CubicalSignatureFormedJKernelReplay

namespace NatCubical.Glue.Sections.SignatureFormedBasedSourceReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler (Binder)
open SignatureBasedSourceReindex (binderOf pointed)
open SignatureSurface (Synthesized)
open SignatureBasedJReplay (CheckedJWithOutput CheckedBetaWithOutput InputsWithOutput coreReadWithOutput)
open SignatureBasedSourceRecheck (TargetRecheck betaOfInputs recheckBeta recheckJ)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureFormedBetaReplay (checkedBeta_valueChart)
open SignatureFormedJKernelReplay (kernel_recheck)
open SignatureFormedMemberArgumentsReplay (output_chart)
open SignatureFormedMotiveReplay (motiveScope recheckInputs_of_children recheckInputs_of_children_exact)
open SignatureFormedValueReplay (CoreChart ValueChart)
open SignatureGeneratedComputations (ReadingWithOutput)
open SignatureLexicalRecheckAssembly (BasedRecursion ReadAgrees)
open SignatureLexicalTypeClosure (Value)
open SignatureMemberConversionReplay (ConversionReplay)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "HostAt" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter HostAt external
set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "Check" => coreReadWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "BetaAt" => CheckedBetaWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "JAt" => CheckedJWithOutput registry environment external full supplier Adapter output

/-- A reply at a proper child compares the whole actual core selected
by the same written term in the two reached lexical scopes. -/
abbrev ChildReplay {before after : State.{u} Value}
    (scope : ScopeMap ValueChart before after) (source : Raw) : Prop :=
  ReadAgrees (CoreChart scope.change) (Check before.context before.locals source) (Check after.context after.locals source)

variable (converts : ConversionReplay HostAt HostAt)
  {before after : State.{u} Value} (scope : ScopeMap ValueChart before after)
  {point motive method : Raw} {value : Value before.context}

set_option hygiene false in
local notation "Child" => ChildReplay (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output)
set_option hygiene false in
local notation "Motive" binder:arg => motiveScope HostAt external scope binder

include converts in
/-- Recheck the written beta from its three proper child replies. The
actual target line retains the full formed value chart. -/
theorem betaReplay_of_children (original : BetaAt before.locals point motive method value)
    (pointReplay : (Child) scope point)
    (motiveReplay : (Child) (Motive original.inputs.binder) motive)
    (methodReplay : (Child) scope method) :
    ∃ rechecked : TargetRecheck scope.change (.computation original),
      ValueChart scope.change value rechecked.reading.lexicalValue := by
  obtain ⟨inputs⟩ := recheckInputs_of_children converts original.inputs scope pointReplay motiveReplay methodReplay
  exact ⟨recheckBeta scope.change original inputs.target inputs.charts,
    checkedBeta_valueChart scope.change original (betaOfInputs inputs.target) inputs.charts⟩

include converts in
/-- The actual J recheck takes five proper child replies. The native
endpoint and proof conversions determine the whole based argument,
and the actual target kernel supplies the formed output chart. -/
theorem jReplay_of_children {endpoint proof : Raw} (original : JAt before.locals point motive method endpoint proof value)
    (pointReplay : (Child) scope point)
    (motiveReplay : (Child) (Motive original.inputs.binder) motive)
    (methodReplay : (Child) scope method)
    (endpointReplay : (Child) scope endpoint)
    (proofReplay : (Child) scope proof) :
    ∃ rechecked : TargetRecheck scope.change (.elimination original),
      ValueChart scope.change value rechecked.reading.lexicalValue := by
  obtain ⟨selected, startChart, binderExact, baseExact⟩ :=
    recheckInputs_of_children_exact converts original.inputs scope pointReplay motiveReplay methodReplay
  obtain ⟨reached, reachedRead, reachedChart⟩ := endpointReplay original.reached original.reachedRead
  obtain ⟨proofValue, proofRead, proofChart⟩ := proofReplay original.proofValue original.proofRead
  rcases selected with ⟨target, charts⟩
  rcases target with ⟨start, pointRead, binder, binderRead, type, motiveRead,
    methodValue, methodRead, judgement, body, branch, prepared⟩
  dsimp only at startChart binderExact baseExact
  subst binder
  obtain ⟨kernel, kernelRead, square⟩ := kernel_recheck HostAt HostAt converts scope.change
    startChart reachedChart proofChart original.inputs.binderRead binderRead
    original.inputs.motiveJudgement original.inputs.bodyExpr original.inputs.methodExpr judgement body branch original.kernelRead
  have hasBase := eq_of_heq baseExact
  let inputs : InputsWithOutput registry environment external full supplier Adapter output after.context after.locals
    point motive method :=
      ⟨start, pointRead, binderOf scope.change original.inputs.binder, binderRead, type, motiveRead,
        methodValue, methodRead, judgement, body, branch, prepared⟩
  have args : kernel.arguments.identity.thenMap charts.base.basedMap = scope.change.thenMap original.kernel.arguments.identity := by
    rw [hasBase]
    exact square
  let result := recheckJ scope.change original inputs charts reachedRead proofRead kernel kernelRead args
  refine ⟨result, ?_⟩
  change ValueChart scope.change value (.core kernel.output)
  have output := output_chart charts.base charts.motive_codes charts.motive_methods original.kernel kernel args
  exact Eq.mp (congrArg (fun old : Value before.context => ValueChart scope.change old (.core kernel.output))
    original.exactOutput) (.core output)

include converts in
/-- The formed syntax has the proper-child recursion needed by the
actual source elaborator, including both native based operations. -/
theorem basedRecursion :
    BasedRecursion registry environment external full supplier output ValueChart CoreChart := by
  constructor
  · intro point motive method endpoint proof replayPoint replayMotive replayMethod replayEndpoint replayProof
    intro before after scope selected
    cases selected with
    | elimination original =>
      exact jReplay_of_children converts scope original (replayPoint scope)
        (replayMotive (motiveScope HostAt external scope original.inputs.binder)) (replayMethod scope)
        (replayEndpoint scope) (replayProof scope)
  · intro point motive method replayPoint replayMotive replayMethod
    intro before after scope selected
    cases selected with
    | computation original =>
      exact betaReplay_of_children converts scope original (replayPoint scope)
        (replayMotive (motiveScope HostAt external scope original.inputs.binder)) (replayMethod scope)

end
end NatCubical.Glue.Sections.SignatureFormedBasedSourceReplay
