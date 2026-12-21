import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureExpandedInputReplay
import CubicalSignatureExpandedOutputReplay
import CubicalSignatureGuardPreparationReindex

namespace NatCubical.Glue.Sections.SignatureGuardedFreeReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation EdgeReplay)
open SignatureLocatedSourceReindex (DeclarationReplay OccurrenceReplay)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputSiteAllocationReindex (SiteAgreement)
open SignatureDeclarationInferenceReindex (GuardsReplay RequestReplay SiteReplay compileWithMethod_reindex)
open SignatureGuardPreparationReindex (LocalGuardsReplay guardsReplay_of_local)
open SignatureOutputGeneratedGuardDriver (MethodReader Reification AcceptedWithMethod prepareWithMethod_replay compileWithMethod)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)

universe m u v

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (agrees : ValueRelation.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Reached" scope:arg index:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current scope locations index

variable (oldRequests : ∀ (position : Index) (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ (position : Index) (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (oldProvides : ∀ (position : Index) (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ (position : Index) (located : Reached next position), (nextRequests position located).ProvidesInputs)
  (oldReifies : ∀ profiles : Profiles current old locations oldRequests, Reification current old locations oldRequests profiles)
  (nextReifies : ∀ profiles : Profiles current next locations nextRequests, Reification current next locations nextRequests profiles)
  (oldReaders : ∀ profiles : Profiles current old locations oldRequests, MethodReader.{m,u,v} current old locations oldRequests profiles)
  (nextReaders : ∀ profiles : Profiles current next locations nextRequests, MethodReader.{m,u,v} current next locations nextRequests profiles)

set_option hygiene false in
local notation "OldAccepted" => AcceptedWithMethod current old locations oldRequests oldProvides oldReifies oldReaders
set_option hygiene false in
local notation "NextAccepted" => AcceptedWithMethod current next locations nextRequests nextProvides nextReifies nextReaders
set_option hygiene false in
local notation "SourceSites" first:arg => sites current old locations oldRequests (first).profiles
set_option hygiene false in
local notation "TargetSites" shifted:arg => sites current next locations nextRequests (shifted).profiles
set_option hygiene false in
local notation "ProfilesReplay" first:arg shifted:arg => ∀ position,
  SiteReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
    ((first).profiles position) ((shifted).profiles position)
set_option hygiene false in
local notation "GuardLaws" first:arg => GuardsReplay current environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides oldReifies nextReifies oldReaders nextReaders first

variable {accepted : OldAccepted} {shifted : NextAccepted}
  (compared : ProfilesReplay accepted shifted)

include compared in
/-- Allocation is computed from the actual checked request at every
reached position. -/
theorem siteExact (position : Index) : SiteAgreement ((SourceSites accepted) position) ((TargetSites shifted) position) :=
  SiteReplay.allocation current environment external full supplier output agrees old next locations
    oldRequests nextRequests (compared position)

include compared in
set_option maxHeartbeats 600000 in
/-- Compare the literal steps recovered by both installed results.
The two native method preparations are identified by their returned
options, and native admission has a unique actual witness. -/
theorem admitted_steps_exact (guards : GuardLaws accepted) : accepted.installed.step = shifted.installed.step := by
  obtain ⟨prepared, sameAdditions⟩ := guards shifted.profiles compared
  have exactPreparation := Option.some.inj
    ((prepareWithMethod_replay current next locations nextRequests shifted.profiles (nextReaders shifted.profiles)
      (nextReifies shifted.profiles) prepared).symm.trans
    (prepareWithMethod_replay current next locations nextRequests shifted.profiles (nextReaders shifted.profiles)
      (nextReifies shifted.profiles) shifted.prepared))
  rw [exactPreparation] at sameAdditions
  exact SignatureInstalledBatchReindex.step_exact (SourceSites accepted) (TargetSites shifted)
    (siteExact current environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders compared)
    accepted.installed shifted.installed sameAdditions

set_option hygiene false in
local notation "Agreement" => siteExact current environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders compared
set_option hygiene false in
local notation "Points" => SignatureExpandedInputReplay.parameterMap current old next locations oldRequests nextRequests
  accepted.profiles shifted.profiles oldProvides nextProvides compared
set_option hygiene false in
local notation "ModelComparison" first:arg target:arg comparison:arg => SignatureInstalledBatchReindex.FreeComparison
  (SourceSites first) (TargetSites target)
  (siteExact current environment external full supplier output agrees old next locations oldRequests nextRequests
    oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders (accepted := first) (shifted := target) comparison)
  (first).installed (target).installed current.rows

variable (guards : GuardLaws accepted)
  (observes : ∀ position, OperandObservationReplay (environment := environment) (compared position).scope)

include observes in
set_option maxHeartbeats 650000 in
/-- The two installations use the same actual checked stage. The
input and output evidence compares their interpreted cubes. -/
theorem compare_installed_of_step (step : accepted.installed.step = shifted.installed.step)
    (outputs : SignatureInstalledBatchReindex.EvaluatedOutputs
      (SourceSites accepted) (TargetSites shifted) (Agreement) accepted.installed shifted.installed (Points)) :
    Nonempty (ModelComparison accepted shifted compared) := by
  have inputs := SignatureExpandedInputReplay.evaluatedInputs current old next locations oldRequests nextRequests
    accepted.profiles shifted.profiles oldProvides nextProvides compared observes
  have bijective := SignatureExpandedInputReplay.parameterMap_bijective current old next locations oldRequests nextRequests
    accepted.profiles shifted.profiles oldProvides nextProvides compared
  exact SignatureInstalledBatchReindex.compareFree (SourceSites accepted) (TargetSites shifted) (Agreement)
    accepted.installed shifted.installed (Points) step current.rows bijective inputs outputs

include guards observes in
/-- Both accepted installations are compared over the actual inherited
seed. The input evidence is derived from the reached lexical readings. -/
theorem compare_installed
    (outputs : SignatureInstalledBatchReindex.EvaluatedOutputs
      (SourceSites accepted) (TargetSites shifted) (Agreement) accepted.installed shifted.installed (Points)) :
    Nonempty (ModelComparison accepted shifted compared) := by
  have step := admitted_steps_exact current environment external full supplier output agrees old next locations oldRequests nextRequests
    oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders compared guards
  exact compare_installed_of_step current environment external full supplier output agrees old next locations oldRequests nextRequests
    oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders compared observes step outputs

set_option hygiene false in
local notation "NativeReads" first:arg target:arg comparison:arg => SignatureExpandedOutputReplay.NativeOutputs
  current environment external full supplier output agrees old next locations oldRequests nextRequests
  (first).profiles (target).profiles comparison

/-- The local hypotheses at the actual reused inputs and checked J or
beta outputs. The assigned cubes and their row maps are derived. -/
def ReadsReplay (accepted : OldAccepted) : Prop :=
  ∀ (shifted : NextAccepted) (compared : ProfilesReplay accepted shifted),
    (∀ position, OperandObservationReplay (environment := environment) (compared position).scope) ∧
    NativeReads accepted shifted compared

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output
set_option hygiene false in
local notation "TermLaws" => EdgeReplay registry environment environment external external full full
  supplier supplier output output agrees
set_option hygiene false in
local notation "OutputLaws" => OccurrenceReplay registry environment environment external external full full
  supplier supplier output output agrees

set_option maxHeartbeats 1400000 in
/-- Re-run the actual guarded compiler and compare the two installed
free models by inverse strict maps. Both canonical seed maps agree
under the comparison, including the actual generated witnesses. -/
theorem compileWithMethod_free_reindex (accepted : OldAccepted)
    (declarationLaws : DeclarationReplay Host Host agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current environment external full supplier output
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    (guards : GuardLaws accepted)
    (reads : ReadsReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders accepted)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
      environment.localCompiler.identity.converts code code) :
    ∃ (shifted : NextAccepted) (compared : ProfilesReplay accepted shifted),
      compileWithMethod current next locations nextRequests nextProvides nextReifies nextReaders = some shifted ∧
      Nonempty (ModelComparison accepted shifted compared) := by
  obtain ⟨shifted, installed, _, each⟩ := compileWithMethod_reindex current environment external full supplier output
    agrees old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders
    accepted declarationLaws termLaws outputLaws requestLaws initial guards reflexive
  let compared (position : Index) := Classical.choice (each position)
  obtain ⟨operands, native⟩ := reads shifted compared
  have computed := SignatureExpandedOutputReplay.evaluatedOutputs current environment external full supplier output agrees
    old next locations oldRequests nextRequests accepted.profiles shifted.profiles compared oldProvides nextProvides
    accepted.installed shifted.installed native (Points)
  exact ⟨shifted, compared, installed, compare_installed current environment external full supplier output agrees old next
    locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders compared guards operands computed⟩

set_option maxHeartbeats 800000 in
/-- Field reification and selected native upper reads suffice for the
free comparison. The compiler itself builds and checks the guard table. -/
theorem compileWithMethod_free_reindex_local (accepted : OldAccepted)
    (declarationLaws : DeclarationReplay Host Host agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current environment external full supplier output
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    (guards : LocalGuardsReplay current (agrees := agrees) old next locations oldRequests nextRequests oldProvides
      oldReifies nextReifies oldReaders nextReaders accepted)
    (reads : ReadsReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders accepted)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
      environment.localCompiler.identity.converts code code) :
    ∃ (shifted : NextAccepted) (compared : ProfilesReplay accepted shifted),
      compileWithMethod current next locations nextRequests nextProvides nextReifies nextReaders = some shifted ∧
      Nonempty (ModelComparison accepted shifted compared) :=
  compileWithMethod_free_reindex current environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldReaders nextReaders accepted declarationLaws
    termLaws outputLaws requestLaws initial
    (guardsReplay_of_local current old next locations oldRequests nextRequests oldProvides oldReifies nextReifies
      oldReaders nextReaders accepted guards) reads reflexive

end

end NatCubical.Glue.Sections.SignatureGuardedFreeReindex
