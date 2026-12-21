import CubicalSignatureLocatedSourceReindex
import CubicalSignatureOutputDeclarationAppend
import CubicalSignatureOutputRequestReindex
import CubicalSignatureOutputSiteAllocationReindex
import CubicalSignatureOutputGeneratedGuardDriver
import CubicalSignatureInstalledBatchReindex

namespace NatCubical.Glue.Sections.SignatureDeclarationInferenceReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation EdgeReplay)
open SignatureLocatedSourceReindex (DeclarationReplay OccurrenceReplay locateComputation_reindex)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay Inferred Profiles inferAt inferAt_replay inferAll inferAll_replay)
open SignatureOutputInferredSites (Request)
open SignatureOutputSiteAllocationReindex (SiteAgreement checkedAllocation checked_eq carriedAdditions evidence)
open SignatureOutputGeneratedGuardDriver (MethodReader Reification PreparedWithMethod AcceptedWithMethod
  expandedRuntime compileWithMethod compileWithMethod_replay)
open SignatureGeneratedComputations (withCompanionOutputReadings)

universe m u v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (oldEnvironment nextEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (oldExternal nextExternal : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (oldSupplier : SignatureCompleteTerms.Supplier registry oldEnvironment Value)
  (nextSupplier : SignatureCompleteTerms.Supplier registry nextEnvironment Value)
  (oldOutput : SignatureCompleteTerms.OutputReader oldEnvironment Value)
  (nextOutput : SignatureCompleteTerms.OutputReader nextEnvironment Value)
  (agrees : ValueRelation.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "OldLocated" i:arg => Located (environment := oldEnvironment) (external := oldExternal) (full := full)
  (supplier := oldSupplier) (output := oldOutput) current old locations i
set_option hygiene false in
local notation "NextLocated" i:arg => Located (environment := nextEnvironment) (external := nextExternal) (full := full)
  (supplier := nextSupplier) (output := nextOutput) current next locations i
set_option hygiene false in
local notation "OldHost" => fullHostWithOutput registry oldEnvironment oldExternal full oldSupplier oldOutput
set_option hygiene false in
local notation "NextHost" => fullHostWithOutput registry nextEnvironment nextExternal full nextSupplier nextOutput
set_option hygiene false in
local notation "Edges" => EdgeReplay registry oldEnvironment nextEnvironment oldExternal nextExternal full full
  oldSupplier nextSupplier oldOutput nextOutput agrees
set_option hygiene false in
local notation "Outputs" => OccurrenceReplay registry oldEnvironment nextEnvironment oldExternal nextExternal full full
  oldSupplier nextSupplier oldOutput nextOutput agrees

variable (declarations : DeclarationReplay OldHost NextHost agrees) (edges : Edges) (outputs : Outputs)
  (scope : ScopeMap agrees old next)

include declarations edges outputs scope in
/-- The exact declaration driver re-runs its locator at the same index.
The new certificate retains the pulled-back context of the checked
occurrence and its actual native output. -/
theorem locateAt_reindex (position : Index) (found : OldLocated position) :
    ∃ (shifted : NextLocated position),
      locateAt current next locations position = some shifted ∧
      ∃ comparison : ScopeMap agrees found.val.1 shifted.val.1,
        agrees comparison.change found.val.2.lexicalValue shifted.val.2.lexicalValue := by
  obtain ⟨shifted, reading, located, compared⟩ := locateComputation_reindex registry oldEnvironment nextEnvironment
    oldExternal nextExternal full full oldSupplier nextSupplier oldOutput nextOutput agrees declarations edges outputs scope
    (locations position).declaration (locations position).position found.property
  let exactSite : NextLocated position := ⟨⟨shifted, reading⟩, located⟩
  exact ⟨exactSite, locateAt_replay current next locations exactSite, compared⟩

section Requests

set_option hygiene false in
local notation "Reindexed" i:arg => Located (environment := oldEnvironment) (external := oldExternal) (full := full)
  (supplier := oldSupplier) (output := oldOutput) current next locations i
set_option hygiene false in
local notation "TermLaws" => EdgeReplay registry oldEnvironment oldEnvironment oldExternal oldExternal full full
  oldSupplier oldSupplier oldOutput oldOutput agrees
set_option hygiene false in
local notation "OutputLaws" => OccurrenceReplay registry oldEnvironment oldEnvironment oldExternal oldExternal full full
  oldSupplier oldSupplier oldOutput oldOutput agrees

variable (oldRequests : ∀ (position : Index) (located : OldLocated position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ (position : Index) (located : Reindexed position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)

set_option hygiene false in
local notation "Original" i:arg => Inferred current old locations oldRequests i
set_option hygiene false in
local notation "Shifted" i:arg => Inferred current next locations nextRequests i

/-- Attach the local replay data to the precise occurrence returned
by each run of the locator. -/
def RequestReplay : Prop :=
  ∀ (position : Index) (original : Original position) (shifted : Reindexed position)
    (comparison : ScopeMap agrees original.1.val.1 shifted.val.1),
    agrees comparison.change original.1.val.2.lexicalValue shifted.val.2.lexicalValue →
      ∃ binderChange : Map shifted.val.2.binder.scope original.1.val.2.binder.scope,
        Nonempty (Request.Pullback (oldRequests position original.1) (nextRequests position shifted)
          original.2 comparison.change binderChange)

structure SiteReplay {position : Index} (original : Original position) (shifted : Shifted position) where
  scope : ScopeMap agrees original.1.val.1 shifted.1.val.1
  output : agrees scope.change original.1.val.2.lexicalValue shifted.1.val.2.lexicalValue
  binder : Map shifted.1.val.2.binder.scope original.1.val.2.binder.scope
  data : Request.Pullback (oldRequests position original.1) (nextRequests position shifted.1)
    original.2 scope.change binder
  selected : data.checked = shifted.2

theorem SiteReplay.allocation {position : Index} {original : Original position} {shifted : Shifted position}
    (replayed : SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests original shifted) : SiteAgreement original.2.site shifted.2.site := by
  rw [← replayed.selected]
  exact ⟨rfl, replayed.data.grade.symm, replayed.data.token_exact.symm,
    replayed.data.sort_exact.symm, replayed.data.parameters_exact.symm⟩

set_option maxHeartbeats 500000 in
/-- The exact driver re-runs both inference tests on the located
occurrence. It retains the checked request, including its emitted head. -/
theorem inferAt_reindex (declarationLaws : DeclarationReplay OldHost OldHost agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current oldEnvironment oldExternal full oldSupplier oldOutput
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    (position : Index) (original : Original position) :
    ∃ (shifted : Shifted position), inferAt current next locations nextRequests position = some shifted ∧
      Nonempty (SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
        old next locations oldRequests nextRequests original shifted) := by
  obtain ⟨located, _, comparison, reads⟩ := locateAt_reindex current oldEnvironment oldEnvironment oldExternal
    oldExternal full oldSupplier oldSupplier oldOutput oldOutput agrees old next locations
    declarationLaws termLaws outputLaws initial position original.1
  obtain ⟨binder, ⟨data⟩⟩ := requestLaws position original located comparison reads
  let shifted : Shifted position := ⟨located, data.checked⟩
  exact ⟨shifted, inferAt_replay current next locations nextRequests shifted,
    ⟨⟨comparison, reads, binder, data, rfl⟩⟩⟩

set_option maxHeartbeats 500000 in
/-- Re-run the actual indexed inference family. The comparison keeps
each reached state and that site's request replay. -/
theorem inferAll_reindex (declarationLaws : DeclarationReplay OldHost OldHost agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current oldEnvironment oldExternal full oldSupplier oldOutput
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    (original : Profiles current old locations oldRequests) :
    ∃ (shifted : Profiles current next locations nextRequests), inferAll current next locations nextRequests = some shifted ∧
      ∀ position, Nonempty (SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
        old next locations oldRequests nextRequests (original position) (shifted position)) := by
  have moves (position : Index) := inferAt_reindex current oldEnvironment oldExternal full oldSupplier oldOutput
    agrees old next locations oldRequests nextRequests declarationLaws termLaws outputLaws requestLaws initial position (original position)
  let shifted (position : Index) := Classical.choose (moves position)
  exact ⟨shifted, inferAll_replay current next locations nextRequests shifted (fun position => (Classical.choose_spec (moves position)).1),
    fun position => (Classical.choose_spec (moves position)).2⟩

set_option maxHeartbeats 650000 in
/-- The declaration and inference gates of the output-aware driver
both run again. The new family allocates the very same checked
operations, including the reflexive companions. -/
theorem declaration_and_inference_reindex (declarationLaws : DeclarationReplay OldHost OldHost agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current oldEnvironment oldExternal full oldSupplier oldOutput
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    {previous : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals old.context}
    (declared : SignatureCompleteSignature.elaborate (OldHost) old.context old.locals written = some previous)
    (original : Profiles current old locations oldRequests) :
    ∃ (telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context)
      (shifted : Profiles current next locations nextRequests),
      SignatureCompleteSignature.elaborate (OldHost) next.context next.locals written = some telescope ∧
      inferAll current next locations nextRequests = some shifted ∧
      checkedAllocation (Token := Token) (fun position => (original position).2.site) =
        checkedAllocation (Token := Token) (fun position => (shifted position).2.site) ∧
      ∀ position, Nonempty (SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
        old next locations oldRequests nextRequests (original position) (shifted position)) := by
  obtain ⟨telescope, checked, _⟩ := SignatureLocatedSourceReindex.elaborate_reindex OldHost OldHost agrees
    declarationLaws initial declared
  obtain ⟨shifted, inferred, each⟩ := inferAll_reindex current oldEnvironment oldExternal full oldSupplier oldOutput
    agrees old next locations oldRequests nextRequests declarationLaws termLaws outputLaws requestLaws initial original
  have same (position : Index) : SiteAgreement ((original position).2.site) ((shifted position).2.site) := by
    obtain ⟨replayed⟩ := each position
    exact SiteReplay.allocation current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests replayed
  exact ⟨telescope, shifted, checked, inferred, checked_eq _ _ same, each⟩

section GuardedCompiler

set_option hygiene false in
local notation "OldProfiles" => Profiles current old locations oldRequests
set_option hygiene false in
local notation "NextProfiles" => Profiles current next locations nextRequests
set_option hygiene false in
local notation "Sites" profiles:arg => (fun position => (profiles position).2.site)

variable (oldProvides : ∀ (position : Index) (located : OldLocated position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ (position : Index) (located : Reindexed position), (nextRequests position located).ProvidesInputs)
  (oldReifies : ∀ profiles : OldProfiles, Reification current old locations oldRequests profiles)
  (nextReifies : ∀ profiles : NextProfiles, Reification current next locations nextRequests profiles)
  (oldReaders : ∀ profiles : OldProfiles, MethodReader.{m,u,v} current old locations oldRequests profiles)
  (nextReaders : ∀ profiles : NextProfiles, MethodReader.{m,u,v} current next locations nextRequests profiles)

set_option hygiene false in
local notation "OldAccepted" => AcceptedWithMethod current old locations oldRequests oldProvides oldReifies oldReaders
set_option hygiene false in
local notation "NextAccepted" => AcceptedWithMethod current next locations nextRequests nextProvides nextReifies nextReaders
set_option hygiene false in
local notation "NextCompile" => compileWithMethod current next locations nextRequests nextProvides nextReifies nextReaders

variable (accepted : OldAccepted)

/-- Compare the guard data at the actual inferred profiles. -/
def GuardsAt (shifted : NextProfiles)
    (compared : ∀ position, SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (shifted position)) : Prop :=
    ∃ prepared : PreparedWithMethod current next locations nextRequests shifted (nextReaders shifted) (nextReifies shifted),
      carriedAdditions (Sites accepted.profiles) (Sites shifted)
          (fun position => SiteReplay.allocation current oldEnvironment oldExternal full oldSupplier oldOutput agrees
            old next locations oldRequests nextRequests (compared position)) current.stage
          accepted.prepared.additions = prepared.additions

/-- Uniform guard comparison for the unrestricted compiler. -/
def GuardsReplay : Prop :=
  ∀ (shifted : NextProfiles)
    (compared : ∀ position, SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (shifted position)),
    GuardsAt current oldEnvironment oldExternal full oldSupplier oldOutput agrees old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldReaders nextReaders accepted shifted compared

set_option maxHeartbeats 1200000 in
/-- Continue the actual compiler gates from an exact target declaration
and inference family, retaining that family in the installation. -/
theorem compileWithMethod_reindexed_inference_at
    (telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context)
    (profiles : NextProfiles)
    (declared : SignatureCompleteSignature.elaborate (OldHost) next.context next.locals written = some telescope)
    (inferred : inferAll current next locations nextRequests = some profiles)
    (compared : ∀ position, SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (profiles position))
    (guards : GuardsAt current oldEnvironment oldExternal full oldSupplier oldOutput agrees old next locations
      oldRequests nextRequests oldProvides oldReifies nextReifies oldReaders nextReaders accepted profiles compared)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
      oldEnvironment.localCompiler.identity.converts code code) :
    ∃ (shifted : NextAccepted), (NextCompile) = some shifted ∧
      shifted.profiles = profiles ∧ accepted.installed.step = shifted.installed.step := by
  obtain ⟨prepared, sameGuards⟩ := guards
  let same (position : Index) : SiteAgreement ((accepted.profiles position).2.site) ((profiles position).2.site) :=
    SiteReplay.allocation current oldEnvironment oldExternal full oldSupplier oldOutput agrees old next locations
      oldRequests nextRequests (compared position)
  let transferred := evidence (Sites accepted.profiles) (Sites profiles) same current.stage accepted.prepared.additions
    prepared.additions sameGuards accepted.installed.evidence
  let selected := withCompanionOutputReadings (Sites profiles) (fun position => (profiles position).1.val.1.locals)
    (fun position => (profiles position).1.val.2) (fun _ code => reflexive code) (fun _ _ => rfl)
  let result : NextAccepted := ⟨telescope, declared, profiles, inferred, prepared, ⟨transferred, selected⟩⟩
  refine ⟨result, compileWithMethod_replay current next locations nextRequests nextProvides nextReifies nextReaders result, rfl, ?_⟩
  exact SignatureInstalledBatchReindex.step_exact (Sites accepted.profiles) (Sites profiles) same
    accepted.installed result.installed sameGuards

theorem compileWithMethod_reindexed_inference
    (telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context)
    (profiles : NextProfiles)
    (declared : SignatureCompleteSignature.elaborate (OldHost) next.context next.locals written = some telescope)
    (inferred : inferAll current next locations nextRequests = some profiles)
    (compared : ∀ position, SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (profiles position))
    (guards : GuardsReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees old next locations
      oldRequests nextRequests oldProvides oldReifies nextReifies oldReaders nextReaders accepted)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
      oldEnvironment.localCompiler.identity.converts code code) :
    ∃ (shifted : NextAccepted), (NextCompile) = some shifted ∧
      shifted.profiles = profiles ∧ shifted.installed.step.next = accepted.installed.step.next := by
  obtain ⟨shifted, compiled, selected, step⟩ := compileWithMethod_reindexed_inference_at current oldEnvironment oldExternal
    full oldSupplier oldOutput agrees old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies
    oldReaders nextReaders accepted telescope profiles declared inferred compared (guards profiles compared) reflexive
  exact ⟨shifted, compiled, selected, congrArg (fun installed => installed.next) step.symm⟩

set_option maxHeartbeats 1200000 in
/-- Re-run the guarded compiler over the new actual scopes. Equal
emitted guard data gives the same admitted stage. The reading bundle
and the installed runtime are taken from the new inference. -/
theorem compileWithMethod_reindex (declarationLaws : DeclarationReplay OldHost OldHost agrees) (termLaws : TermLaws)
    (outputLaws : OutputLaws) (requestLaws : RequestReplay current oldEnvironment oldExternal full oldSupplier oldOutput
      agrees old next locations oldRequests nextRequests) (initial : ScopeMap agrees old next)
    (guards : GuardsReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees old next locations
      oldRequests nextRequests oldProvides oldReifies nextReifies oldReaders nextReaders accepted)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
      oldEnvironment.localCompiler.identity.converts code code) :
    ∃ (shifted : NextAccepted), (NextCompile) = some shifted ∧
      shifted.installed.step.next = accepted.installed.step.next ∧
      ∀ position, Nonempty (SiteReplay current oldEnvironment oldExternal full oldSupplier oldOutput agrees
        old next locations oldRequests nextRequests (accepted.profiles position) (shifted.profiles position)) := by
  obtain ⟨telescope, profiles, declared, inferred, _, each⟩ := declaration_and_inference_reindex current oldEnvironment
    oldExternal full oldSupplier oldOutput agrees old next locations oldRequests nextRequests declarationLaws
    termLaws outputLaws requestLaws initial accepted.declared accepted.profiles
  obtain ⟨shifted, compiled, exactProfiles, stage⟩ := compileWithMethod_reindexed_inference current oldEnvironment oldExternal
    full oldSupplier oldOutput agrees old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies
    oldReaders nextReaders accepted telescope profiles declared inferred (fun position => Classical.choice (each position)) guards reflexive
  exact ⟨shifted, compiled, stage, fun position => (congrFun exactProfiles position).symm ▸ each position⟩

end GuardedCompiler

end Requests

end NatCubical.Glue.Sections.SignatureDeclarationInferenceReindex
