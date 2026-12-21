import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureInferredDomainPlanReindex
import CubicalSignatureSignedGuardReindex
import CubicalSignatureGuardAdditionsReindex
import CubicalSignatureGuardSpellingReindex
import CubicalSignatureMethodFamilyReplay
import CubicalSignatureLocatedReaderReplay

namespace NatCubical.Glue.Sections.SignatureGuardPreparationReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureGeneratedComputations (CompanionAddresses withCompanions)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay GuardsReplay)
open SignatureOutputSiteAllocationReindex (raw_eq address address_original address_companion beta_addresses_eq carriedAdditions)
open SignatureSignedGuardReindex (betaAddress expandedSites_agree signedCell_reindex)
open SignatureOutputGeneratedGuardDriver (MethodReader Reification PreparedWithMethod AcceptedWithMethod readMethods readMethods_exact
  prepareWithMethod prepareWithMethod_replay)
open SignatureOutputGeneratedGuardDriver.MethodReader.Replay (readMethods_replay_from_reads)
open SignatureInferredDomainGuards (Plan Reifies)
open SignatureInferredDomainPlanReindex (Fields joinedTable carryPlan requestPlanAcross requestPlanAcross_emit)
open SignatureAppendedDomainAssembly (DomainPlan companionPlans)

universe m u v w

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {agrees : ValueRelation.{u}}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" initial:arg position:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Place old position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Place next position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "FirstSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun position => (compared position).allocation
set_option hygiene false in
local notation "Destination" => address (FirstSites) (NextSites) (Agreement)
set_option hygiene false in
local notation "NextBeta" => betaAddress (FirstSites) (NextSites) (Agreement)

variable (oldReifies : Reification current old locations oldRequests original)
  (nextReifies : Reification current next locations nextRequests shifted)
  (oldReader : MethodReader.{m,u,v} current old locations oldRequests original)
  (nextReader : MethodReader.{m,u,w} current next locations nextRequests shifted)
  (prepared : PreparedWithMethod current old locations oldRequests original oldReader oldReifies)

set_option hygiene false in
local notation "SameTable" => congrArg (joinedTable (table := current.stage.table))
  (raw_eq (Token := Token) (FirstSites) (NextSites) (Agreement))
set_option hygiene false in
local notation "FirstPlans" => SignatureOutputGuardAssembly.domainPlans current.stage
  (fun position => (original position).1.val.1) (fun position => (original position).1.val.2)
  (fun position => oldRequests position (original position).1) (fun position => (original position).2) oldReifies prepared.plans

/-- Each actual retained field is compared at the reached prefix of the
parameter inference, after transporting the table its raw names use. -/
def DomainFields : Prop :=
  ∀ position, Fields (newReifies := nextReifies position) (compared position).data.trace
    (carryPlan (SameTable) (prepared.plans position))

variable (domainFields : DomainFields current old next locations oldRequests nextRequests original shifted compared
  oldReifies nextReifies oldReader prepared)

private def transportPlan {position : Index} {first final : (nextRequests position (shifted position).1).Checked}
    (same : first = final) (plan : Plan (nextReifies position) first.trace) : Plan (nextReifies position) final.trace :=
  same ▸ plan

private theorem transportPlan_emit {position : Index} {first final : (nextRequests position (shifted position).1).Checked}
    (same : first = final) (plan : Plan (nextReifies position) first.trace) (label : SortLabel) (degree : Nat) :
    HEq ((transportPlan current next locations nextRequests shifted nextReifies same plan).emit label degree .empty .empty)
      (plan.emit label degree .empty .empty) := by cases same; rfl

/-- The new plan is on the very trace selected by the compiler. -/
def targetPlans (position : Index) : Plan (nextReifies position) (shifted position).2.trace :=
  transportPlan current next locations nextRequests shifted nextReifies (compared position).selected
    (requestPlanAcross (compared position).data (SameTable) (prepared.plans position) (domainFields position))

set_option hygiene false in
local notation "TargetPlans" => targetPlans current old next locations oldRequests nextRequests original shifted compared
  oldReifies nextReifies oldReader prepared domainFields
set_option hygiene false in
local notation "TargetDomains" => SignatureOutputGuardAssembly.domainPlans current.stage
  (fun position => (shifted position).1.val.1) (fun position => (shifted position).1.val.2)
  (fun position => nextRequests position (shifted position).1) (fun position => (shifted position).2) nextReifies (TargetPlans)

theorem targetPlans_read : SignatureOutputGuardAssembly.inferPlans current.stage
    (fun position => (shifted position).1.val.1) (fun position => (shifted position).1.val.2)
    (fun position => nextRequests position (shifted position).1) (fun position => (shifted position).2) nextReifies = some (TargetPlans) :=
  SignatureOutputGuardAssembly.inferPlans_replay current.stage _ _ _ _ nextReifies (TargetPlans)

theorem targetPlans_emit (position : Index) (label : SortLabel) (degree : Nat) :
    HEq (((TargetDomains) position).emit label degree) (((FirstPlans) position).emit label degree) := by
  change HEq (((TargetPlans) position).emit label degree .empty .empty) ((prepared.plans position).emit label degree .empty .empty)
  exact (transportPlan_emit current next locations nextRequests shifted nextReifies (compared position).selected _ label degree).trans
    (requestPlanAcross_emit (compared position).data (SameTable) (prepared.plans position) (domainFields position) label degree)

/-- Both original and companion addresses emit their actual compared
domain plan. This also covers index fields that name inherited calls. -/
theorem expandedDomains_exact (position : CompanionAddresses (FirstSites)) :
    let destination := (Destination) position
    let firstSite := withCompanions (FirstSites) position
    let nextSite := withCompanions (NextSites) destination
    HEq ((companionPlans current.stage (FirstSites) (FirstPlans) position).emit firstSite.resultToken firstSite.degree)
      ((companionPlans current.stage (NextSites) (TargetDomains) destination).emit nextSite.resultToken nextSite.degree) := by
  have eqAt := expandedSites_agree (FirstSites) (NextSites) (Agreement) position
  have degreeAt : (withCompanions (FirstSites) position).degree = (withCompanions (NextSites) ((Destination) position)).degree := by
    change (withCompanions (FirstSites) position).source.degree (withCompanions (FirstSites) position).parameter.1 =
      (withCompanions (NextSites) ((Destination) position)).source.degree (withCompanions (NextSites) ((Destination) position)).parameter.1
    rw [eqAt.source, eqAt.parameterGrade]
  dsimp only
  rw [← eqAt.resultToken, ← degreeAt]
  cases position with
  | inl index =>
    rw (config := { transparency := .default }) [address_original (FirstSites) (NextSites) (Agreement) index]
    exact (targetPlans_emit current old next locations oldRequests nextRequests original shifted compared oldReifies nextReifies
      oldReader prepared domainFields index _ _).symm
  | inr beta =>
    rw (config := { transparency := .default }) [address_companion (FirstSites) (NextSites) (Agreement) beta]
    exact (targetPlans_emit current old next locations oldRequests nextRequests original shifted compared oldReifies nextReifies
      oldReader prepared domainFields beta.val _ _).symm

section Methods

set_option hygiene false in
local notation "FirstSpellings" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun position => (original position).1.val.1) (fun position => (original position).1.val.2)
  (fun position => oldRequests position (original position).1) (fun position => (original position).2)
set_option hygiene false in
local notation "NextSpellings" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun position => (shifted position).1.val.1) (fun position => (shifted position).1.val.2)
  (fun position => nextRequests position (shifted position).1) (fun position => (shifted position).2)

/-- Compare only the upper terms emitted by the actual selected method
reads. The translated derivations and their proof fields may vary. -/
def UpperReplay : Prop :=
  ∀ (position : BetaSites (FirstSites)) (witness : oldReader.Read position),
    oldReader.read position = some witness →
    ∃ newWitness : nextReader.Read ((NextBeta) position), nextReader.read ((NextBeta) position) = some newWitness ∧
      HEq (oldReader.symbolic position witness).term (nextReader.symbolic ((NextBeta) position) newWitness).term

/-- The raw reply laws for the public reader supply the selected upper
term used by preparation, with the original branch priority. -/
theorem upperReplay_of_raw (replay : SignatureLocatedReaderReplay.RawReplay oldReader nextReader (NextBeta)) :
    UpperReplay current old next locations oldRequests nextRequests original shifted compared oldReader nextReader :=
  replay.upper

variable (upper : UpperReplay current old next locations oldRequests nextRequests original shifted compared oldReader nextReader)

private theorem cast_surjective {A B : Type m} (same : A = B) : Function.Surjective (cast same) := by
  cases same
  exact fun point => ⟨point, rfl⟩

include upper prepared in
set_option maxHeartbeats 700000 in
theorem readMethods_reindex :
    ∃ chosen : ∀ position, nextReader.Read position,
      readMethods current next locations nextRequests shifted nextReader = some chosen ∧
      ∀ position : BetaSites (FirstSites),
        HEq (oldReader.symbolic position (prepared.methods position)).term
          (nextReader.symbolic ((NextBeta) position) (chosen ((NextBeta) position))).term := by
  have localAt (position : BetaSites (FirstSites)) := upper position (prepared.methods position) (prepared.method_exact position)
  have onto : Function.Surjective (NextBeta) := cast_surjective (beta_addresses_eq (FirstSites) (NextSites) (Agreement))
  have checks (position : BetaSites (NextSites)) : ∃ witness, nextReader.read position = some witness := by
    obtain ⟨prior, rfl⟩ := onto position
    obtain ⟨witness, found, _⟩ := localAt prior
    exact ⟨witness, found⟩
  let chosen (position : BetaSites (NextSites)) := Classical.choose (checks position)
  have actual (position : BetaSites (NextSites)) : nextReader.read position = some (chosen position) :=
    Classical.choose_spec (checks position)
  refine ⟨chosen, readMethods_replay_from_reads chosen actual, ?_⟩
  intro position
  obtain ⟨witness, checked, body⟩ := localAt position
  have exactWitness := Option.some.inj (checked.symm.trans (actual ((NextBeta) position)))
  exact exactWitness ▸ body

set_option maxHeartbeats 1000000 in
/-- The rerun of the actual preparation installs the same raw guard
data. Domain clauses come from the replayed retained fields, while
the native assembly regenerates the lower cell from its own spelling. -/
theorem prepare_reindex
    (domainFields : DomainFields current old next locations oldRequests nextRequests original shifted compared
      oldReifies nextReifies oldReader prepared)
    (upper : UpperReplay current old next locations oldRequests nextRequests original shifted compared oldReader nextReader) :
    ∃ after : PreparedWithMethod current next locations nextRequests shifted nextReader nextReifies,
      prepareWithMethod current next locations nextRequests shifted nextReader nextReifies = some after ∧
      carriedAdditions (FirstSites) (NextSites) (Agreement) current.stage prepared.additions = after.additions := by
  obtain ⟨methods, foundMethods, body⟩ := readMethods_reindex current old next locations oldRequests nextRequests
    original shifted compared oldReifies oldReader nextReader prepared upper
  let after : PreparedWithMethod current next locations nextRequests shifted nextReader nextReifies :=
    ⟨TargetPlans, targetPlans_read current old next locations oldRequests nextRequests original shifted compared oldReifies
      nextReifies oldReader prepared domainFields, methods, foundMethods⟩
  refine ⟨after, prepareWithMethod_replay current next locations nextRequests shifted nextReader nextReifies after, ?_⟩
  refine SignatureGuardAdditionsReindex.additions_reindex current.stage (FirstSites) (NextSites) (Agreement)
    (FirstPlans) (TargetDomains) (FirstSpellings) (NextSpellings) (fun position => oldReader.symbolic position (prepared.methods position))
    (fun position => nextReader.symbolic position (methods position)) ?_ ?_
  · exact expandedDomains_exact current old next locations oldRequests nextRequests original shifted compared oldReifies
      nextReifies oldReader prepared domainFields
  · intro position
    obtain ⟨names, tokens⟩ := SignatureGuardSpellingReindex.spellings_exact (Token := Token)
      current old next locations oldRequests nextRequests original shifted compared position
    exact signedCell_reindex current.stage (FirstSites) (NextSites) (Agreement) position
      ((FirstSpellings) position) ((NextSpellings) ((NextBeta) position))
      (oldReader.symbolic position (prepared.methods position)) (nextReader.symbolic ((NextBeta) position) (methods ((NextBeta) position)))
      names tokens (body position)

end Methods

section LocalLaws

variable (oldProvides : ∀ (position : Index) (located : Place old position), (oldRequests position located).ProvidesInputs)
  (oldReification : ∀ profiles : Profiles current old locations oldRequests, Reification current old locations oldRequests profiles)
  (nextReification : ∀ profiles : Profiles current next locations nextRequests, Reification current next locations nextRequests profiles)
  (oldReaders : ∀ profiles : Profiles current old locations oldRequests, MethodReader.{m,u,v} current old locations oldRequests profiles)
  (nextReaders : ∀ profiles : Profiles current next locations nextRequests, MethodReader.{m,u,v} current next locations nextRequests profiles)
  (accepted : AcceptedWithMethod current old locations oldRequests oldProvides oldReification oldReaders)

/-- Local replay at reached field and method queries suffices for the
whole guarded preparation. -/
def LocalGuardsReplay : Prop :=
  ∀ (profiles : Profiles current next locations nextRequests)
    (correspond : ∀ position, SiteReplay current environment external full supplier output agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (profiles position)),
    DomainFields current old next locations oldRequests nextRequests accepted.profiles profiles correspond
      (oldReification accepted.profiles) (nextReification profiles) (oldReaders accepted.profiles) accepted.prepared ∧
    UpperReplay current old next locations oldRequests nextRequests accepted.profiles profiles correspond
      (oldReaders accepted.profiles) (nextReaders profiles)

set_option maxHeartbeats 700000 in
theorem guardsReplay_of_local
    (laws : LocalGuardsReplay current (agrees := agrees) old next locations oldRequests nextRequests oldProvides
      oldReification nextReification oldReaders nextReaders accepted) :
    GuardsReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides oldReification nextReification oldReaders nextReaders accepted := by
  intro profiles correspond
  obtain ⟨domains, methods⟩ := laws profiles correspond
  obtain ⟨result, _, additions⟩ := prepare_reindex current old next locations oldRequests nextRequests
    accepted.profiles profiles correspond (oldReification accepted.profiles) (nextReification profiles)
    (oldReaders accepted.profiles) (nextReaders profiles) accepted.prepared domains methods
  exact ⟨result, additions⟩

end LocalLaws

end

end NatCubical.Glue.Sections.SignatureGuardPreparationReindex
