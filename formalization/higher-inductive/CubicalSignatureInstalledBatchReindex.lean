import CubicalSignatureOutputComputationAppend
import CubicalSignatureOutputSiteAllocationReindex
import CubicalSignatureBatchReplayComparison

namespace NatCubical.Glue.Sections.SignatureInstalledBatchReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureOutputComputationAppend (Runtime Installed)
open SignatureOutputSiteAllocationReindex (SiteAgreement address addresses_eq carriedAdditions request_eq_of_additions)
open SignatureComputedBatches (Batch)
open SignatureBatchReplayComparison (Alignment Comparison)
open SignatureLexicalTypeClosure (Value)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {X : Diagram.{m,m,m} J}

private theorem cast_bijective {A B : Type m} (same : A = B) :
    Function.Injective (cast same) ∧ Function.Surjective (cast same) := by
  cases same
  exact ⟨fun _ _ equal => equal, fun point => ⟨point, rfl⟩⟩

section Stages

/-- The native request has a unique admission witness, so equality of
the requests identifies their actual append steps. -/
theorem step_eq_of_request_eq {first next : AdaptiveSequential.Step earlier}
    (same : first.request = next.request) : first = next := by
  rcases first with ⟨request, oldEvidence⟩
  rcases next with ⟨next, newEvidence⟩
  dsimp only at same
  subst next
  have evidence := Option.some.inj ((request.admit_replay oldEvidence).symm.trans (request.admit_replay newEvidence))
  cases evidence
  rfl

variable {first next : AdaptiveSequential.Step earlier} (same : first = next)
  (batch : Batch next.next.compiled X)

/-- Retype an actual installed batch along equality of the admitted
steps, retaining the original row witnesses and choices. -/
def carry := cast (congrArg (fun step : AdaptiveSequential.Step earlier => Batch step.next.compiled X) same.symm) batch

theorem carry_site_type : (carry same batch).Site = batch.Site := by cases same; rfl

def carrySite (site : batch.Site) : (carry same batch).Site :=
  cast (carry_site_type same batch).symm site

theorem carry_parameter_type (site : batch.Site) :
    (carry same batch).Parameter (carrySite same batch site) = batch.Parameter site := by cases same; rfl

def carryParameter (site : batch.Site) (point : batch.Parameter site) :
    (carry same batch).Parameter (carrySite same batch site) :=
  cast (carry_parameter_type same batch site).symm point

theorem carry_operation (site : batch.Site) :
    HEq ((carry same batch).operation (carrySite same batch site)) (batch.operation site) := by cases same; rfl

theorem carry_inputs (site : batch.Site) (point : batch.Parameter site) :
    HEq ((carry same batch).inputs (carrySite same batch site) (carryParameter same batch site point))
      (batch.inputs site point) := by cases same; rfl

theorem carry_value (site : batch.Site) (point : batch.Parameter site) :
    HEq ((carry same batch).value (carrySite same batch site) (carryParameter same batch site point))
      (batch.value site point) := by cases same; rfl

/-- The model built after transport is the same model obtained by
completing the actual installed seed at its original type. -/
theorem carry_free_rows (seed : earlier.Rows X) :
    HEq (first.next.compiled.freeRows ((carry same batch).adjoin (first.seedRows seed)))
      (next.next.compiled.freeRows (batch.adjoin (next.seedRows seed))) := by cases same; rfl

theorem carry_unit (seed : earlier.Rows X) :
    HEq (first.next.compiled.unit ((carry same batch).adjoin (first.seedRows seed)))
      (next.next.compiled.unit (batch.adjoin (next.seedRows seed))) := by cases same; rfl

end Stages

section Installed

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {output : SignatureCompleteTerms.OutputReader environment Value}
  (firstSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (agrees : ∀ index, SiteAgreement (firstSites index) (nextSites index))
  {firstRuntime : Runtime environment external full supplier adapter output (withCompanions firstSites) X}
  {nextRuntime : Runtime environment external full supplier adapter output (withCompanions nextSites) X}
  {firstAdditions : Additions (J := J) earlier.table (Allocated.table (Token := Token) (withCompanions firstSites))}
  {nextAdditions : Additions (J := J) earlier.table (Allocated.table (Token := Token) (withCompanions nextSites))}
  (first : Installed firstRuntime firstAdditions) (next : Installed nextRuntime nextAdditions)

set_option hygiene false in
local notation "Destination" => address firstSites nextSites agrees

theorem step_exact (guards : carriedAdditions firstSites nextSites agrees earlier firstAdditions = nextAdditions) :
    first.step = next.step :=
  step_eq_of_request_eq (request_eq_of_additions firstSites nextSites agrees earlier firstAdditions nextAdditions guards)

abbrev Parameters := ∀ site : CompanionAddresses firstSites, firstRuntime.Parameter site → nextRuntime.Parameter ((Destination) site)

variable (points : Parameters firstSites nextSites agrees (firstRuntime := firstRuntime) (nextRuntime := nextRuntime))

def EvaluatedInputs : Prop :=
  ∀ (site : CompanionAddresses firstSites) (point : firstRuntime.Parameter site),
    HEq (firstRuntime.inputs site point) (nextRuntime.inputs ((Destination) site) (points site point))

/-- Compare the actual selected native computations after applying their
respective interpretations into the named sort. -/
def EvaluatedOutputs : Prop :=
  ∀ (site : CompanionAddresses firstSites) (point : firstRuntime.Parameter site),
    HEq ((first.selected site).evaluate (firstRuntime.interpretation site (first.selected site)) (firstRuntime.point site point))
      ((next.selected ((Destination) site)).evaluate (nextRuntime.interpretation ((Destination) site) (next.selected ((Destination) site)))
        (nextRuntime.point ((Destination) site) (points site point)))

theorem operation_exact (site : CompanionAddresses firstSites) :
    HEq (first.batch.operation site) (next.batch.operation ((Destination) site)) := by
  change HEq (Allocated.appendedOp (withCompanions firstSites) earlier.compiled.headers site)
    (Allocated.appendedOp (withCompanions nextSites) earlier.compiled.headers ((Destination) site))
  exact (cast_heq _ _).symm.trans (heq_of_eq
    (SignatureOutputSiteAllocationReindex.appendedOp_exact firstSites nextSites agrees earlier.compiled.headers site))

private theorem arity_transport {old new : Arity J} (same : old = new) (tuple : old.scope.Env X) :
    HEq (same ▸ tuple : new.scope.Env X) tuple := by cases same; rfl

theorem inputs_exact (inputs : EvaluatedInputs firstSites nextSites agrees points)
    (site : CompanionAddresses firstSites) (point : firstRuntime.Parameter site) :
    HEq (first.batch.inputs site point) (next.batch.inputs ((Destination) site) (points site point)) :=
  (arity_transport (congrArg Head.inputs (first.placement.profile site).symm) _).trans
    ((inputs site point).trans
      (arity_transport (congrArg Head.inputs (next.placement.profile ((Destination) site)).symm) _).symm)

theorem value_exact (outputs : EvaluatedOutputs firstSites nextSites agrees first next points)
    (site : CompanionAddresses firstSites) (point : firstRuntime.Parameter site) :
    HEq (first.batch.value site point) (next.batch.value ((Destination) site) (points site point)) :=
  (cast_heq _ _).trans ((outputs site point).trans (cast_heq _ _).symm)

variable (same : first.step = next.step)

set_option maxHeartbeats 650000 in
/-- Derived from actual placement and evaluation. The alignment uses
the corresponding original or companion address and the given map on
the runtime's parameters. -/
def alignment (bijective : ∀ site, Function.Injective (points site) ∧ Function.Surjective (points site))
    (inputs : EvaluatedInputs firstSites nextSites agrees points)
    (outputs : EvaluatedOutputs firstSites nextSites agrees first next points) :
    Alignment first.batch (carry same next.batch) := by
  let atSite (site : CompanionAddresses firstSites) := carrySite same next.batch ((Destination) site)
  have addressMoves := cast_bijective (addresses_eq firstSites nextSites agrees)
  have carriedSites := cast_bijective (carry_site_type same next.batch).symm
  refine ⟨atSite, ⟨carriedSites.1.comp addressMoves.1, carriedSites.2.comp addressMoves.2⟩,
    fun site point => carryParameter same next.batch ((Destination) site) (points site point), ?_, ?_, ?_, ?_⟩
  · intro site
    have carried := cast_bijective (carry_parameter_type same next.batch ((Destination) site)).symm
    exact ⟨carried.1.comp (bijective site).1, carried.2.comp (bijective site).2⟩
  · intro site
    exact eq_of_heq ((operation_exact firstSites nextSites agrees first next site).trans
      (carry_operation same next.batch ((Destination) site)).symm)
  · intro site point
    exact (inputs_exact firstSites nextSites agrees first next points inputs site point).trans
      (carry_inputs same next.batch ((Destination) site) (points site point)).symm
  · intro site point
    exact (value_exact firstSites nextSites agrees first next points outputs site point).trans
      (carry_value same next.batch ((Destination) site) (points site point)).symm

theorem compare (seed : earlier.Rows X)
    (bijective : ∀ site, Function.Injective (points site) ∧ Function.Surjective (points site))
    (inputs : EvaluatedInputs firstSites nextSites agrees points)
    (outputs : EvaluatedOutputs firstSites nextSites agrees first next points) :
    Nonempty (Comparison (first.step.seedRows seed)
      (alignment firstSites nextSites agrees first next points same bijective inputs outputs)) :=
  SignatureBatchReplayComparison.compare (first.step.seedRows seed)
    (alignment firstSites nextSites agrees first next points same bijective inputs outputs)

/-- A comparison of the two actual installed free models over the same
seed. The correspondence of the assigned rows retains the original
and companion address tags. -/
structure FreeComparison (seed : earlier.Rows X) where
  step : first.step = next.step
  matching : Alignment first.batch (carry step next.batch)
  address : ∀ site, matching.site site = carrySite step next.batch ((Destination) site)
  free : Comparison (first.step.seedRows seed) matching

include same in
theorem compareFree (seed : earlier.Rows X)
    (bijective : ∀ site, Function.Injective (points site) ∧ Function.Surjective (points site))
    (inputs : EvaluatedInputs firstSites nextSites agrees points)
    (outputs : EvaluatedOutputs firstSites nextSites agrees first next points) :
    Nonempty (FreeComparison firstSites nextSites agrees first next seed) := by
  let matching := alignment firstSites nextSites agrees first next points same bijective inputs outputs
  obtain ⟨free⟩ := SignatureBatchReplayComparison.compare (first.step.seedRows seed) matching
  exact ⟨⟨same, matching, fun _ => rfl, free⟩⟩

/-- Preserve the literal allocation data of the installed run. -/
theorem selfSiteAgreement (site : Index) : SiteAgreement (firstSites site) (firstSites site) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def identityAlignment (batch : Batch first.step.next.compiled X) : Alignment batch batch where
  site := id
  siteBijective := cast_bijective rfl
  parameter := fun _ => id
  parameterBijective := fun _ => cast_bijective rfl
  operation := fun _ => rfl
  inputs := fun _ _ => HEq.rfl
  value := fun _ _ => HEq.rfl

/-- An installed result compares to itself on the original seed and
    the original assigned site and parameter, with reflexive step carry. -/
def selfComparison (seed : earlier.Rows X) :
    FreeComparison firstSites firstSites (selfSiteAgreement firstSites) first first seed :=
  let matching := identityAlignment firstSites first first.batch
  ⟨rfl, matching, fun _ => rfl,
    Classical.choice (SignatureBatchReplayComparison.compare (first.step.seedRows seed) matching)⟩

theorem self_site (seed : earlier.Rows X) (site : first.batch.Site) :
    (selfComparison firstSites first seed).matching.site site = site := rfl

theorem self_parameter (seed : earlier.Rows X) (site : first.batch.Site) (point : first.batch.Parameter site) :
    (selfComparison firstSites first seed).matching.parameter site point = point := rfl

/-- The self comparison has the identity action on all carrier and
    row data of the actual installed relative free model. -/
theorem self_forward (seed : earlier.Rows X) :
    (selfComparison firstSites first seed).free.forward = RowImage.Strict.id (first.freeRows seed) :=
  (selfComparison firstSites first seed).free.forward_identity

theorem self_backward (seed : earlier.Rows X) :
    (selfComparison firstSites first seed).free.backward = RowImage.Strict.id (first.freeRows seed) :=
  ((selfComparison firstSites first seed).free.backward_unique (RowImage.Strict.id (first.freeRows seed)) rfl).symm

theorem self_forward_row (seed : earlier.Rows X) {op : first.step.next.compiled.headers.signature.Operation}
    (row : (first.freeRows seed).Row op) :
    (selfComparison firstSites first seed).free.forward.2.row row = row := by
  rw [self_forward]
  rfl

theorem self_backward_row (seed : earlier.Rows X) {op : first.step.next.compiled.headers.signature.Operation}
    (row : (first.freeRows seed).Row op) :
    (selfComparison firstSites first seed).free.backward.2.row row = row := by
  rw [self_backward]
  rfl

end Installed

end

end NatCubical.Glue.Sections.SignatureInstalledBatchReindex
