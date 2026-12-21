import CubicalSignatureSelectedOutputChart
import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureInstalledBatchReindex

namespace NatCubical.Glue.Sections.SignatureExpandedOutputReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open BoundSides (CubeSub)
open SignatureIdentityCompiler
open SignatureBasedJReplay
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureGeneratedComputations
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputComputationAppend (companionRuntime Installed Runtime)
open SignatureOutputGeneratedGuardDriver (expandedRuntime)
open SignatureOutputInferredSites (Request)
open SignatureOutputSiteAllocationReindex (address address_original address_companion)
open SignatureOutputValueReindex (ReadingReindex)
open SignatureSelectedOutputChart (evaluated_of_candidate_exact)

universe m u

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

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "ReadAt" => ReadingWithOutput environment external full supplier Adapter output

section ActualEvaluation

variable {current environment external full supplier output}
  {Γ : Context.{u}} {locals : List (Value Γ)} {occurrence : Occurrence registry}
  {carrier : Presheaf.{m}} {degree : Nat}

/-- The reading selected by the installed checker is unique. The
runtime transports the interpretation along precisely that equality. -/
private theorem evaluate_reading_cast (first next : ReadAt locals occurrence)
    (meaning : Map first.target carrier) (point : Γ.At degree) (same : first = next) :
    next.evaluate (cast (congrArg (fun read : ReadAt locals occurrence => Map read.target carrier) same) meaning)
      point = first.evaluate meaning point := by
  cases same
  rfl

theorem beta_occurrence_degree (occurrence : Occurrence registry) (isBeta : occurrence.IsBeta) (degree : Nat) :
    occurrence.degree degree = degree + 1 := by
  cases occurrence with
  | j => exact False.elim isBeta
  | jBeta => rfl

private theorem companion_target
    (original : ReadAt locals occurrence) (isBeta : occurrence.IsBeta)
    (companion : ReadAt locals (occurrence.reflexiveCompanion isBeta)) :
    original.target = companion.target := by
  cases original with
  | elimination _ => exact False.elim isBeta
  | computation beta =>
    cases companion with
    | elimination companion =>
      exact congrArg (fun input => input.motiveJudgement.family.family.total)
        (InputsWithOutput.unique registry environment external full supplier Adapter output beta.inputs companion.inputs)

/-- The installed companion is itself an accepted replay of the
reflexive eliminator. Its interpretation is the actual transported
beta projection, and its value is the lower signed restriction. -/
theorem companion_lower_face
    (original : ReadAt locals occurrence) (isBeta : occurrence.IsBeta)
    (companion : ReadAt locals (occurrence.reflexiveCompanion isBeta))
    (meaning : Map original.target carrier) (projection : original.target = companion.target)
    (point : Γ.At degree) :
    HEq
      (companion.evaluate (cast (congrArg (fun scope => Map scope carrier) projection) meaning) point)
      (carrier.restrict (cast (congrArg carrier.At (beta_occurrence_degree occurrence isBeta degree))
        (original.evaluate meaning point)) (CubeSub.close false)) := by
  cases original with
  | elimination _ => exact False.elim isBeta
  | computation beta =>
    cases companion with
    | elimination companion =>
      let chosen : CompanionWithOutput beta :=
        ⟨_, companion, InputsWithOutput.unique registry environment external full supplier Adapter output
            companion.inputs beta.inputs,
          companion.reflexive_arguments (fun _ => rfl)⟩
      have same : cast (congrArg (fun scope => Map scope carrier) projection) meaning =
          chosen.companionInterpretation meaning := by
        unfold CompanionWithOutput.companionInterpretation
        rfl
      rw [same]
      exact heq_of_eq (chosen.evaluated_faces meaning point).1.symm

private theorem beta_restrict_along (occurrence : Occurrence registry) (isBeta : occurrence.IsBeta)
    {nextCarrier : Presheaf.{m}} (sort : carrier = nextCarrier) {nextDegree : Nat} (grade : degree = nextDegree)
    {first : carrier.At (occurrence.degree degree)} {next : nextCarrier.At (occurrence.degree nextDegree)}
    (same : HEq first next) :
    HEq (carrier.restrict (cast (congrArg carrier.At (beta_occurrence_degree occurrence isBeta degree)) first) (CubeSub.close false))
      (nextCarrier.restrict (cast (congrArg nextCarrier.At (beta_occurrence_degree occurrence isBeta nextDegree)) next)
        (CubeSub.close false)) := by
  cases sort
  cases grade
  cases eq_of_heq same
  rfl

end ActualEvaluation

section Runtime

variable {current environment external full supplier output}
  {X : Diagram.{m,m,m} J} {site : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (runtime : Runtime environment external full supplier Adapter output site X)
  (originals : runtime.Readings) (chosen : (companionRuntime runtime originals).Readings)

/-- Identify the installed reading of an original row with the very
same reading used to construct the expanded runtime. -/
theorem selected_original (position : Index) : chosen (.inl position) = originals position :=
  (chosen (.inl position)).unique (originals position)

/-- Compare the expansion's actual companion row with the lower face
of its original selected beta row. Both use the original sample and
the original result interpretation. -/
theorem expanded_companion_lower_face
    (position : {position : Index // (site position).source.IsBeta})
    (point : runtime.Parameter position.val) :
    let beta := originals position.val
    let extended := companionRuntime runtime originals
    let companion := chosen (.inr position)
    let carrier := X.carrier (site position.val).resultSort
    HEq (companion.evaluate (extended.interpretation (.inr position) companion) (extended.point (.inr position) point))
      (carrier.restrict (cast (congrArg carrier.At (beta_occurrence_degree (site position.val).source position.property _))
        (beta.evaluate (runtime.interpretation position.val beta) (runtime.point position.val point))) (CubeSub.close false)) := by
  dsimp only
  unfold companionRuntime
  dsimp only
  apply companion_lower_face
  exact companion_target (originals position.val) position.property (chosen (.inr position))

end Runtime

section Profiles

variable (agrees : ValueRelation.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" initial:arg position:arg =>
  Located (environment := environment) (external := external) (full := full)
    (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Place old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Place next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "FirstSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted

/-- Native kernel comparison at each original source address. The
binder map agrees with the map used to re-infer the interpretation. -/
def NativeOutputs : Prop :=
  ∀ position, ∃ native : ReadingReindex (compared position).scope.change
      (original position).1.val.2 (shifted position).1.val.2,
    native.binderMap = (compared position).binder

/-- A native chart needs to preserve only the selected catalogue
    candidate to compare the installed outputs. -/
def NativeOutputsByCandidate : Prop :=
  ∀ position, ∃ native : ReadingReindex (compared position).scope.change
      (original position).1.val.2 (shifted position).1.val.2,
    (shifted position).2.result.candidate = (original position).2.result.candidate.reindex native.binderMap

theorem nativeOutputsByCandidate_of_binder (native : NativeOutputs current environment external full supplier output
    agrees old next locations oldRequests nextRequests original shifted compared) :
    NativeOutputsByCandidate current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared := by
  intro position
  obtain ⟨reading, binder⟩ := native position
  have selected := (compared position).data.candidate_exact
  rw [(compared position).selected] at selected
  exact ⟨reading, binder.symm ▸ selected⟩

/-- Compare the actual interpretations and samples returned by both
    inference runs at their selected catalogue entries. -/
theorem original_values_by_candidate
    (native : NativeOutputsByCandidate current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared) (position : Index) :
    HEq ((original position).1.val.2.evaluate (original position).2.interpretation (original position).2.site.parameter.2)
      ((shifted position).1.val.2.evaluate (shifted position).2.interpretation (shifted position).2.site.parameter.2) := by
  obtain ⟨reading, selected⟩ := native position
  exact (evaluated_of_candidate_exact reading (original position).2 (shifted position).2
    selected (compared position).data.grade (compared position).data.sample).symm

theorem original_values (native : NativeOutputs current environment external full supplier output
    agrees old next locations oldRequests nextRequests original shifted compared) (position : Index) :
    HEq ((original position).1.val.2.evaluate (original position).2.interpretation (original position).2.site.parameter.2)
      ((shifted position).1.val.2.evaluate (shifted position).2.interpretation (shifted position).2.site.parameter.2) :=
  original_values_by_candidate current environment external full supplier output agrees old next locations
    oldRequests nextRequests original shifted compared
    (nativeOutputsByCandidate_of_binder current environment external full supplier output agrees old next locations
      oldRequests nextRequests original shifted compared native) position

variable (oldProvides : ∀ position (located : Place old position),
    (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ position (located : Place next position),
    (nextRequests position located).ProvidesInputs)

set_option hygiene false in
local notation "FirstRuntime" => expandedRuntime current old locations oldRequests original oldProvides
set_option hygiene false in
local notation "NextRuntime" => expandedRuntime current next locations nextRequests shifted nextProvides

variable {firstAdditions : Additions (J := J) current.stage.table (Allocated.table (Token := Token) (withCompanions (FirstSites)))}
  {nextAdditions : Additions (J := J) current.stage.table (Allocated.table (Token := Token) (withCompanions (NextSites)))}
  (first : Installed (FirstRuntime) firstAdditions) (later : Installed (NextRuntime) nextAdditions)

/-- At an original address the installed row evaluates the selected
native reading with the interpretation inferred at that address. -/
theorem installed_original_value (position : Index) (point : (FirstRuntime).Parameter (.inl position)) :
    ((first.selected (.inl position)).evaluate ((FirstRuntime).interpretation (.inl position) (first.selected (.inl position)))
      ((FirstRuntime).point (.inl position) point)) =
    (original position).1.val.2.evaluate (original position).2.interpretation (original position).2.site.parameter.2 :=
  evaluate_reading_cast (original position).1.val.2 (first.selected (.inl position))
    (original position).2.interpretation (original position).2.site.parameter.2
    (selected_original
      (SignatureOutputDeclarationAppend.Exact.runtime current old locations oldRequests oldProvides original)
      (fun i => (original i).1.val.2) first.selected position).symm

set_option hygiene false in
local notation "AtNew" => address (FirstSites) (NextSites) (fun i => (compared i).allocation)

/-- Compare the full native cube at each original address and the
lower beta face at each companion address, using the reads stored by
both installers. -/
theorem expanded_outputs_by_candidate
    (native : NativeOutputsByCandidate current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared)
    (position : CompanionAddresses (FirstSites)) (point : (FirstRuntime).Parameter position)
    (nextPoint : (NextRuntime).Parameter ((AtNew) position)) :
    HEq ((first.selected position).evaluate ((FirstRuntime).interpretation position (first.selected position))
        ((FirstRuntime).point position point))
      ((later.selected ((AtNew) position)).evaluate
        ((NextRuntime).interpretation ((AtNew) position) (later.selected ((AtNew) position)))
        ((NextRuntime).point ((AtNew) position) nextPoint)) := by
  cases position with
  | inl position =>
    revert nextPoint
    rw (config := { transparency := .default })
      [address_original (FirstSites) (NextSites) (fun i => (compared i).allocation) position]
    intro nextPoint
    have firstValue := installed_original_value current environment external full supplier output
      old locations oldRequests original oldProvides first position point
    have nextValue := installed_original_value current environment external full supplier output
      next locations nextRequests shifted nextProvides later position nextPoint
    have same := original_values_by_candidate current environment external full supplier output agrees old next locations
      oldRequests nextRequests original shifted compared native position
    exact (heq_of_eq firstValue).trans (same.trans (heq_of_eq nextValue.symm))
  | inr position =>
    revert nextPoint
    rw (config := { transparency := .default })
      [address_companion (FirstSites) (NextSites) (fun i => (compared i).allocation) position]
    intro nextPoint
    let newPosition : {position : Index // ((NextSites) position).source.IsBeta} :=
      ⟨position.val, (congrArg Occurrence.IsBeta ((compared position.val).allocation).source) ▸ position.property⟩
    have oldFace := expanded_companion_lower_face
      (SignatureOutputDeclarationAppend.Exact.runtime current old locations oldRequests oldProvides original)
      (fun i => (original i).1.val.2) first.selected position point
    have nextFace := expanded_companion_lower_face
      (SignatureOutputDeclarationAppend.Exact.runtime current next locations nextRequests nextProvides shifted)
      (fun i => (shifted i).1.val.2) later.selected newPosition nextPoint
    have aligned := (compared position.val).allocation
    have outputs := original_values_by_candidate current environment external full supplier output agrees old next locations
      oldRequests nextRequests original shifted compared native position.val
    have faces := beta_restrict_along ((FirstSites) position.val).source position.property
      (congrArg current.carrier.carrier aligned.resultSort) aligned.parameterGrade outputs
    exact oldFace.trans (faces.trans nextFace.symm)

theorem expanded_outputs_exact
    (native : NativeOutputs current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared)
    (position : CompanionAddresses (FirstSites)) (point : (FirstRuntime).Parameter position)
    (nextPoint : (NextRuntime).Parameter ((AtNew) position)) :
    HEq ((first.selected position).evaluate ((FirstRuntime).interpretation position (first.selected position))
        ((FirstRuntime).point position point))
      ((later.selected ((AtNew) position)).evaluate
        ((NextRuntime).interpretation ((AtNew) position) (later.selected ((AtNew) position)))
        ((NextRuntime).point ((AtNew) position) nextPoint)) :=
  expanded_outputs_by_candidate current environment external full supplier output agrees old next locations
    oldRequests nextRequests original shifted compared oldProvides nextProvides first later
    (nativeOutputsByCandidate_of_binder current environment external full supplier output agrees old next locations
      oldRequests nextRequests original shifted compared native) position point nextPoint

/-- Supply all actual expanded output values for the installed batch
comparison. The point correspondence may be the canonical singleton
bijection or any other map between the same parameter types. -/
theorem evaluatedOutputs_by_candidate
    (native : NativeOutputsByCandidate current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared)
    (points : SignatureInstalledBatchReindex.Parameters (FirstSites) (NextSites)
      (fun position => (compared position).allocation) (firstRuntime := FirstRuntime) (nextRuntime := NextRuntime)) :
    SignatureInstalledBatchReindex.EvaluatedOutputs (FirstSites) (NextSites)
      (fun position => (compared position).allocation) first later points :=
  fun position point => expanded_outputs_by_candidate current environment external full supplier output agrees old next locations
    oldRequests nextRequests original shifted compared oldProvides nextProvides first later native position point (points position point)

theorem evaluatedOutputs
    (native : NativeOutputs current environment external full supplier output
      agrees old next locations oldRequests nextRequests original shifted compared)
    (points : SignatureInstalledBatchReindex.Parameters (FirstSites) (NextSites)
      (fun position => (compared position).allocation) (firstRuntime := FirstRuntime) (nextRuntime := NextRuntime)) :
    SignatureInstalledBatchReindex.EvaluatedOutputs (FirstSites) (NextSites)
      (fun position => (compared position).allocation) first later points :=
  evaluatedOutputs_by_candidate current environment external full supplier output agrees old next locations
    oldRequests nextRequests original shifted compared oldProvides nextProvides first later
    (nativeOutputsByCandidate_of_binder current environment external full supplier output agrees old next locations
      oldRequests nextRequests original shifted compared native) points

end Profiles

end
end NatCubical.Glue.Sections.SignatureExpandedOutputReplay
