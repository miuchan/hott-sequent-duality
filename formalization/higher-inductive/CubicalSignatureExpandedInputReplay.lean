import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureOutputOperandTupleReindex
import CubicalSignatureInstalledBatchReindex

namespace NatCubical.Glue.Sections.SignatureExpandedInputReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureGeneratedComputations (CompanionAddresses)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay operandTuple_eq)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputSiteAllocationReindex (SiteAgreement address address_original address_companion)
open SignatureOutputGeneratedGuardDriver (expandedRuntime)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "OldLocated" position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current old locations position
set_option hygiene false in
local notation "NextLocated" position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current next locations position

variable (oldRequests : ∀ position (found : OldLocated position),
    Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : NextLocated position),
    Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  (oldProvides : ∀ position (found : OldLocated position), (oldRequests position found).ProvidesInputs)
  (nextProvides : ∀ position (found : NextLocated position), (nextRequests position found).ProvidesInputs)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "OldRuntime" => expandedRuntime current old locations oldRequests original oldProvides
set_option hygiene false in
local notation "NextRuntime" => expandedRuntime current next locations nextRequests shifted nextProvides

/-- Both types of expanded address use the actual inferred runtime's
single parameter witness. -/
theorem parameter_type (position : CompanionAddresses (OldSites)) :
    (OldRuntime).Parameter position = PUnit := by
  cases position <;> rfl

theorem point_original (position : Index) (point : (OldRuntime).Parameter (.inl position)) :
    (OldRuntime).point (.inl position) point =
      (oldRequests position (original position).1).parameter.2 :=
  rfl

theorem point_companion (position : {index : Index // ((OldSites) index).source.IsBeta})
    (point : (OldRuntime).Parameter (.inr position)) :
    (OldRuntime).point (.inr position) point =
      (oldRequests position.val (original position.val).1).parameter.2 :=
  rfl

variable {agrees : ValueRelation.{u}}
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

include compared in
theorem siteAgreement (position : Index) : SiteAgreement ((OldSites) position) ((NextSites) position) :=
  SiteReplay.allocation current environment external full supplier output agrees
    old next locations oldRequests nextRequests (compared position)

set_option hygiene false in
local notation "Agreement" => siteAgreement current old next locations oldRequests nextRequests original shifted compared
set_option hygiene false in
local notation "Destination" position:arg => address (OldSites) (NextSites) (Agreement) position

/-- There is a unique map between the parameter fibres of these actual
runtime addresses. -/
def parameterMap (position : CompanionAddresses (OldSites)) (_ : (OldRuntime).Parameter position) :
    (NextRuntime).Parameter (Destination position) :=
  cast (parameter_type current next locations nextRequests shifted nextProvides (Destination position)).symm PUnit.unit

theorem parameterMap_bijective (position : CompanionAddresses (OldSites)) :
    Function.Injective (parameterMap current old next locations oldRequests nextRequests original shifted
      oldProvides nextProvides compared position) ∧
    Function.Surjective (parameterMap current old next locations oldRequests nextRequests original shifted
      oldProvides nextProvides compared position) := by
  let oldUnit := parameter_type current old locations oldRequests original oldProvides position
  let newUnit := parameter_type current next locations nextRequests shifted nextProvides (Destination position)
  letI : Subsingleton ((OldRuntime).Parameter position) :=
    oldUnit.symm ▸ inferInstanceAs (Subsingleton PUnit)
  letI : Subsingleton ((NextRuntime).Parameter (Destination position)) :=
    newUnit.symm ▸ inferInstanceAs (Subsingleton PUnit)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun point => ⟨cast oldUnit.symm PUnit.unit,
    Subsingleton.elim _ point⟩⟩

variable (observes : ∀ position, OperandObservationReplay (environment := environment) (compared position).scope)

include observes in
/-- The same tuple is read from the actual pair of selected profiles.
The target checked profile is the one returned by the rerun. -/
theorem original_inputs_exact (position : Index) :
    HEq ((original position).2.operandTuple (oldProvides position (original position).1))
      ((shifted position).2.operandTuple (nextProvides position (shifted position).1)) := by
  let replayed := compared position
  have tuple := operandTuple_eq replayed.scope replayed.data (observes position)
    (oldProvides position (original position).1) (nextProvides position (shifted position).1)
  rw [← replayed.selected]
  exact (cast_heq _ _).symm.trans (heq_of_eq tuple.symm)

include observes in
/-- Each companion copies the exact tuple of its original computation.
Thus both expanded runtime addresses preserve their assigned inputs. -/
theorem expanded_inputs_exact (position : CompanionAddresses (OldSites))
    (oldPoint : (OldRuntime).Parameter position) (nextPoint : (NextRuntime).Parameter (Destination position)) :
    HEq ((OldRuntime).inputs position oldPoint) ((NextRuntime).inputs (Destination position) nextPoint) := by
  cases position with
  | inl siteIndex =>
    revert nextPoint
    rw [address_original]
    intro nextPoint
    exact original_inputs_exact current old next locations oldRequests nextRequests original shifted oldProvides nextProvides
      compared observes siteIndex
  | inr companion =>
    revert nextPoint
    rw [address_companion]
    intro nextPoint
    exact original_inputs_exact current old next locations oldRequests nextRequests original shifted oldProvides nextProvides
      compared observes companion.val

include observes in
theorem evaluatedInputs :
    SignatureInstalledBatchReindex.EvaluatedInputs (OldSites) (NextSites) (Agreement)
      (firstRuntime := OldRuntime) (nextRuntime := NextRuntime)
      (parameterMap current old next locations oldRequests nextRequests original shifted oldProvides nextProvides compared) :=
  fun position point =>
    expanded_inputs_exact current old next locations oldRequests nextRequests original shifted oldProvides nextProvides
      compared observes position point _

end
end NatCubical.Glue.Sections.SignatureExpandedInputReplay
