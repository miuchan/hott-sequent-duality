import CubicalSignatureProfileMethodCaptureReplay
import CubicalSignatureOutputOperandTupleReindex
import CubicalSignatureOperationalClosureNaturality

namespace NatCubical.Glue.Sections.SignatureClosureProfileValuation

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureFormedValueReplay (ValueChart)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites)
open SignatureLexicalTypeClosure (Value)
open SignatureMethodCaptureReindex (betaArity_exact variables_exact)
open SignatureNestedInheritedOperands (actual_arity lexicalTuple)
open SignatureOperationalClosureNaturality (Coverage closure_along_retag)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay operandTuple_eq)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureProfileMethodCaptureReplay (BindingAt scopeAt)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" initial:arg index:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations index

variable (oldRequests : ∀ index (found : Reached old index), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ index (found : Reached next index), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  (compared : ∀ index, SiteReplay current environment external full supplier output ValueChart old next locations
    oldRequests nextRequests (original index) (shifted index))
  (oldProvides : ∀ index (found : Reached old index), (oldRequests index found).ProvidesInputs)
  (nextProvides : ∀ index (found : Reached next index), (nextRequests index found).ProvidesInputs)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun i => (compared i).allocation
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Agreement)
set_option hygiene false in
local notation "OriginalTuple" index:arg => (original index).2.operandTuple (oldProvides index (original index).1)
set_option hygiene false in
local notation "ShiftedTuple" index:arg => (shifted index).2.operandTuple (nextProvides index (shifted index).1)

private theorem transport_tuple {Y : Diagram.{m,m,m} J} {first next : Arity J} (same : first = next)
    (tuple : first.scope.Env Y) : HEq (show next.scope.Env Y from same ▸ tuple) tuple := by
  cases same
  rfl

private theorem shifted_index {i k : Index} (same : i = k) :
    HEq (ShiftedTuple i) (ShiftedTuple k) := by
  cases same
  rfl

set_option hygiene false in
local notation "OldInput" pos:arg => oldProvides (pos).val (original (pos).val).1
set_option hygiene false in
local notation "NextInput" pos:arg => nextProvides (pos).val (shifted (pos).val).1

set_option hygiene false in
local notation "OldValuation" pos:arg => lexicalTuple printing (original (pos).val).2 (OldSites) pos rfl (OldInput pos)
set_option hygiene false in
local notation "NextValuation" pos:arg => lexicalTuple printing (shifted (pos).val).2 (NextSites) pos rfl (NextInput pos)

/-- The two actual closure valuations read the same native operands
at the original lexical origins of the retained dependent slots. -/
theorem lexicalTuple_exact (position : BetaSites (OldSites))
    (observes : OperandObservationReplay (environment := environment) (compared position.val).scope) :
    HEq (OldValuation position) (NextValuation ((Route) position)) := by
  let moved := (Route) position
  let selected := compared position.val
  have reads := operandTuple_eq selected.scope selected.data observes
    (OldInput position) (nextProvides position.val (shifted position.val).1)
  have same : HEq (OriginalTuple position.val) (ShiftedTuple position.val) := by
    rw [← selected.selected]
    exact (cast_heq _ _).symm.trans (heq_of_eq reads.symm)
  have shiftedAtMoved := shifted_index current printing next locations nextRequests shifted nextProvides
    (betaAddress_val (OldSites) (NextSites) (Agreement) position).symm
  let firstArity := actual_arity (Token := Token) printing (original position.val).2 (OldSites) position rfl
  let nextArity := actual_arity (Token := Token) printing (shifted moved.val).2 (NextSites) moved rfl
  exact (transport_tuple firstArity.symm (OriginalTuple position.val)).trans
    (same.trans (shiftedAtMoved.trans (transport_tuple nextArity.symm (ShiftedTuple moved.val)).symm))

set_option hygiene false in
local notation "ScopeAt" pos:arg =>
  scopeAt current printing old next locations oldRequests nextRequests original shifted compared pos

/-- Application coverage on the reached native scope transports every
actually selected capture using the valuations read by the two profiles. -/
theorem BindingAt.of_coverage (position : BetaSites (OldSites))
    (captured : CapturesFor current old locations oldRequests oldProvides printing rfl original position)
    (observes : OperandObservationReplay (environment := environment) (compared position.val).scope)
    (coverage : Coverage current.stage.compiled.headers environment environment external external (ScopeAt position).change) :
    BindingAt current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position captured := by
  intro index closure before after omitted found firstLocal nextLocal chart interprets
  exact closure_along_retag current.stage.compiled.headers environment environment external external
    (ScopeAt position).change coverage
    (congrArg Arity.scope (betaArity_exact current printing old next locations oldRequests nextRequests
      original shifted compared position))
    (variables_exact current printing old next locations oldRequests nextRequests original shifted compared position).1
    (lexicalTuple_exact current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position observes) closure chart interprets

end
end NatCubical.Glue.Sections.SignatureClosureProfileValuation
