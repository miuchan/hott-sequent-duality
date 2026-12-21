import CubicalSignatureLocatedMethodReader
import CubicalSignatureSignedGuardReindex
import CubicalSignatureMethodCaptureReindex

namespace NatCubical.Glue.Sections.SignatureLocatedFrameReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureAppendedComputationGuards (variables)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureSymbolicClosures (Closure)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputSiteAllocationReindex
  (SiteAgreement CheckedTable checkedAllocation checked_eq address_original appendedOperation appendedOp_exact)
open SignatureSignedGuardReindex (Spellings betaAddress betaAddress_val)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

section AllocatedSites

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

abbrev joined (fresh : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts) :=
  Table.appendChecked earlier.table fresh.1.2 sorts earlier.compiled.headers fresh.2

/-- The actual allocated header and symbolic caller of one beta method.
    The fresh header is retained separately for old-term widening. -/
structure Frame (registry : HeadResolution.Registry signature) where
  fresh : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts
  beta : (joined earlier fresh).signature.Operation
  names : Names VarLabel ((joined earlier fresh).signature.head beta).inputs.scope.Variable
  root : SignatureCompleteTerms.Raw registry
  sort : J.Obj
  degree : Nat

namespace Frame

variable {earlier} (frame : Frame earlier registry)

abbrev joinedHeader := joined earlier frame.fresh
abbrev head := frame.joinedHeader.signature.head frame.beta
abbrev scope := frame.head.inputs.scope
abbrev Stack := List (Option (Closure frame.joinedHeader frame.names))
abbrev OldStack := List (Option (Closure earlier.compiled.headers frame.names))
abbrev Body := Symbolic frame.joinedHeader frame.names frame.sort frame.degree

private theorem exact {first next : Frame earlier registry}
    (fresh : first.fresh = next.fresh) (beta : HEq first.beta next.beta) (names : HEq first.names next.names)
    (root : first.root = next.root) (sort : first.sort = next.sort) (degree : first.degree = next.degree) :
    first = next := by
  rcases first with ⟨firstFresh, firstBeta, firstNames, firstRoot, firstSort, firstDegree⟩
  rcases next with ⟨nextFresh, nextBeta, nextNames, nextRoot, nextSort, nextDegree⟩
  dsimp only at fresh beta names root sort degree
  cases fresh
  obtain rfl := eq_of_heq beta
  obtain rfl := eq_of_heq names
  cases root
  cases sort
  cases degree
  rfl

end Frame

variable (first next : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (same : ∀ position, SiteAgreement (first position) (next position))

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Expanded" sites:arg => withCompanions sites
set_option hygiene false in
local notation "Moved" => betaAddress first next same
set_option hygiene false in
local notation "Pair" sites:arg position:arg => generatedPair sites position
set_option hygiene false in
local notation "Operation" sites:arg position:arg =>
  Allocated.appendedOp (Token := Token) (Expanded sites) (Before) (Pair sites position).beta

/-- Use exactly the enlarged header and the variables computed by the
    native signed-guard assembly at this beta address. -/
def atBeta (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (position : BetaSites sites)
    (spelling : Spellings (Token := Token) sites position) : Frame earlier registry where
  fresh := checkedAllocation sites
  beta := Operation sites position
  names := variables earlier (Expanded sites) (Pair sites position) spelling
  root := (Pair sites position).method
  sort := (Pair sites position).sort
  degree := (Pair sites position).degree

include same in
theorem fresh_eq : checkedAllocation (Token := Token) first = checkedAllocation (Token := Token) next :=
  checked_eq first next same

private theorem from_cast {A B : Type m} (same : A = B) {value : A} {moved : B}
    (found : cast same value = moved) : HEq value moved := by
  cases same
  exact heq_of_eq found

theorem parent_operation_exact (position : BetaSites first) :
    appendedOperation first next same (Before) (Operation first position) = Operation next ((Moved) position) := by
  rw [generated_beta, generated_beta, appendedOp_exact, address_original, betaAddress_val]

theorem parent_operation_heq (position : BetaSites first) :
    HEq (Operation first position) (Operation next ((Moved) position)) :=
  from_cast (congrArg (fun f => (joined earlier f).signature.Operation) (fresh_eq (Token := Token) first next same))
    (parent_operation_exact earlier first next same position)

private theorem head_of_operation {old new : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
    (fresh : old = new) {first : (joined earlier old).signature.Operation} {next : (joined earlier new).signature.Operation}
    (operation : HEq first next) :
    (joined earlier old).signature.head first = (joined earlier new).signature.head next := by
  cases fresh
  cases eq_of_heq operation
  rfl

theorem parent_head_eq (position : BetaSites first) :
    (Allocated.appendedHeader (Token := Token) (Expanded first) (Before)).signature.head (Operation first position) =
      (Allocated.appendedHeader (Token := Token) (Expanded next) (Before)).signature.head (Operation next ((Moved) position)) :=
  head_of_operation earlier (fresh_eq (Token := Token) first next same)
    (parent_operation_heq earlier first next same position)

private theorem pair_source (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
    (position : BetaSites sites) :
    (sites position.val).source = .jBeta (Pair sites position).point (Pair sites position).motive (Pair sites position).method := by
  have source := (Pair sites position).source
  rw [generated_beta] at source
  exact source

theorem parent_method_eq (position : BetaSites first) :
    (Pair first position).method = (Pair next ((Moved) position)).method := by
  have atIndex := betaAddress_val first next same position
  have source : (first position.val).source = (next ((Moved) position).val).source :=
    (same position.val).source.trans (congrArg (fun index => (next index).source) atIndex.symm)
  exact (Occurrence.jBeta.inj ((pair_source first position).symm.trans
    (source.trans (pair_source next ((Moved) position))))).2.2

theorem parent_grade_eq (position : BetaSites first) :
    ((Pair first position).sort, (Pair first position).degree) =
      ((Pair next ((Moved) position)).sort, (Pair next ((Moved) position)).degree) := by
  change (((Expanded first) (Pair first position).beta).resultSort,
    ((Expanded first) (Pair first position).beta).parameter.1) =
      (((Expanded next) (Pair next ((Moved) position)).beta).resultSort,
        ((Expanded next) (Pair next ((Moved) position)).beta).parameter.1)
  rw [generated_beta, generated_beta, betaAddress_val]
  exact Prod.ext (same position.val).resultSort (same position.val).parameterGrade

/-- Once the actual typed spellings agree, equal allocation data
    transports the entire caller frame, including the method root. -/
theorem frame_eq (position : BetaSites first)
    (oldSpelling : Spellings (Token := Token) first position)
    (newSpelling : Spellings (Token := Token) next ((Moved) position))
    (named : HEq (variables earlier (Expanded first) (Pair first position) oldSpelling)
      (variables earlier (Expanded next) (Pair next ((Moved) position)) newSpelling)) :
    atBeta earlier first position oldSpelling = atBeta earlier next ((Moved) position) newSpelling := by
  have grade := parent_grade_eq first next same position
  exact Frame.exact (fresh_eq (Token := Token) first next same)
    (parent_operation_heq earlier first next same position) named (parent_method_eq first next same position)
    (congrArg Prod.fst grade) (congrArg Prod.snd grade)

/-- The raw spelling and its selected tokens determine the typed
    beta variables, so they suffice to identify the whole frame. -/
theorem frame_eq_of_spelling (position : BetaSites first)
    (oldSpelling : Spellings (Token := Token) first position)
    (newSpelling : Spellings (Token := Token) next ((Moved) position))
    (names : HEq oldSpelling.names newSpelling.names)
    (tokens : HEq (fun slot => (oldSpelling.token slot).val) (fun slot => (newSpelling.token slot).val)) :
    atBeta earlier first position oldSpelling = atBeta earlier next ((Moved) position) newSpelling :=
  frame_eq earlier first next same position oldSpelling newSpelling
    (SignatureMethodCaptureReindex.variables_reindex earlier first next same position oldSpelling newSpelling names tokens).1

variable (printing : Printing earlier)

/-- The native callback for inherited calls, factored through the
    exact fresh header which supplies its old namespace tag. -/
def taggedCalls (fresh : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts) :
    SignatureLocatedClosureDispatch.CallReader (joined earlier fresh) (printing.registry earlier) :=
  SignatureLocatedClosureDispatch.taggedCallReader (Before) fresh.2
    (SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token)

private theorem taggedCalls_heq {old new : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
    (fresh : old = new) : HEq (taggedCalls earlier printing old) (taggedCalls earlier printing new) := by
  cases fresh
  rfl

include same in
theorem tagged_calls_reindex :
    HEq (taggedCalls earlier printing (checkedAllocation first)) (taggedCalls earlier printing (checkedAllocation next)) :=
  taggedCalls_heq earlier printing (fresh_eq (Token := Token) first next same)

end AllocatedSites

section DeclarationProfiles

variable (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value} {agrees : ValueRelation.{u}}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" initial:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "OldSpelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (original index).1.val.1) (fun index => (original index).1.val.2)
  (fun index => oldRequests index (original index).1) (fun index => (original index).2)

/-- The frame used by the public located reader at the inferred beta
    address. Its spelling comes from this run's actual parameter trace. -/
def profileFrame (position : BetaSites (OldSites)) : Frame current.stage Registry :=
  atBeta current.stage (OldSites) position ((OldSpelling) position)

variable (compared : ∀ position, SiteReplay current environment external full supplier output agrees
  old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "Comparison" => fun position => (compared position).allocation
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Comparison)
set_option hygiene false in
local notation "FirstFrame" => profileFrame current printing old locations oldRequests original
set_option hygiene false in
local notation "NextFrame" => profileFrame current printing next locations nextRequests shifted

/-- Actual checked site replay supplies the common symbolic frame.
    No separate equation for the printed or checked variables is needed. -/
theorem profileFrame_eq (position : BetaSites (OldSites)) :
    (FirstFrame) position = (NextFrame) ((Route) position) := by
  obtain ⟨names, tokens⟩ := SignatureGuardSpellingReindex.spellings_exact (Token := Token)
    current old next locations oldRequests nextRequests original shifted compared position
  exact frame_eq_of_spelling current.stage (OldSites) (NextSites) (Comparison) position _ _ names tokens

include compared in
/-- Inherited call lookup uses the exact old namespace at both real
    public reader frames, including its complete typed operation. -/
theorem profile_calls_reindex :
    HEq (SignatureLocatedMethodReader.calls current printing old locations oldRequests original)
      (SignatureLocatedMethodReader.calls current printing next locations nextRequests shifted) :=
  tagged_calls_reindex current.stage (OldSites) (NextSites) (Comparison) printing

end DeclarationProfiles

end

end NatCubical.Glue.Sections.SignatureLocatedFrameReindex
