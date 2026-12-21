import CubicalSignatureOutputInheritedMethod
import CubicalSignatureGuardSubstitution

namespace NatCubical.Glue.Sections.SignatureOutputInheritedGuardLicensing

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

section InheritedGuards

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token New NewLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  {table : Table SortLabel VarLabel Token New NewLabel} (fresh : Table.Checked sorts table)
  (added : Additions (J := J) earlier.table table)
  (read : NewRead earlier.compiled.headers fresh added sortEq Assembly.classical)

set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table table sorts earlier.compiled.headers fresh

set_option hygiene false in
local notation "Native" => (AdaptiveSequential.scopedAppend earlier fresh added read).scope.domains

set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → earlier.Root ⊕ New)

set_option hygiene false in
local notation "Tagged" => Table.oldTyped earlier.table table sorts earlier.compiled.headers fresh

set_option hygiene false in
local notation "OldContext" => earlier.compiled.scope.domains.context

variable (op : earlier.signature.Operation)
  {scope : DemandScope.{m,m,m} J}
  (arguments : Signature.Code.Substitution (Joined).signature (earlier.signature.head op).inputs.scope scope)

/-- The old guard syntax comes from the preceding accepted compiler.
    Transport its operation labels before substituting the actual new
    caller's arguments. -/
def inheritedQuery (guard : (OldContext op).Guard) : DemandTest ((Joined).signature.profile C) scope :=
  (OperationReindex.test (Joined).signature (OldRoot) C ((OldContext op).test C guard)).substitutePositive
    (fun slot => (arguments slot).lower C)

/-- The actual old-tagged operation in the widened scope has exactly
    the substituted queries of the earlier accepted declaration. -/
theorem guards_iff (available : DemandTest ((Joined).signature.profile C) scope → Prop) :
    (∀ guard : ((Native).context (Tagged op)).Guard,
      available ((((Native).context (Tagged op)).test C guard).substitutePositive
        (fun slot => (arguments slot).lower C))) ↔
    ∀ guard : (OldContext op).Guard, available (inheritedQuery earlier fresh op arguments guard) := by
  let licensed (context : Signature.Context (Joined).signature (earlier.signature.head op).inputs) :=
    ∀ guard : context.Guard, available ((context.test C guard).substitutePositive (fun slot => (arguments slot).lower C))
  change licensed ((Native).context (Tagged op)) ↔ _
  refine (congrArg licensed (AdaptiveSequential.original_domains_exact earlier fresh added read op)).to_iff.trans ?_
  constructor
  · intro accepts guard
    obtain ⟨next, original⟩ := OperationReindex.oldGuard_onto (Joined).signature (OldRoot) (OldContext op) guard
    have accepted := accepts next
    rw [OperationReindex.context_test (Joined).signature (OldRoot) (OldContext op) next, original] at accepted
    exact accepted
  · intro accepts guard
    rw [OperationReindex.context_test (Joined).signature (OldRoot) (OldContext op) guard]
    exact accepts (OperationReindex.oldGuard (Joined).signature (OldRoot) (OldContext op) guard)

/-- To license the inherited call it suffices to match each of its
    substituted old guards with a written guard of the actual caller. -/
theorem guards_of_written {arity : Arity J} (caller : Signature.Context (Joined).signature arity)
    (arguments : Signature.Code.Substitution (Joined).signature (earlier.signature.head op).inputs.scope arity.scope)
    (writtenMatches : ∀ guard : (OldContext op).Guard, ∃ written : caller.Guard,
      caller.test C written = inheritedQuery earlier fresh op arguments guard) :
    ∀ guard : ((Native).context (Tagged op)).Guard,
      AdaptiveGuards.Writer caller ((((Native).context (Tagged op)).test C guard).substitutePositive
        (fun slot => (arguments slot).lower C)) :=
  (guards_iff earlier fresh added read op arguments (AdaptiveGuards.Writer caller)).mpr
    (fun guard => AdaptiveGuards.written_known _ _ (writtenMatches guard))

/-- The gate for an old call with already licensed arguments is exactly
    the set of substituted old tests in the actual new caller's writer. -/
theorem call_iff {arity : Arity J} (caller : Signature.Context (Joined).signature arity)
    (arguments : Signature.Code.Substitution (Joined).signature (earlier.signature.head op).inputs.scope arity.scope)
    (licensed : ∀ slot, (arguments slot).Licensed (Native) C (AdaptiveGuards.Writer caller)) :
    (Signature.Code.apply (Tagged op) arguments).Licensed (Native) C (AdaptiveGuards.Writer caller) ↔
      ∀ guard : (OldContext op).Guard, AdaptiveGuards.Writer caller (inheritedQuery earlier fresh op arguments guard) := by
  constructor
  · intro checked
    obtain ⟨assignment, same⟩ := (AdaptiveGuards.GuardedSubstitution.licensed_call_iff
      (domains := Native) (after := caller) (op := Tagged op) arguments).mp checked
    exact (guards_iff earlier fresh added read op arguments _).mp (same ▸ assignment.premises)
  · intro guards
    exact .apply (Tagged op) arguments licensed
      ((guards_iff earlier fresh added read op arguments _).mpr guards)

/-- A caller that keeps the entire old input telescope as a prefix gets
    the inherited call's licenses by weakening the actual written guards. -/
theorem call_of_old_prefix {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (fields : ∀ slot, Option (Signature.IndexAt (Joined).signature
      (earlier.signature.head op).inputs.scope (sort slot) (cube slot))) :
    let widened := OperationReindex.context (Joined).signature (OldRoot) (OldContext op)
    let caller := Signature.Context.extend widened fields
    let entries : Signature.Code.Substitution (Joined).signature
        (earlier.signature.head op).inputs.scope ((earlier.signature.head op).inputs.extend I sort cube).scope :=
      fun slot => Signature.Code.var
        (scope := ((earlier.signature.head op).inputs.extend I sort cube).scope) (Sum.inl slot)
    (Signature.Code.apply (Tagged op) entries).Licensed (Native) C (AdaptiveGuards.Writer caller) := by
  dsimp only
  let widened := OperationReindex.context (Joined).signature (OldRoot) (OldContext op)
  let caller := Signature.Context.extend widened fields
  let checked := AdaptiveGuards.GuardedSubstitution.weaken (C := C) (domains := Native) (before := widened) fields
  let required (context : Signature.Context (Joined).signature (earlier.signature.head op).inputs) :=
    ∀ guard : context.Guard, AdaptiveGuards.Writer caller ((context.test C guard).substitutePositive
      (fun slot => DemandTerm.var (scope := (Arity.extend (earlier.signature.head op).inputs I sort cube).scope) (Sum.inl slot)))
  have same := AdaptiveSequential.original_domains_exact earlier fresh added read op
  refine .apply (Tagged op) _ checked.licenses ?_
  exact (congrArg required same).mpr checked.premises

end InheritedGuards

/-- The written policy cannot prove a query in a caller with no written
    guards. In particular its equality paths always contain an edge. -/
theorem no_writer_of_no_guard {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S J} {sig : Signature J} {arity : Arity J}
    (caller : Signature.Context sig arity) (absent : caller.Guard → False)
    (query : DemandTest (sig.profile C) arity.scope) : ¬ AdaptiveGuards.Writer caller query := by
  intro proved
  cases query with
  | defined body =>
    obtain ⟨guard, _⟩ := proved
    exact absent guard
  | equal first next =>
    have impossible {start finish : DemandComparison.Packed (sig.profile C) arity.scope}
        (path : FiniteGuardPaths.Path (AdaptiveGuards.Edge (DeclarativeRaw.PrefixAssumptions C caller)) start finish) : False := by
      induction path with
      | edge edge =>
        obtain ⟨_, ⟨guard, _⟩, _⟩ := edge
        exact absent guard
      | trans _ _ first _ => exact first
    exact impossible proved

section EmittedMethod

open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethod (PreparedUpper capturedOperands emitUpper symbolicCallBeforeAppend)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open SignatureCompleteTerms (Raw)
open SignatureComputationScopes (State)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printOld : Nat → earlier.Label) (printToken : Nat → Token)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

set_option hygiene false in
local notation "Registry" => (Before).numericRegistry printOld printToken

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {source : Occurrence (Registry)}
  {reading : ReadingWithOutput environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output state.locals source}
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)
  {head : Nat} {labels : List Nat} (selected : Resolved (Registry) head labels)
  (operands : ∀ branch : Resolved (Registry) head labels, Slot branch.val → Raw (Registry))
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (position : BetaSites sites) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Expanded" => withCompanions sites

set_option hygiene false in
local notation "Pair" => generatedPair sites position

set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)
  (nextHead : Nat) (printJoined : Nat → earlier.Label ⊕ CompanionAddresses sites)
  (tag : printJoined nextHead = Sum.inl (printOld head))
  (selectedAt : (Registry).check head labels = some selected)
  (prepared : PreparedUpper printOld printToken checked selected operands sites position)
  (added : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded))
  (read : NewRead (Before) (Fresh) added sortEq Assembly.classical)

set_option hygiene false in
local notation "Native" => (AdaptiveSequential.scopedAppend earlier Fresh added read).scope.domains

set_option hygiene false in
local notation "Caller" => (Native).context (Allocated.appendedOp (Token := Token) Expanded (Before) (Pair).beta)

set_option hygiene false in
local notation "Variables" => SignatureAppendedComputationGuards.variables earlier Expanded Pair spelling

set_option hygiene false in
local notation "Arguments" => fun slot => ((capturedOperands (printOld := printOld) (printToken := printToken)
  (checked := checked) (selected := selected) (operands := operands) (sites := sites) (position := position)
  (atSite := atSite) (spelling := spelling) prepared slot).symbolic (Before) (Fresh)).code

set_option hygiene false in
local notation "Emitted" => emitUpper printOld printToken checked selected operands sites position atSite spelling nextHead
  printJoined tag selectedAt prepared

private theorem cast_licensed_iff {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    {first next : J.Obj × Nat} (same : first = next) (written : Symbolic (Joined) names first.1 first.2)
    (available : DemandTest ((Joined).signature.profile C) scope → Prop) :
    (cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) names grade.1 grade.2) same) written).code.Licensed
      (Native) C available ↔ written.code.Licensed (Native) C available := by
  cases same
  rfl

/-- The generated upper method has exactly the old declaration's guard
    obligations, substituted with its actual retained lexical operands. -/
theorem emitUpper_iff : (Emitted).code.Licensed (Native) C (AdaptiveGuards.Writer (Caller)) ↔
    ∀ guard : (earlier.compiled.scope.domains.context selected.val).Guard,
      AdaptiveGuards.Writer (Caller) (inheritedQuery earlier Fresh selected.val Arguments guard) := by
  let captures := capturedOperands (printOld := printOld) (printToken := printToken) (checked := checked)
    (selected := selected) (operands := operands) (sites := sites) (position := position) (atSite := atSite)
    (spelling := spelling) prepared
  let written := symbolicCallBeforeAppend (Before) (Fresh) printOld printJoined printToken tag selected selectedAt Variables captures
  refine (cast_licensed_iff printOld printToken sites added read prepared.grade written (AdaptiveGuards.Writer (Caller))).trans ?_
  exact call_iff earlier Fresh added read selected.val (Caller) Arguments
    (fun slot => (captures slot).symbolic_licensed (Before) (Fresh) (Native) (AdaptiveGuards.Writer (Caller)))

theorem emitUpper_of_written
    (writtenMatches : ∀ guard : (earlier.compiled.scope.domains.context selected.val).Guard,
      ∃ actual : (Caller).Guard, (Caller).test C actual = inheritedQuery earlier Fresh selected.val Arguments guard) :
    (Emitted).code.Licensed (Native) C (AdaptiveGuards.Writer (Caller)) :=
  (emitUpper_iff printOld printToken checked selected operands sites position atSite spelling nextHead printJoined tag
    selectedAt prepared added read).mpr (fun guard => AdaptiveGuards.written_known _ _ (writtenMatches guard))

section ActualAppend

open SignatureAppendedDomainAssembly (DomainPlan JoinedTable companionPlans)

variable (plans : ∀ index, DomainPlan (sorts := sorts) (JoinedTable (Token := Token) earlier Expanded)
    (sites index).context (sites index).parameters)
  (named : ∀ address, (((companionPlans earlier sites plans) address).named (Joined)).Checked)
  (spellings : ∀ beta, NamesAtBeta (Token := Token) Expanded (generatedPair sites beta))
  (methods : ∀ beta, Symbolic (Joined)
    (SignatureAppendedComputationGuards.variables earlier Expanded (generatedPair sites beta) (spellings beta))
    (generatedPair sites beta).sort (generatedPair sites beta).degree)

set_option hygiene false in
local notation "Proposed" => SignatureAppendedComputationAssembly.additions earlier sites plans spellings methods

set_option hygiene false in
local notation "ExpandedDomains" => SignatureAppendedDomainAssembly.rawDomains earlier Expanded (companionPlans earlier sites plans)

set_option hygiene false in
local notation "CheckedDomains" => SignatureAppendedComputationAssembly.domainsRead earlier sites plans named spellings methods

set_option hygiene false in
local notation "ProposedRead" => SignatureAppendedComputationGuards.read earlier Expanded (generatedPair sites) spellings methods
  ExpandedDomains CheckedDomains

set_option hygiene false in
local notation "ProposedDomains" => (AdaptiveSequential.scopedAppend earlier Fresh Proposed ProposedRead).scope.domains

set_option hygiene false in
local notation "ProposedCaller" => (ProposedDomains).context (Allocated.appendedOp (Token := Token) Expanded (Before) (Pair).beta)

set_option hygiene false in
local notation "ProposedArguments" => fun slot => ((capturedOperands (printOld := printOld) (printToken := printToken)
  (checked := checked) (selected := selected) (operands := operands) (sites := sites) (position := position)
  (atSite := atSite) (spelling := spellings position) prepared slot).symbolic (Before) (Fresh)).code

/-- The actual append rejects a generated inherited upper when a required
    substituted guard has no proof in the caller's written policy. -/
theorem admit_none_of_unwritten_upper
    (emitted : methods position = emitUpper printOld printToken checked selected operands sites position atSite
      (spellings position) nextHead printJoined tag selectedAt prepared)
    (guard : (earlier.compiled.scope.domains.context selected.val).Guard)
    (unwritten : ¬ AdaptiveGuards.Writer (ProposedCaller) (inheritedQuery earlier Fresh selected.val ProposedArguments guard)) :
    (SignatureAppendedComputationAssembly.request earlier sites plans spellings methods).admit = none := by
  cases found : (SignatureAppendedComputationAssembly.request earlier sites plans spellings methods).admit with
  | none => rfl
  | some accepted =>
    have admits := Option.isSome_of_eq_some found
    have licensed := (SignatureAppendedComputationGuards.admit_iff earlier Expanded (generatedPair sites) spellings methods
      ExpandedDomains CheckedDomains (SignatureAppendedComputationAssembly.copied earlier sites plans named spellings methods)).mp admits
    have upper := licensed.2 position
    rw [emitted] at upper
    have required := (emitUpper_iff printOld printToken checked selected operands sites position atSite (spellings position)
      nextHead printJoined tag selectedAt prepared Proposed ProposedRead).mp upper guard
    exact (unwritten required).elim

theorem admit_none_of_guardfree_caller
    (emitted : methods position = emitUpper printOld printToken checked selected operands sites position atSite
      (spellings position) nextHead printJoined tag selectedAt prepared)
    (guard : (earlier.compiled.scope.domains.context selected.val).Guard)
    (absent : (ProposedCaller).Guard → False) :
    (SignatureAppendedComputationAssembly.request earlier sites plans spellings methods).admit = none :=
  admit_none_of_unwritten_upper printOld printToken checked selected operands sites position atSite nextHead printJoined tag
    selectedAt prepared plans named spellings methods emitted guard (no_writer_of_no_guard (ProposedCaller) absent _)

end ActualAppend

end EmittedMethod

end

end NatCubical.Glue.Sections.SignatureOutputInheritedGuardLicensing
