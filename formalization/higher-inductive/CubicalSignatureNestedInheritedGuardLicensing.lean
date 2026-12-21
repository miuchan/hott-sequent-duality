import CubicalSignatureNestedInheritedOperands
import CubicalSignatureOutputInheritedGuardLicensing

namespace NatCubical.Glue.Sections.SignatureNestedInheritedGuardLicensing

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureNestedInheritedOperands (widen)
open SignatureOutputInheritedGuardLicensing (inheritedQuery guards_iff)
open AdaptiveGuards (GuardedSubstitution Writer)
open LedgerIteration

universe m u

noncomputable section

section Local

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token New NewLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  {table : Table SortLabel VarLabel Token New NewLabel} (fresh : Table.Checked sorts table)
  (added : Additions (J := J) earlier.table table)
  (read : NewRead earlier.compiled.headers fresh added sortEq Assembly.classical)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table table sorts (Before) fresh

set_option hygiene false in
local notation "Native" => (AdaptiveSequential.scopedAppend earlier fresh added read).scope.domains

set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → earlier.Root ⊕ New)

set_option hygiene false in
local notation "Tagged" => Table.oldTyped earlier.table table sorts (Before) fresh

variable {arity : Arity J} (caller : Signature.Context (Joined).signature arity)

set_option hygiene false in
local notation "Retag" => OperationReindex.code (Joined).signature (OldRoot)

set_option hygiene false in
local notation "OldGuards" op:arg => (earlier.compiled.scope.domains.context op).Guard

/-- Each inherited call retains its original checked guard family and
    substitutes the very same widened codes that occur in the method. -/
def Requirements : ∀ {i d}, Signature.Code (Before).signature arity.scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ child => Requirements child
  | _, _, .project _ child => Requirements child
  | _, _, .apply op arguments => (∀ slot, Requirements (arguments slot)) ∧
    ∀ guard : OldGuards op, Writer caller (inheritedQuery earlier fresh op (fun slot => Retag (arguments slot)) guard)

/-- At a retagged root call the decoded assignment has precisely the
    operands occurring in its source, recursively widened by `Retag`. -/
theorem root_assignment_iff (op : (Before).signature.Operation)
    (arguments : Signature.Code.Substitution (Before).signature ((Before).signature.head op).inputs.scope arity.scope) :
    (Retag (Signature.Code.apply op arguments)).Licensed (Native) C (Writer caller) ↔
      ∃ actual : GuardedSubstitution (C := C) (Native) ((Native).context (Tagged op)) caller,
        actual.values = fun slot => Retag (arguments slot) :=
  GuardedSubstitution.licensed_call_iff (domains := Native) (after := caller) (op := Tagged op) _

/-- Native licensing is exact for the entire inherited structural tree.
    The guard premises at every node come from the earlier accepted scope. -/
theorem retag_licensed_iff {i d} (term : Signature.Code (Before).signature arity.scope i d) :
    (Retag term).Licensed (Native) C (Writer caller) ↔ Requirements earlier fresh caller term := by
  induction term with
  | var slot => exact ⟨fun _ => True.intro, fun _ => .var slot⟩
  | restrict face child ih =>
    constructor
    · intro licensed
      cases licensed with
      | restrict _ step => exact ih.mp step
    · intro required
      exact .restrict face (ih.mpr required)
  | project arrow child ih =>
    constructor
    · intro licensed
      cases licensed with
      | project _ step => exact ih.mp step
    · intro required
      exact .project arrow (ih.mpr required)
  | apply op arguments ih =>
    let values := fun slot => Retag (arguments slot)
    have assignment := root_assignment_iff earlier fresh added read caller op arguments
    have gate := guards_iff earlier fresh added read op values (Writer caller)
    constructor
    · intro licensed
      obtain ⟨supplied, same⟩ := assignment.mp licensed
      change supplied.values = values at same
      have children : ∀ slot, (values slot).Licensed (Native) C (Writer caller) := same ▸ supplied.licenses
      exact ⟨fun slot => (ih slot).mp (children slot), gate.mp (same ▸ supplied.premises)⟩
    · rintro ⟨children, oldGuard⟩
      exact .apply (Tagged op) values (fun slot => (ih slot).mpr (children slot)) (gate.mpr oldGuard)

theorem widen_licensed_iff {names : Names VarLabel arity.scope.Variable} {i d}
    (term : Symbolic (Before) names i d) :
    (widen fresh term).code.Licensed (Native) C (Writer caller) ↔ Requirements earlier fresh caller term.code :=
  retag_licensed_iff earlier fresh added read caller term.code

/-- Align the result of the same widened term with the generated site's
    result sort and cube degree. -/
def widenAt {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable} {first next : J.Obj × Nat}
    (grade : first = next) (term : Symbolic (Before) names first.1 first.2) : Symbolic (Joined) names next.1 next.2 :=
  cast (congrArg (fun result : J.Obj × Nat => Symbolic (Joined) names result.1 result.2) grade) (widen fresh term)

theorem widenAt_licensed_iff {names : Names VarLabel arity.scope.Variable} {first next : J.Obj × Nat}
    (grade : first = next) (term : Symbolic (Before) names first.1 first.2) :
    (widenAt earlier fresh grade term).code.Licensed (Native) C (Writer caller) ↔ Requirements earlier fresh caller term.code := by
  cases grade
  exact widen_licensed_iff earlier fresh added read caller term

/-- A path into a structural method ends at a specific unprovable
    substituted guard of an earlier selected operation. -/
inductive MissingGuard : ∀ {i d}, Signature.Code (Before).signature arity.scope i d → Prop where
  | restrict {i d e} (face : BoundSides.CubeSub d e) {child : Signature.Code (Before).signature arity.scope i d} :
      MissingGuard child → MissingGuard (.restrict face child)
  | project {i k d} (arrow : J.Hom i k) {child : Signature.Code (Before).signature arity.scope i d} :
      MissingGuard child → MissingGuard (.project arrow child)
  | argument {op : (Before).signature.Operation}
      {arguments : Signature.Code.Substitution (Before).signature ((Before).signature.head op).inputs.scope arity.scope}
      (slot : ((Before).signature.head op).inputs.scope.Variable) : MissingGuard (arguments slot) → MissingGuard (.apply op arguments)
  | guard {op : (Before).signature.Operation}
      {arguments : Signature.Code.Substitution (Before).signature ((Before).signature.head op).inputs.scope arity.scope}
      (guard : OldGuards op) :
      (¬ Writer caller (inheritedQuery earlier fresh op (fun slot => Retag (arguments slot)) guard)) →
      MissingGuard (.apply op arguments)

theorem MissingGuard.not_requirements {i d} {term : Signature.Code (Before).signature arity.scope i d}
    (missing : MissingGuard earlier fresh caller term) : ¬ Requirements earlier fresh caller term := by
  induction missing with
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | argument slot _ ih => exact fun found => ih (found.1 slot)
  | guard guard absent => exact fun found => absent (found.2 guard)

theorem missingGuard_iff {i d} (term : Signature.Code (Before).signature arity.scope i d) :
    MissingGuard earlier fresh caller term ↔ ¬ Requirements earlier fresh caller term := by
  refine ⟨fun missing => MissingGuard.not_requirements earlier fresh caller missing, ?_⟩
  classical
  induction term with
  | var _ => exact fun missing => (missing True.intro).elim
  | restrict face _ ih => exact fun missing => .restrict face (ih missing)
  | project arrow _ ih => exact fun missing => .project arrow (ih missing)
  | apply op arguments ih =>
    intro missing
    by_cases children : ∀ slot, Requirements earlier fresh caller (arguments slot)
    · obtain ⟨guard, fails⟩ := Classical.not_forall.mp (fun direct => missing ⟨children, direct⟩)
      exact .guard guard fails
    · obtain ⟨slot, fails⟩ := Classical.not_forall.mp children
      exact .argument slot (ih slot fails)

theorem widen_unlicensed {names : Names VarLabel arity.scope.Variable} {i d}
    (term : Symbolic (Before) names i d) (missing : MissingGuard earlier fresh caller term.code) :
    ¬ (widen fresh term).code.Licensed (Native) C (Writer caller) :=
  fun found => MissingGuard.not_requirements earlier fresh caller missing
    ((widen_licensed_iff earlier fresh added read caller term).mp found)

end Local

section ActualAppend

open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureAppendedDomainAssembly (DomainPlan JoinedTable companionPlans)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

set_option hygiene false in
local notation "Expanded" => withCompanions sites

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

variable (plans : ∀ index, DomainPlan (sorts := sorts) (JoinedTable (Token := Token) earlier Expanded)
    (sites index).context (sites index).parameters)
  (named : ∀ address, (((companionPlans earlier sites plans) address).named (Joined)).Checked)
  (spellings : ∀ beta, NamesAtBeta (Token := Token) Expanded (generatedPair sites beta))
  (methods : ∀ beta, Symbolic (Joined)
    (SignatureAppendedComputationGuards.variables earlier Expanded (generatedPair sites beta) (spellings beta))
    (generatedPair sites beta).sort (generatedPair sites beta).degree)
  (position : BetaSites sites)

set_option hygiene false in
local notation "Pair" => generatedPair sites position

set_option hygiene false in
local notation "Variables" => SignatureAppendedComputationGuards.variables earlier Expanded (Pair) (spellings position)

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
local notation "Caller" => (ProposedDomains).context (Allocated.appendedOp (Token := Token) Expanded (Before) (Pair).beta)

/-- Rejection at any nested inherited guard blocks the very same
    adaptive request, even when its root guard itself is supported. -/
theorem admit_none_of_nested_guard {grade : J.Obj × Nat}
    (alignment : grade = ((Pair).sort, (Pair).degree)) (term : Symbolic (Before) Variables grade.1 grade.2)
    (emitted : methods position = widenAt earlier Fresh alignment term)
    (missing : MissingGuard earlier Fresh (Caller) term.code) :
    (SignatureAppendedComputationAssembly.request earlier sites plans spellings methods).admit = none := by
  cases found : (SignatureAppendedComputationAssembly.request earlier sites plans spellings methods).admit with
  | none => rfl
  | some accepted =>
    have licenses := (SignatureAppendedComputationGuards.admit_iff earlier Expanded (generatedPair sites) spellings methods
      ExpandedDomains CheckedDomains (SignatureAppendedComputationAssembly.copied earlier sites plans named spellings methods)).mp
        (Option.isSome_of_eq_some found)
    have upper := licenses.2 position
    rw [emitted] at upper
    exact (MissingGuard.not_requirements earlier Fresh (Caller) missing
      ((widenAt_licensed_iff earlier Fresh Proposed ProposedRead (Caller) alignment term).mp upper)).elim

end ActualAppend

end

end NatCubical.Glue.Sections.SignatureNestedInheritedGuardLicensing
