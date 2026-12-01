import CubicalSignatureIndexedRawMergePolicy

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open Signature LedgerIteration ConstructorCharts DeclarativeRaw
open DeclarativeRaw.Named (Names)
open GuardTransitivity.Local (PrefixSupport)
open FiniteAppendTower (Stage Step)
open AppendCommutation (typedContext)
open PolicyConstruction (widenSupport narrowTest widened_comparison_availability)

universe m

namespace IndexedRawMerge

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

section TypedWidening

variable {O N OL NL : Type m}
  {old : Table SortLabel VarLabel Token O OL} {fresh : Table SortLabel VarLabel Token N NL}
  (before : Table.Checked sorts old) (after : Table.Checked sorts fresh)

set_option hygiene false in
local notation "Combined" => (Table.appendChecked old fresh sorts before after).signature

private theorem widened_term_reindex {scope : DemandScope.{m,m,m} J} {i d}
    (value : DemandTerm (before.signature.profile C) scope i d) :
    widenedTerm before after C value = OperationReindex.term Combined (Sum.inl : O → O ⊕ N) C value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih =>
    exact congrArg (DemandTerm.call (R := (Combined).profile C) ⟨Sum.inl op.1, op.2⟩) (funext ih)

theorem widened_test_reindex {scope : DemandScope.{m,m,m} J}
    (query : DemandTest (before.signature.profile C) scope) :
    widenedTest before after C query = OperationReindex.test Combined (Sum.inl : O → O ⊕ N) C query := by
  cases query with
  | defined value => exact congrArg DemandTest.defined (widened_term_reindex before after value)
  | equal lhs rhs =>
    exact (congrArg (fun left => DemandTest.equal left (widenedTerm before after C rhs))
      (widened_term_reindex before after lhs)).trans
      (congrArg (DemandTest.equal _) (widened_term_reindex before after rhs))

/-- Comparison in a widened old support is available exactly on some
    translated source query whose own comparison was available. -/
theorem widened_available_origin {arity : Arity J} {ctx : Context before.signature arity}
    (support : PrefixSupport C ctx) (query : DemandTest ((Combined).profile C) arity.scope) :
    ((widenSupport before after Assembly.classical Assembly.classical_complete support).comparison query).isSome →
      ∃ original : DemandTest (before.signature.profile C) arity.scope,
        widenedTest before after C original = query ∧ (support.comparison original).isSome := by
  intro available
  cases read : narrowTest before after Assembly.classical query with
  | none =>
    unfold widenSupport at available
    dsimp only at available
    rw [read] at available
    cases available
  | some original =>
    exact ⟨original.original, original.exact,
      (widened_comparison_availability before after Assembly.classical Assembly.classical_complete support original.original).symm.trans
        (original.exact.symm ▸ available)⟩

end TypedWidening

private theorem term_compose (base : Signature J) {M L : Type m}
    (first : M → base.Constructor) (next : L → M) {scope : DemandScope.{m,m,m} J} {i d}
    (value : DemandTerm ((OperationReindex.indexed base (first ∘ next)).profile C) scope i d) :
    OperationReindex.term base first C (OperationReindex.term (OperationReindex.indexed base first) next C value) =
      OperationReindex.term base (first ∘ next) C value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih => exact congrArg (DemandTerm.call (R := base.profile C)
      (OperationReindex.operation base (first ∘ next) op)) (funext ih)

theorem test_compose (base : Signature J) {M L : Type m} (first : M → base.Constructor) (next : L → M)
    {scope : DemandScope.{m,m,m} J} (query : DemandTest ((OperationReindex.indexed base (first ∘ next)).profile C) scope) :
    OperationReindex.test base first C (OperationReindex.test (OperationReindex.indexed base first) next C query) =
      OperationReindex.test base (first ∘ next) C query := by
  cases query with
  | defined term => exact congrArg DemandTest.defined (term_compose base first next term)
  | equal lhs rhs =>
    exact (congrArg (fun left => DemandTest.equal left (OperationReindex.term base first C
          (OperationReindex.term (OperationReindex.indexed base first) next C rhs))) (term_compose base first next lhs)).trans
      (congrArg (DemandTest.equal _) (term_compose base first next rhs))

section Retag

variable {L M : Type m} {first next : L → Declaration J} (same : first = next)

private def castContext {arity : Arity J} (ctx : Context (Signature.mk L first) arity) :
    Context (Signature.mk L next) arity :=
  cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) ctx

private def castTest {scope : DemandScope.{m,m,m} J}
    (query : DemandTest ((Signature.mk L first).profile C) scope) :
    DemandTest ((Signature.mk L next).profile C) scope :=
  cast (congrArg (fun declare => DemandTest ((Signature.mk L declare).profile C) scope) same) query

private def castSupport {arity : Arity J} {ctx : Context (Signature.mk L first) arity}
    (support : PrefixSupport C ctx) : PrefixSupport C (castContext same ctx) := by
  cases same
  exact support

private theorem cast_support_basis {arity : Arity J} {ctx : Context (Signature.mk L first) arity}
    (support : PrefixSupport C ctx) :
    (castSupport same support).basis = support.basis.map (castTest same) := by
  cases same
  exact (List.map_id _).symm

private theorem cast_support_available {arity : Arity J} {ctx : Context (Signature.mk L first) arity}
    (support : PrefixSupport C ctx) (query : DemandTest ((Signature.mk L next).profile C) arity.scope) :
    ((castSupport same support).comparison query).isSome →
      ∃ source, castTest same source = query ∧ (support.comparison source).isSome := by
  cases same
  intro available
  exact ⟨query, rfl, available⟩

private theorem cast_test_reindex (pick : M → L) {scope : DemandScope.{m,m,m} J}
    (query : DemandTest ((OperationReindex.indexed (Signature.mk L first) pick).profile C) scope) :
    castTest same (OperationReindex.test (Signature.mk L first) pick C query) =
      OperationReindex.test (Signature.mk L next) pick C (castTest (congrArg (fun declarations => declarations ∘ pick) same) query) := by
  cases same
  rfl

private abbrev PolicyContext (sig : Signature J) (arity : Arity J) := Σ ctx : Context sig arity, PrefixSupport C ctx

private def policyAt {sig : Signature J} (doms : Signature.Domains sig) (policy : Named.Source.GuardPolicy (sig := sig) C)
    (op : sig.Operation) : PolicyContext (C := C) sig (sig.head op).inputs :=
  ⟨doms.context op, policy.law op (doms.context op)⟩

private def moveOp (op : (Signature.mk L first).Operation) : (Signature.mk L next).Operation :=
  ⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩

private theorem policyData_cast
    (doms : Signature.Domains (Signature.mk L first)) (policy : Named.Source.GuardPolicy (sig := Signature.mk L first) C)
    (op : (Signature.mk L first).Operation) {arity : Arity J}
    (oldType : ((Signature.mk L first).head op).inputs = arity)
    (newType : ((Signature.mk L next).head (moveOp same op)).inputs = arity) :
    cast (congrArg (PolicyContext (C := C) (Signature.mk L next)) newType)
      (policyAt (congrArg (Signature.mk L) same ▸ doms) (congrArg (Signature.mk L) same ▸ policy) (moveOp same op)) =
      cast (congrArg (fun declare => PolicyContext (C := C) (Signature.mk L declare) arity) same)
        (cast (congrArg (PolicyContext (C := C) (Signature.mk L first)) oldType) (policyAt doms policy op)) := by
  cases same
  rfl

private theorem cast_policy_at_fixed_arity {arity : Arity J}
    (ctx : Context (Signature.mk L first) arity) (support : PrefixSupport C ctx) :
    cast (congrArg (fun declare => PolicyContext (C := C) (Signature.mk L declare) arity) same) ⟨ctx, support⟩ =
      ⟨castContext same ctx, castSupport same support⟩ := by
  cases same
  rfl

end Retag

variable {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

open PointwiseCompiler (headers)

set_option hygiene false in
local notation "Common" => earlier.compiled.headers
set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts Common Fresh
set_option hygiene false in
local notation "View(" b ")" => branchView branches b
set_option hygiene false in
local notation "Lift(" b ")" => jointRoot branches b
set_option hygiene false in
local notation "OriginalPolicy" => earlier.policy Common
set_option hygiene false in
local notation "Solved" => Assembly.classical_complete
set_option hygiene false in
local notation "Solver" => Assembly.classical
set_option hygiene false in
local notation "JointPolicy" => (canonicalRequest branches).joinedPolicy (Joined)

private theorem declare_eq (branch : I) : (branches branch).next.signature.declare = (View(branch)).declare :=
  eq_of_heq (Signature.mk.inj (read_branch_signature branches branch)).2

private theorem cast_ctx_reindex {L M : Type m} {first next : L → Declaration J} (same : first = next)
    (lookup : M → L) {arity : Arity J}
    (typed : Context (OperationReindex.indexed (Signature.mk L first) lookup) arity) :
    castContext same (OperationReindex.context (Signature.mk L first) lookup typed) =
      OperationReindex.context (Signature.mk L next) lookup
        (castContext (congrArg (fun declare => declare ∘ lookup) same) typed) := by
  cases same
  rfl

private theorem old_test_square (branch : I) {scope : DemandScope.{m,m,m} J}
    (query : DemandTest (earlier.signature.profile C) scope) :
    OperationReindex.test (Joined).signature (Lift(branch)) C
      (castTest (declare_eq branches branch) (widenedTest Common (branches branch).headers C query)) =
      widenedTest Common Fresh C query := by
  let oldLookup : earlier.Root → earlier.Root ⊕ (branches branch).Root := Sum.inl
  have casted : castTest (declare_eq branches branch) (widenedTest Common (branches branch).headers C query) =
      OperationReindex.test (View(branch)) oldLookup C query :=
    (congrArg (castTest (declare_eq branches branch)) (widened_test_reindex Common (branches branch).headers query)).trans
      (cast_test_reindex (declare_eq branches branch) oldLookup query)
  exact (congrArg (OperationReindex.test (Joined).signature (Lift(branch)) C) casted).trans
    ((test_compose (Joined).signature (Lift(branch)) oldLookup query).trans (widened_test_reindex Common Fresh query).symm)

private theorem old_context_square (branch : I) {arity : Arity J} (ctx : Context earlier.signature arity) :
    OperationReindex.context (Joined).signature (Lift(branch))
      (castContext (declare_eq branches branch) (typedContext Common (branches branch).headers ctx)) =
      typedContext Common Fresh ctx := by
  let oldLookup : earlier.Root → earlier.Root ⊕ (branches branch).Root := Sum.inl
  have casted : castContext (declare_eq branches branch) (typedContext Common (branches branch).headers ctx) =
      OperationReindex.context (View(branch)) oldLookup ctx :=
    (congrArg (castContext (declare_eq branches branch))
      (AppendCommutation.typedContext_eq_operationReindex Common (branches branch).headers ctx)).trans
      (cast_ctx_reindex (declare_eq branches branch) oldLookup ctx)
  exact (congrArg (OperationReindex.context (Joined).signature (Lift(branch))) casted).trans
    ((OperationReindex.context_compose (Joined).signature (Lift(branch)) oldLookup ctx).trans
      (AppendCommutation.typedContext_eq_operationReindex Common Fresh ctx).symm)

private theorem old_law_data (branch : I) (op : earlier.signature.Operation) :
    let chosen : (View(branch)).Operation := ⟨Sum.inl op.1, op.2⟩
    let oldContext := earlier.written.domains.context op
    let widenedContext := typedContext Common (branches branch).headers oldContext
    let widenedPolicy := widenSupport Common (branches branch).headers Solver Solved
      ((OriginalPolicy).law op oldContext)
    policyAt (branchDomains branches branch) (branchPolicy branches branch) chosen =
      ⟨castContext (declare_eq branches branch) widenedContext, castSupport (declare_eq branches branch) widenedPolicy⟩ := by
  let source := branches branch
  let selected : source.next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let oldContext := earlier.written.domains.context op
  let widenedContext := typedContext Common source.headers oldContext
  let expansion := widenSupport Common source.headers Solver Solved
    ((OriginalPolicy).law op oldContext)
  have sameContext : source.next.written.domains.context selected = widenedContext :=
    (source.original_domain_reindexed op).trans (AppendCommutation.typedContext_eq_operationReindex Common source.headers oldContext).symm
  have sameLaw : (source.next.policy source.next.compiled.headers).law selected widenedContext = expansion :=
    PolicyConstruction.synthesize_old_law Common source.headers Solver Solved OriginalPolicy source.newPolicy op oldContext
  have original : policyAt source.next.compiled.result.named.domains (source.next.policy source.next.compiled.headers) selected =
      (⟨widenedContext, expansion⟩ : PolicyContext (C := C) source.next.signature (earlier.signature.head op).inputs) :=
    (congrArg (fun ctx => (⟨ctx, (source.next.policy source.next.compiled.headers).law selected ctx⟩ :
      PolicyContext (C := C) source.next.signature (earlier.signature.head op).inputs)) sameContext).trans
      (congrArg (Sigma.mk widenedContext) sameLaw)
  let declarationEq := declare_eq branches branch
  have moved := policyData_cast declarationEq source.next.compiled.result.named.domains
    (source.next.policy source.next.compiled.headers) selected rfl rfl
  exact moved.trans ((congrArg (cast (congrArg (fun declare => PolicyContext (C := C)
    (Signature.mk _ declare) (earlier.signature.head op).inputs) declarationEq)) original).trans
    (cast_policy_at_fixed_arity declarationEq widenedContext expansion))

private theorem joint_law_old (op : earlier.signature.Operation)
    (ctx : Context earlier.signature (earlier.signature.head op).inputs) :
    (JointPolicy).law (⟨Sum.inl op.1, op.2⟩ : (Joined).signature.Operation) (typedContext Common Fresh ctx) =
      widenSupport Common Fresh Solver Solved ((OriginalPolicy).law op ctx) :=
  PolicyConstruction.synthesize_old_law Common Fresh Solver Solved OriginalPolicy (canonicalNewPolicy branches) op ctx

private theorem old_support_square (branch : I) {arity : Arity J} {ctx : Context earlier.signature arity}
    (original : PrefixSupport C ctx) :
    OperationReindex.GuardSupport (Joined).signature (Lift(branch))
      (castSupport (declare_eq branches branch) (widenSupport Common (branches branch).headers Solver Solved original))
      (widenSupport Common Fresh Solver Solved original) := by
  let wide := widenSupport Common (branches branch).headers Solver Solved original
  constructor
  · intro query present
    have listed : query ∈ wide.basis.map (castTest (declare_eq branches branch)) :=
      Eq.mp (congrArg (fun basis => query ∈ basis) (cast_support_basis (declare_eq branches branch) wide)) present
    obtain ⟨native, nativePresent, exactNative⟩ := List.mem_map.mp listed
    change native ∈ original.basis.map (widenedTest Common (branches branch).headers C) at nativePresent
    obtain ⟨prior, priorPresent, eqPrior⟩ := List.mem_map.mp nativePresent
    refine List.mem_map.mpr ⟨prior, priorPresent, ?_⟩
    rw [← exactNative, ← eqPrior]
    exact (old_test_square branches branch prior).symm
  · intro query available
    obtain ⟨native, exactNative, nativeAvailable⟩ :=
      cast_support_available (declare_eq branches branch) wide query available
    obtain ⟨prior, exactPrior, offered⟩ := widened_available_origin Common (branches branch).headers original native nativeAvailable
    rw [← exactNative, ← exactPrior, old_test_square branches branch]
    exact (widened_comparison_availability Common Fresh Solver Solved original prior).trans offered

/-- Each actual branch's legacy operation-law support is routed through
    the very same original compiler policy as the canonical batch.
    Both its finite basis and comparison availability commute. -/
theorem canonical_old_law_compatibility : OldLawCompatibility branches := by
  intro branch root choice
  let op : earlier.signature.Operation := ⟨root, choice⟩
  let ctx := earlier.written.domains.context op
  let wideCtx := typedContext Common (branches branch).headers ctx
  let original := (OriginalPolicy).law op ctx
  let prior := widenSupport Common (branches branch).headers Solver Solved original
  let movedCtx := castContext (declare_eq branches branch) wideCtx
  let finalOp : (Joined).signature.Operation := ⟨Sum.inl root, choice⟩
  let reads (data : PolicyContext (C := C) (View(branch)) (earlier.signature.head op).inputs) : Prop :=
    OperationReindex.GuardSupport (Joined).signature (Lift(branch)) data.2
      ((JointPolicy).law finalOp (OperationReindex.context (Joined).signature (Lift(branch)) data.1))
  let first := castSupport (declare_eq branches branch) prior
  let valid (atScope : Context (Joined).signature (earlier.signature.head op).inputs) : Prop :=
    OperationReindex.GuardSupport (Joined).signature (Lift(branch)) first ((JointPolicy).law finalOp atScope)
  have confirmed : valid (typedContext Common Fresh ctx) :=
    Eq.mpr (congrArg (fun support => OperationReindex.GuardSupport (Joined).signature (Lift(branch)) first support)
      (joint_law_old branches op ctx)) (old_support_square branches branch original)
  have ready : reads ⟨movedCtx, first⟩ :=
    Eq.mpr (congrArg valid (old_context_square branches branch ctx)) confirmed
  exact Eq.mpr (congrArg reads (old_law_data branches branch op)) ready


/-- A protected rejected original query cannot simultaneously receive
    transport from a branch that certifies the same widened query. -/
theorem protected_prefix_obstruction (branch : I) {arity : Arity J}
    (branchContext : Context (View(branch)) arity) (oldContext : Context earlier.signature arity)
    (sameContext : OperationReindex.context (Joined).signature (Lift(branch)) branchContext =
      typedContext Common Fresh oldContext)
    (branchQuery : DemandTest ((View(branch)).profile C) arity.scope)
    (oldQuery : DemandTest (earlier.signature.profile C) arity.scope)
    (sameQuery : OperationReindex.test (Joined).signature (Lift(branch)) C branchQuery = widenedTest Common Fresh C oldQuery)
    (compared : (((OriginalPolicy).earlier oldContext).comparison oldQuery).isSome)
    (rejected : ¬ ((OriginalPolicy).earlier oldContext).CertifiedQuery oldQuery)
    (certified : ((branchPolicy branches branch).earlier branchContext).CertifiedQuery branchQuery) :
    ¬ OperationReindex.GuardSupport (Joined).signature (Lift(branch)) ((branchPolicy branches branch).earlier branchContext)
      ((JointPolicy).earlier (OperationReindex.context (Joined).signature (Lift(branch)) branchContext)) := by
  intro covers
  have accepted := OperationReindex.GuardSupport.certified (Joined).signature (Lift(branch))
    ((branchPolicy branches branch).earlier branchContext)
    ((JointPolicy).earlier (OperationReindex.context (Joined).signature (Lift(branch)) branchContext)) covers branchQuery certified
  have same := Eq.mp (congrArg (fun context : Context (Joined).signature arity =>
    ((JointPolicy).earlier context).CertifiedQuery (OperationReindex.test (Joined).signature (Lift(branch)) C branchQuery))
      sameContext) accepted
  exact rejected ((canonical_old_protected branches oldContext oldQuery compared).mp
    (Eq.mp (congrArg (((JointPolicy).earlier (typedContext Common Fresh oldContext))).CertifiedQuery sameQuery) same))

theorem canonical_compiler_replay_without_old_law_witness
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches)
    (sharedPrefixes : SharedPrefixAvailability branches) :
    let request := canonicalRequest branches
    let reads := synthesizeReadings branches (policy := canonicalNewPolicy branches)
      (overlaps := canonicalShared branches) (coverage := .previouslyCompared)
    let prefixes := synthesized_prefix_support branches finitePrefixes sharedPrefixes
    let laws := synthesized_law_support branches finiteLaws (canonical_old_law_compatibility branches)
    let guards := (demands_iff_remaining branches (request.assemble reads)).mpr
      (remaining_of_branch_support branches prefixes laws)
    ProfileCompiler.Independent.check request.written sortEq Solver request.joinedPolicy =
      some (accepted branches reads guards).next.compiled :=
  canonical_compiler_replay branches finitePrefixes finiteLaws sharedPrefixes (canonical_old_law_compatibility branches)

end IndexedRawMerge

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
