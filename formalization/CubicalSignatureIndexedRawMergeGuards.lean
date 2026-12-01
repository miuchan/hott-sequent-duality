import CubicalSignatureIndexedRawMergeReadings

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

open Signature LedgerIteration ConstructorCharts
open GuardTransitivity.Local (PrefixSupport)
open DeclarativeRaw
open DemandComparison (Packed)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Source" => indexed base lookup
set_option hygiene false in
local notation "Test" => test base lookup C

section Support

variable {arity : Arity J} {earlier : Context Source arity} {later : Context base arity}
  (before : PrefixSupport C earlier) (after : PrefixSupport C later)

/-- Conditions on the available finite comparisons, independently of
    which applications in a particular constructor body request them. -/
structure GuardSupport where
  premises : ∀ query, query ∈ before.basis → Test query ∈ after.basis
  comparison : ∀ query, (before.comparison query).isSome → (after.comparison (Test query)).isSome

private def movePacked (value : Packed ((Source).profile C) arity.scope) :
    Packed (base.profile C) arity.scope :=
  ⟨value.1, value.2.1, term base lookup C value.2.2⟩

variable (support : GuardSupport base lookup before after)

include support in
private theorem moves_edge {x y : Packed ((Source).profile C) arity.scope}
    (read : (x,y) ∈ GuardTransitivity.edges before.basis) :
    (movePacked base lookup x, movePacked base lookup y) ∈ GuardTransitivity.edges after.basis := by
  obtain ⟨query, present, output⟩ := List.mem_filterMap.mp read
  cases query with
  | defined _ => cases output
  | equal lhs rhs =>
    cases output
    exact List.mem_filterMap.mpr ⟨_, support.premises _ present, rfl⟩

include support in
private theorem moves_path {x y : Packed ((Source).profile C) arity.scope}
    (read : FiniteGuardPaths.Path (GuardTransitivity.Edge before.basis) x y) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge after.basis)
      (movePacked base lookup x) (movePacked base lookup y) := by
  induction read with
  | edge allowed =>
    refine .edge ?_
    rcases allowed with forward | backward
    · exact Or.inl (moves_edge base lookup before after support forward)
    · exact Or.inr (moves_edge base lookup before after support backward)
  | trans _ _ first next => exact .trans first next

include support in
/-- The equality path proof is transported from the old finite basis,
    so no new proof for a particular expanded call is a premise. -/
theorem GuardSupport.certified (query : DemandTest ((Source).profile C) arity.scope)
    (read : before.CertifiedQuery query) : after.CertifiedQuery (Test query) := by
  refine ⟨support.comparison query read.1, ?_⟩
  cases query with
  | defined child => exact support.premises _ read.2
  | equal lhs rhs => exact moves_path base lookup before after support read.2

end Support

variable (oldDomains : Domains Source) (newDomains : Domains base)
  (domains : ∀ op, newDomains.context (operation base lookup op) = context base lookup (oldDomains.context op))

include domains in
/-- Local checking is preserved by typed slot reindexing and support
    inclusion, including actual infinitary application premises. -/
theorem codeConditions {arity : Arity J} {earlier : Context Source arity} {later : Context base arity}
    (before : PrefixSupport C earlier) (after : PrefixSupport C later)
    (support : GuardSupport base lookup before after)
    {i d} (body : Code Source arity.scope i d) (accepted : LocalCode.Conditions oldDomains before body) :
    LocalCode.Conditions newDomains after (code base lookup body) :=
  (LocalCode.licensed_iff newDomains after _).mp
    (licensed base lookup oldDomains newDomains domains
      (fun query checked => GuardSupport.certified base lookup before after support query checked)
      ((LocalCode.licensed_iff oldDomains before body).mpr accepted))

/-- Earlier dependent contexts at which the written plan can ask a
    local comparison question. -/
inductive GuardPrefix {arity : Arity J} (earlier : Context Source arity) :
    ∀ {later : Arity J}, Context Source later → Prop where
  | immediate {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (fields : ∀ slot, Option (IndexAt Source arity.scope (sort slot) (cube slot))) :
      GuardPrefix earlier (.extend earlier fields)
  | step {bound : Arity J} {context : Context Source bound}
      {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (fields : ∀ slot, Option (IndexAt Source bound.scope (sort slot) (cube slot))) :
      GuardPrefix earlier context → GuardPrefix earlier (.extend context fields)

variable (before : DeclarativeRaw.Named.Source.GuardPolicy (sig := Source) C)
  (after : DeclarativeRaw.Named.Source.GuardPolicy (sig := base) C)

include domains in
theorem prefixConditions {arity : Arity J} (written : Context Source arity)
    (covers : ∀ {prior : Arity J} (earlier : Context Source prior), GuardPrefix base lookup earlier written →
      GuardSupport base lookup (before.earlier earlier) (after.earlier (context base lookup earlier)))
    (accepted : PrefixPlan.Conditions oldDomains (before.planPrefix written)) :
    PrefixPlan.Conditions newDomains (after.planPrefix (context base lookup written)) := by
  induction written with
  | empty => exact True.intro
  | @extend previous I sort cube earlier fields ih =>
    refine ⟨ih (fun preceding present => covers preceding (.step fields present)) accepted.1, ?_⟩
    intro tag
    let oldTag : {i // (fields i).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    let oldIndex := (fields oldTag.val).get oldTag.property
    have same : ((fields tag.val).map (index base lookup)).get tag.property =
        index base lookup oldIndex := Option.get_map
    change LocalCode.Conditions newDomains (after.earlier (context base lookup earlier))
      (((fields tag.val).map (index base lookup)).get tag.property).expected
    rw [same]
    exact codeConditions base lookup oldDomains newDomains domains _ _
      (covers earlier (.immediate fields)) oldIndex.expected (accepted.2 oldTag)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts DeclarativeRaw
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers headers_exact)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "CommonHeader" => earlier.compiled.headers
set_option hygiene false in
local notation "Prepared" => jointHeaders branches
set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts CommonHeader Fresh

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  {overlaps : SharedPolicy.SharedSupport CommonHeader Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy CommonHeader)} {coverage : SharedPolicy.Coverage}

set_option hygiene false in
local notation "Request" => request branches policy overlaps coverage
set_option hygiene false in
local notation "ScopeType" =>
  ScopedPackage CommonHeader (Request).header (Request).additions sortEq Assembly.classical earlier.body
set_option hygiene false in
local notation "Normalized" => (Request).assemble
  (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))

private theorem chosen_header : (Fresh) = Prepared :=
  headers_exact (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches)) Prepared

def jointRoot (branch : I) : (branches branch).next.signature.Constructor → (Joined).signature.Constructor
  | .inl original => .inl original
  | .inr root => .inr ⟨branch, root⟩

noncomputable abbrev branchView (branch : I) := OperationReindex.indexed (Joined).signature (jointRoot branches branch)

theorem read_branch_signature (branch : I) : (branches branch).next.signature = branchView branches branch := by
  unfold branchView
  rw [chosen_header branches]
  exact (prepared_agreement branches branch).signature_eq

private def castDomains {first next : Signature J} (same : first = next) (domains : Signature.Domains first) : Signature.Domains next :=
  same ▸ domains

private def castPolicy {first next : Signature J} (same : first = next)
    (policy : Named.Source.GuardPolicy (sig := first) C) : Named.Source.GuardPolicy (sig := next) C :=
  same ▸ policy

noncomputable def branchDomains (branch : I) : Signature.Domains (branchView branches branch) :=
  castDomains (read_branch_signature branches branch) (branches branch).next.compiled.result.named.domains

noncomputable def branchPolicy (branch : I) : Named.Source.GuardPolicy (sig := branchView branches branch) C :=
  castPolicy (read_branch_signature branches branch) ((branches branch).next.policy (branches branch).next.compiled.headers)

private theorem cast_prefix_conditions {first next : Signature J} (same : first = next)
    (domains : Signature.Domains first) (policy : Named.Source.GuardPolicy (sig := first) C)
    (accepted : ∀ op, PrefixPlan.Conditions domains (policy.planPrefix (domains.context op))) :
    ∀ op, PrefixPlan.Conditions (castDomains same domains)
      ((castPolicy same policy).planPrefix ((castDomains same domains).context op)) := by
  cases same
  exact accepted

theorem older_prefix_conditions (branch : I) (op : (branchView branches branch).Operation) :
    PrefixPlan.Conditions (branchDomains branches branch)
      ((branchPolicy branches branch).planPrefix ((branchDomains branches branch).context op)) :=
  cast_prefix_conditions (read_branch_signature branches branch) _ _ (branches branch).next.compiled.result.guards.1 op

theorem added_occurs_on_branch (op : (Request).header.signature.Operation) :
    ∃ (i : I) (source : (branchView branches i).Operation),
      OperationReindex.operation (Joined).signature (jointRoot branches i) source =
        newTyped CommonHeader (Request).header op := by
  revert op
  let chosen := Fresh
  have prepare : chosen = Prepared := chosen_header branches
  change ∀ op : chosen.signature.Operation, ∃ (i : I)
    (source : (OperationReindex.indexed (Table.appendChecked earlier.table (table branches) sorts CommonHeader chosen).signature
      (jointRoot branches i)).Operation),
      OperationReindex.operation (Table.appendChecked earlier.table (table branches) sorts CommonHeader chosen).signature
        (jointRoot branches i) source = newTyped CommonHeader chosen op
  rw [prepare]
  rintro ⟨⟨branch, root⟩, choice⟩
  exact ⟨branch, ⟨Sum.inr root, choice⟩, rfl⟩


private theorem header_agreement_after
    (header : Table.Checked sorts (table branches)) (same : header = Prepared) (block : I) :
    HeaderInclusion.Agreement (branches block).next.compiled.headers
      (Table.appendChecked earlier.table (table branches) sorts CommonHeader header)
      (jointRoot branches block) (branchLabel branches block) (branches block).next.table.names
      (prepared_name_lookup branches block) (branchInclusion branches block) := by
  cases same
  exact prepared_agreement branches block

section ScopedDomains

variable {Old New OL NL : Type m}
  {firstTable : Table SortLabel VarLabel Token Old OL} {nextTable : Table SortLabel VarLabel Token New NL}
  {oldHeader : Table.Checked sorts firstTable} {newHeader : Table.Checked sorts nextTable}
  {root : Old → New} {label : OL → NL} {names : Names OL Old}
  {lookup : ∀ name, nextTable.names.lookup (label name) = (names.lookup name).map root}
  {included : RawInclusion firstTable nextTable}
  (alignment : HeaderInclusion.Agreement oldHeader newHeader root label names lookup included)
  {oldBody : Body (J := J) firstTable} {newBody : Body (J := J) nextTable}
  {oldNamed : Named.Source VarLabel oldHeader.names} {newNamed : Named.Source VarLabel newHeader.names}
  (oldRead : oldBody.lower oldHeader sortEq Assembly.classical = some oldNamed)
  (newRead : newBody.lower newHeader sortEq Assembly.classical = some newNamed)
  (originalScope : oldNamed.Scoped) (targetScope : newNamed.Scoped)

include oldRead newRead in
private theorem scoped_domain (op : (OperationReindex.indexed newHeader.signature root).Operation)
    (rawEq : HEq (newBody.arguments (newHeader.rawOperation (OperationReindex.operation newHeader.signature root op)))
      (included.domains (oldBody.arguments
        (oldHeader.rawOperation (cast (congrArg Signature.Operation alignment.signature_eq.symm) op))))) :
    targetScope.domains.context (OperationReindex.operation newHeader.signature root op) =
      OperationReindex.context newHeader.signature root
        ((castDomains alignment.signature_eq originalScope.domains).context op) := by
  rcases alignment with ⟨same, read, includedEq⟩
  subst firstTable
  dsimp only [cast_eq, RawInclusion.retagSource] at read includedEq
  subst oldHeader included
  let initial := HeaderInclusion.checked newHeader names root
  let current := OperationReindex.operation newHeader.signature root op
  let parsed := oldBody.arguments (initial.rawOperation op)
  let widened := (HeaderInclusion.rawInclusion (target := nextTable) names root label lookup).domains parsed
  have precise : newBody.arguments (newHeader.rawOperation current) = widened := eq_of_heq rawEq
  obtain ⟨oldArguments, _, oldEach, _, oldExact⟩ := oldBody.lower_exact initial sortEq Assembly.classical oldRead
  obtain ⟨newArguments, _, newEach, _, newExact⟩ := newBody.lower_exact newHeader sortEq Assembly.classical newRead
  subst oldNamed newNamed
  have newest := newEach current
  rw [precise] at newest
  have fit : newHeader.inputFit current = initial.inputFit op := Subsingleton.elim _ _
  have replayed : Domains.lower newHeader sortEq Assembly.classical (initial.inputFit op) widened =
      some (newArguments current) := by
    rw [← fit]
    exact newest
  exact HeaderInclusion.checked_raw_context newHeader names root label lookup sortEq Assembly.classical Assembly.classical_complete
    (initial.inputFit op) parsed (oldEach op) replayed (originalScope.arguments op) (targetScope.arguments current)

end ScopedDomains

private theorem raw_fresh_arguments (branch : I) (raw : (branches branch).next.table.RawOperation)
    (fresh : ∃ root, raw.1 = Sum.inr root) :
    HEq ((Request).written.arguments ((branchInclusion branches branch).apply raw))
        ((branchInclusion branches branch).domains ((branches branch).next.body.arguments raw)) := by
  rcases raw with ⟨root | root, external⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

private theorem fresh_context_on_scope (whole : ScopeType) (branch : I)
    (op : (branchView branches branch).Operation) (fresh : ∃ root, op.1 = Sum.inr root) :
    whole.scope.domains.context (OperationReindex.operation (Joined).signature (jointRoot branches branch) op) =
      OperationReindex.context (Joined).signature (jointRoot branches branch) ((branchDomains branches branch).context op) := by
  let alignment := header_agreement_after branches Fresh (chosen_header branches) branch
  let sourceOp := cast (congrArg Signature.Operation (read_branch_signature branches branch).symm) op
  let raw := (branches branch).next.compiled.headers.rawOperation sourceOp
  have sameRoot : raw.1 = op.1 :=
    (HeaderInclusion.rawOperation_root (branches branch).next.compiled.headers sourceOp).trans
      (HeaderInclusion.castOperation_root_of_signature (read_branch_signature branches branch).symm op)
  obtain ⟨root, isFresh⟩ := fresh
  have rawLookup := alignment.raw_operation_of_view op
  have replay := (HeaderInclusion.body_arguments_heq (Request).written rawLookup).trans
    (raw_fresh_arguments branches branch raw ⟨root, sameRoot.trans isFresh⟩)
  exact scoped_domain alignment (branches branch).next.compiled.bodyRead whole.lowered
    (branches branch).next.compiled.result.named whole.scope op replay

private abbrev ContextData (sig : Signature J) := Σ arity : Arity J, Context sig arity

private def ctxData {sig : Signature J} (doms : Signature.Domains sig) (op : sig.Operation) : ContextData sig :=
  ⟨(sig.head op).inputs, doms.context op⟩

private theorem cast_ctx_data {L : Type m} {before after : L → Declaration J} (same : before = after)
    (doms : Signature.Domains (Signature.mk L before)) (op : (Signature.mk L before).Operation) :
    ctxData (castDomains (congrArg (Signature.mk L) same) doms)
        (⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩) =
      cast (congrArg (fun declare => ContextData (Signature.mk L declare)) same) (ctxData doms op) := by
  cases same
  cases op
  rfl

private theorem cast_ctx_at_arity {L : Type m} {before after : L → Declaration J} (same : before = after)
    {arity : Arity J} (typed : Context (Signature.mk L before) arity) :
    (cast (congrArg (fun declare => ContextData (Signature.mk L declare)) same) ⟨arity, typed⟩) =
      ⟨arity, cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) typed⟩ := by
  cases same
  rfl

private theorem cast_ctx_reindex {L M : Type m} {before after : L → Declaration J} (same : before = after)
    (lookup : M → L) {arity : Arity J}
    (typed : Context (OperationReindex.indexed (Signature.mk L before) lookup) arity) :
    cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same)
        (OperationReindex.context (Signature.mk L before) lookup typed) =
      OperationReindex.context (Signature.mk L after) lookup
        (cast (congrArg (fun declare => Context (OperationReindex.indexed (Signature.mk L declare) lookup) arity)
          same) typed) := by
  cases same
  rfl

private theorem original_branch_context (branch : I) (op : earlier.signature.Operation) :
    (branchDomains branches branch).context (⟨Sum.inl op.1, op.2⟩ : (branchView branches branch).Operation) =
      OperationReindex.context (branchView branches branch) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches branch).Root)
        (earlier.written.domains.context op) := by
  let earlierOp : (branches branch).next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let same := eq_of_heq (Signature.mk.inj (read_branch_signature branches branch)).2
  let arity := (earlier.signature.head op).inputs
  have field := cast_ctx_data same (branches branch).next.compiled.result.named.domains earlierOp
  change (⟨arity, (branchDomains branches branch).context ⟨Sum.inl op.1, op.2⟩⟩ :
      ContextData (branchView branches branch)) =
    cast (congrArg (fun declare => ContextData (Signature.mk (earlier.Root ⊕ (branches branch).Root) declare)) same)
      ⟨arity, (branches branch).next.written.domains.context earlierOp⟩ at field
  let lookup : earlier.Root → earlier.Root ⊕ (branches branch).Root := Sum.inl
  let oldType := earlier.written.domains.context op
  let expanded := OperationReindex.context (branches branch).next.signature lookup oldType
  have replaced : (branches branch).next.written.domains.context earlierOp = expanded :=
    (branches branch).original_domain_reindexed op
  have matched := field.trans
    ((congrArg (fun typed : Context (branches branch).next.signature arity =>
      cast (congrArg (fun declare => ContextData (Signature.mk (earlier.Root ⊕ (branches branch).Root) declare)) same)
        ⟨arity, typed⟩) replaced).trans (cast_ctx_at_arity same expanded))
  have observed := matched.trans (congrArg (Sigma.mk arity) (cast_ctx_reindex same lookup oldType))
  exact eq_of_heq (Sigma.mk.inj observed).2

/-- Every decoded domain of each actual branch is aligned in any
    successful combined scope, even before it has passed guard checks. -/
theorem domains_on_scoped_merge (whole : ScopeType) (branch : I) (op : (branchView branches branch).Operation) :
    whole.scope.domains.context (OperationReindex.operation (Joined).signature (jointRoot branches branch) op) =
      OperationReindex.context (Joined).signature (jointRoot branches branch) ((branchDomains branches branch).context op) := by
  rcases op with ⟨root | root, external⟩
  · let legacy : earlier.signature.Operation := ⟨root, external⟩
    let oldLookup : earlier.Root → earlier.Root ⊕ (branches branch).Root := Sum.inl
    let direct := OperationReindex.context_compose (Joined).signature (jointRoot branches branch)
      oldLookup (earlier.written.domains.context legacy)
    have inherited := AppendCommutation.original_domains CommonHeader Fresh sortEq Assembly.classical Assembly.classical_complete
      earlier.body (Request).additions earlier.compiled.bodyRead whole.lowered earlier.compiled.result.named whole.scope legacy
    exact (inherited.trans (AppendCommutation.typedContext_eq_operationReindex CommonHeader Fresh _)).trans
      (direct.symm.trans (congrArg (OperationReindex.context (Joined).signature (jointRoot branches branch))
        (original_branch_context branches branch legacy).symm))
  · exact fresh_context_on_scope branches whole branch ⟨Sum.inr root, external⟩ ⟨root, rfl⟩

/-- The remaining assumption for prefix transport is support for the
    translated finite comparisons at the actual branch prefixes. -/
def BranchPrefixSupport : Prop :=
  ∀ branch (op : (branchView branches branch).Operation) {arity}
    (prior : Context (branchView branches branch) arity),
    OperationReindex.GuardPrefix (Joined).signature (jointRoot branches branch) prior
      ((branchDomains branches branch).context op) →
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch)
      ((branchPolicy branches branch).earlier prior)
      (((Request).joinedPolicy (Joined)).earlier
        (OperationReindex.context (Joined).signature (jointRoot branches branch) prior))

/-- Independent prefix guard checks replay under actual corresponding
    domains, with only uniform support on reindexed finite queries. -/
theorem added_prefix_conditions (whole : ScopeType) (support : BranchPrefixSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (op : (Request).header.signature.Operation) :
    operation whole (Request).joinedPolicy (newTyped CommonHeader (Request).header op) := by
  obtain ⟨branch, source, exactRoot⟩ := added_occurs_on_branch branches (policy := policy) (overlaps := overlaps)
    (coverage := coverage) op
  have ready := OperationReindex.prefixConditions (Joined).signature (jointRoot branches branch)
    (branchDomains branches branch) whole.scope.domains (domains_on_scoped_merge branches whole branch) (branchPolicy branches branch)
    ((Request).joinedPolicy (Joined)) ((branchDomains branches branch).context source)
    (support branch source) (older_prefix_conditions branches branch source)
  change PrefixPlan.Conditions whole.scope.domains (((Request).joinedPolicy (Joined)).planPrefix
    (whole.scope.domains.context (newTyped CommonHeader (Request).header op)))
  rw [← exactRoot, domains_on_scoped_merge branches whole branch source]
  exact ready


private theorem law_names (whole : ScopeType) (i : J.Obj) (d : Nat) :
    whole.named.IndexLaw i d = (earlier.body.IndexLaw i d ⊕ (Request).additions.IndexLaw i d) := by
  obtain ⟨_, _, _, _, exact⟩ := (Request).written.lower_exact (Request).joined sortEq Assembly.classical whole.lowered
  exact congrArg (fun source => source.IndexLaw i d) exact

private theorem cell_names (whole : ScopeType) :
    whole.named.Identity = (earlier.body.Identity ⊕ (Request).additions.Identity) := by
  obtain ⟨_, _, _, _, exact⟩ := (Request).written.lower_exact (Request).joined sortEq Assembly.classical whole.lowered
  exact congrArg (fun source => source.Identity) exact

def lawTests (whole : ScopeType) : Prop :=
  let plan := whole.scope.plan ((Request).joinedPolicy (Request).joined)
  (∀ (i : J.Obj) (d : Nat) (law : (Request).additions.IndexLaw i d),
    index whole (Request).joinedPolicy ⟨i,d,cast (law_names branches whole i d).symm (Sum.inr law)⟩) ∧
  ∀ name : (Request).additions.Identity,
    let found : whole.named.Identity := cast (cell_names branches whole).symm (Sum.inr name)
    ∀ side : Bool, LocalCode.Conditions plan.shape.domains
      (plan.completeScope (whole.scope.direct.cell found)) (plan.shape.endpoint found side)

/-- Given the policy support for dependent prefixes, only
    the actual indexed-law and endpoint tests remain to be checked. -/
theorem check_iff_law_guards (support : BranchPrefixSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage)) :
    (ProfileCompiler.Independent.check (Request).written sortEq Assembly.classical (Request).joinedPolicy).isSome ↔
      lawTests branches (Normalized) := by
  refine (check_iff_remaining branches (policy := policy) (overlaps := overlaps) (coverage := coverage)).trans ?_
  constructor
  · exact And.right
  · intro laws
    exact ⟨added_prefix_conditions branches (Normalized) support, laws⟩

def BranchLawSupport : Prop :=
  ∀ branch (op : (branchView branches branch).Operation),
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch)
      ((branchPolicy branches branch).law op ((branchDomains branches branch).context op))
      (((Request).joinedPolicy (Joined)).law
        (OperationReindex.operation (Joined).signature (jointRoot branches branch) op)
        (OperationReindex.context (Joined).signature (jointRoot branches branch) ((branchDomains branches branch).context op)))

private def equationConditions {sig : Signature J} (doms : Signature.Domains sig)
    (current : Named.Source.GuardPolicy (sig := sig) C) {i d} (law : Signature.Equation sig i d) : Prop :=
  LocalCode.Conditions doms (current.law law.op (doms.context law.op)) law.result

private theorem retag_equation_conditions {old next : Signature J} (same : old = next)
    (doms : Signature.Domains old) (current : Named.Source.GuardPolicy (sig := old) C)
    {i d} (law : Signature.Equation old i d) (test : equationConditions doms current law) :
    equationConditions (castDomains same doms) (castPolicy same current)
      (cast (congrArg (fun signature => Signature.Equation signature i d) same) law) := by
  cases same
  exact test

private theorem widened_equation_conditions (whole : ScopeType)
    (support : BranchLawSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (branch : I) {i d} (law : Signature.Equation (branchView branches branch) i d)
    (test : equationConditions (branchDomains branches branch) (branchPolicy branches branch) law) :
    equationConditions whole.scope.domains ((Request).joinedPolicy (Joined))
      (OperationReindex.equation (Joined).signature (jointRoot branches branch) law) := by
  unfold equationConditions
  change LocalCode.Conditions whole.scope.domains (((Request).joinedPolicy (Joined)).law
    (OperationReindex.operation (Joined).signature (jointRoot branches branch) law.op)
    (whole.scope.domains.context (OperationReindex.operation (Joined).signature (jointRoot branches branch) law.op)))
    (OperationReindex.code (Joined).signature (jointRoot branches branch) law.result)
  rw [domains_on_scoped_merge branches whole branch law.op]
  exact OperationReindex.codeConditions (Joined).signature (jointRoot branches branch)
    (branchDomains branches branch) whole.scope.domains (domains_on_scoped_merge branches whole branch) _ _
      (support branch law.op) law.result test

private def indexedObservation {sig : Signature J} {H : Type m} {headNames : Names H sig.Operation}
    {named : Named.Source VarLabel headNames} (parsed : named.Scoped) {i d} (indexName : named.IndexLaw i d) :
    Signature.Equation sig i d :=
  HeaderInclusion.indexObservation (parsed.indices ⟨i,d,indexName⟩)

private theorem index_address {Old OL : Type m} {table : Table SortLabel VarLabel Token Old OL}
    {header : Table.Checked sorts table} {body : Body (J := J) table}
    {named : Named.Source VarLabel header.names}
    (read : body.lower header sortEq Assembly.classical = some named) (i : J.Obj) (d : Nat) :
    named.IndexLaw i d = body.IndexLaw i d := by
  obtain ⟨_, _, _, _, same⟩ := body.lower_exact header sortEq Assembly.classical read
  exact congrArg (fun source => source.IndexLaw i d) same

private theorem scoped_index_exact
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {after : Table SortLabel VarLabel Token New NL}
    {first : Table.Checked sorts before} {next : Table.Checked sorts after}
    {root : Old → New} {label : OL → NL} {names : Names OL Old}
    {lookup : ∀ name, after.names.lookup (label name) = (names.lookup name).map root}
    {included : RawInclusion before after}
    (alignment : HeaderInclusion.Agreement first next root label names lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) after}
    {oldNamed : Named.Source VarLabel first.names} {newNamed : Named.Source VarLabel next.names}
    (oldRead : oldBody.lower first sortEq Assembly.classical = some oldNamed)
    (newRead : newBody.lower next sortEq Assembly.classical = some newNamed)
    (old : oldNamed.Scoped) (new : newNamed.Scoped)
    {i d} (oldName : oldBody.IndexLaw i d) (newName : newBody.IndexLaw i d)
    (exactRaw : newBody.index newName = included.equation (oldBody.index oldName)) :
    indexedObservation new (cast (index_address newRead i d).symm newName) =
      OperationReindex.equation next.signature root
        (cast (congrArg (fun sig => Signature.Equation sig i d) alignment.signature_eq)
          (indexedObservation old (cast (index_address oldRead i d).symm oldName))) := by
  obtain ⟨_, oldLaws, _, readOld, sameOld⟩ := oldBody.lower_exact first sortEq Assembly.classical oldRead
  obtain ⟨_, newLaws, _, readNew, sameNew⟩ := newBody.lower_exact next sortEq Assembly.classical newRead
  subst oldNamed newNamed
  have ready := readNew ⟨i, d, newName⟩
  erw [exactRaw] at ready
  exact alignment.index_eq sortEq Assembly.classical Assembly.classical_complete (oldBody.index oldName)
    (readOld ⟨i, d, oldName⟩) ready (old.indices ⟨i,d,oldName⟩) (new.indices ⟨i,d,newName⟩)

theorem added_index_conditions (whole : ScopeType)
    (support : BranchLawSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (i : J.Obj) (d : Nat) (address : (Request).additions.IndexLaw i d) :
    index whole (Request).joinedPolicy ⟨i,d,cast (law_names branches whole i d).symm (Sum.inr address)⟩ := by
  rcases address with ⟨block, name⟩
  let branch := branches block
  let first := branch.next.compiled
  let rawAddress : branch.next.body.IndexLaw i d := Sum.inr name
  let selected := cast (index_address first.bodyRead i d).symm rawAddress
  let actual : (Request).additions.IndexLaw i d := ⟨block, name⟩
  let targetName : whole.named.IndexLaw i d := cast (law_names branches whole i d).symm (Sum.inr actual)
  let oldLaw := indexedObservation first.result.named selected
  have verified : equationConditions first.result.named.domains (branch.next.policy first.headers) oldLaw :=
    first.result.guards.2.1 ⟨i,d,selected⟩
  let alignment := header_agreement_after branches Fresh (chosen_header branches) block
  let input := cast (congrArg (fun signature => Signature.Equation signature i d)
    (read_branch_signature branches block)) oldLaw
  have moved : equationConditions (branchDomains branches block) (branchPolicy branches block) input :=
    retag_equation_conditions (read_branch_signature branches block) _ _ oldLaw verified
  have observed : indexedObservation whole.scope targetName =
      OperationReindex.equation (Joined).signature (jointRoot branches block) input :=
    scoped_index_exact alignment first.bodyRead whole.lowered first.result.named whole.scope
      rawAddress (Sum.inr actual) rfl
  change equationConditions whole.scope.domains ((Request).joinedPolicy (Joined)) (indexedObservation whole.scope targetName)
  rw [observed]
  exact widened_equation_conditions branches whole support block input moved

private def scopedCellObservation {sig : Signature J} {H : Type m} {headNames : Names H sig.Operation}
    {named : Named.Source VarLabel headNames} (parsed : named.Scoped) (name : named.Identity)
    (size : (sig.head (parsed.cells name).op.val).cube = named.dimension name + 1) :
    HeaderInclusion.CellBundle sig :=
  ⟨named.dimension name, (parsed.cells name).op.val, ⟨size, fun side => ((parsed.cells name).ends side).code⟩⟩

private theorem cell_address {Old OL : Type m} {table : Table SortLabel VarLabel Token Old OL}
    {header : Table.Checked sorts table} {body : Body (J := J) table}
    {named : Named.Source VarLabel header.names}
    (read : body.lower header sortEq Assembly.classical = some named) :
    named.Identity = body.Identity := by
  obtain ⟨_, _, _, _, same⟩ := body.lower_exact header sortEq Assembly.classical read
  exact congrArg (fun source => source.Identity) same

private theorem scoped_cell_exact
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {after : Table SortLabel VarLabel Token New NL}
    {first : Table.Checked sorts before} {next : Table.Checked sorts after}
    {root : Old → New} {label : OL → NL} {names : Names OL Old}
    {lookup : ∀ name, after.names.lookup (label name) = (names.lookup name).map root}
    {included : RawInclusion before after}
    (alignment : HeaderInclusion.Agreement first next root label names lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) after}
    {oldNamed : Named.Source VarLabel first.names} {newNamed : Named.Source VarLabel next.names}
    (oldRead : oldBody.lower first sortEq Assembly.classical = some oldNamed)
    (newRead : newBody.lower next sortEq Assembly.classical = some newNamed)
    (old : oldNamed.Scoped) (new : newNamed.Scoped) (oldName : oldBody.Identity) (newName : newBody.Identity)
    (exactRaw : newBody.identity newName = included.cell (oldBody.identity oldName))
    (oldSize : let name := cast (cell_address oldRead).symm oldName
      (first.signature.head (old.cells name).op.val).cube = oldNamed.dimension name + 1)
    (newSize : let name := cast (cell_address newRead).symm newName
      (next.signature.head (new.cells name).op.val).cube = newNamed.dimension name + 1) :
    scopedCellObservation new (cast (cell_address newRead).symm newName) newSize =
      HeaderInclusion.reindexCellBundle next.signature root
        (cast (congrArg HeaderInclusion.CellBundle alignment.signature_eq)
          (scopedCellObservation old (cast (cell_address oldRead).symm oldName) oldSize)) := by
  obtain ⟨_, _, _, _, sameOld⟩ := oldBody.lower_exact first sortEq Assembly.classical oldRead
  obtain ⟨_, _, _, _, sameNew⟩ := newBody.lower_exact next sortEq Assembly.classical newRead
  subst oldNamed newNamed
  let firstChecked : ((oldBody.identity oldName).lower first).Checked := old.cells oldName
  let nextChecked : ((newBody.identity newName).lower next).Checked := new.cells newName
  exact alignment.cell_bundle_eq sortEq Assembly.classical Assembly.classical_complete
    exactRaw firstChecked nextChecked oldSize newSize

private def endpointConditions {sig : Signature J} (domains : Signature.Domains sig)
    (policy : Named.Source.GuardPolicy (sig := sig) C) (read : HeaderInclusion.CellBundle sig) (side : Bool) : Prop :=
  equationConditions domains policy (read.2.2.equation side)

private theorem retag_endpoint_conditions {old next : Signature J} (same : old = next)
    (doms : Signature.Domains old) (current : Named.Source.GuardPolicy (sig := old) C)
    (law : HeaderInclusion.CellBundle old) (side : Bool) (test : endpointConditions doms current law side) :
    endpointConditions (castDomains same doms) (castPolicy same current)
      (cast (congrArg HeaderInclusion.CellBundle same) law) side := by
  cases same
  exact test

theorem added_endpoint_conditions (whole : ScopeType)
    (support : BranchLawSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (name : (Request).additions.Identity) (side : Bool) :
    let plan := whole.scope.plan ((Request).joinedPolicy (Request).joined)
    let found : whole.named.Identity := cast (cell_names branches whole).symm (Sum.inr name)
    LocalCode.Conditions plan.shape.domains (plan.completeScope (whole.scope.direct.cell found))
      (plan.shape.endpoint found side) := by
  rcases name with ⟨block, name⟩
  let branch := branches block
  let first := branch.next.compiled
  let rawAddress : branch.next.body.Identity := Sum.inr name
  let sourceName := cast (cell_address first.bodyRead).symm rawAddress
  let actual : (Request).additions.Identity := ⟨block, name⟩
  let targetName : whole.named.Identity := cast (cell_names branches whole).symm (Sum.inr actual)
  let sourceSize := first.result.guards.2.2.1 sourceName
  let targetSize := assembled_cell_size branches whole actual
  let oldCell := scopedCellObservation first.result.named sourceName sourceSize
  let targetCell := scopedCellObservation whole.scope targetName targetSize
  have verified : endpointConditions first.result.named.domains (branch.next.policy first.headers) oldCell side :=
    first.result.guards.2.2.2 ⟨sourceName, side⟩
  let alignment := header_agreement_after branches Fresh (chosen_header branches) block
  let input := cast (congrArg HeaderInclusion.CellBundle (read_branch_signature branches block)) oldCell
  have moved : endpointConditions (branchDomains branches block) (branchPolicy branches block) input side :=
    retag_endpoint_conditions (read_branch_signature branches block) _ _ oldCell side verified
  have observed : targetCell = HeaderInclusion.reindexCellBundle (Joined).signature (jointRoot branches block) input :=
    scoped_cell_exact alignment first.bodyRead whole.lowered first.result.named whole.scope
      rawAddress (Sum.inr actual) rfl sourceSize targetSize
  change endpointConditions whole.scope.domains ((Request).joinedPolicy (Joined)) targetCell side
  rw [observed]
  exact widened_equation_conditions branches whole support block (input.2.2.equation side) moved

/-- Once every actually used branch scope receives the translated
    policy support, all joint guard tests follow from prior acceptance. -/
theorem remaining_of_branch_support
    (prefixes : BranchPrefixSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (laws : BranchLawSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage)) :
    remainingTests branches (Normalized) :=
  ⟨added_prefix_conditions branches (Normalized) prefixes,
    added_index_conditions branches (Normalized) laws, added_endpoint_conditions branches (Normalized) laws⟩

theorem compiler_replay_of_branch_support
    (prefixes : BranchPrefixSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
    (laws : BranchLawSupport branches (policy := policy) (overlaps := overlaps) (coverage := coverage)) :
    ProfileCompiler.Independent.check (Request).written sortEq Assembly.classical (Request).joinedPolicy =
      some (accepted branches
        (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
        ((demands_iff_remaining branches _).mpr (remaining_of_branch_support branches prefixes laws))).next.compiled :=
  compiler_replay_remaining branches (remaining_of_branch_support branches prefixes laws)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
