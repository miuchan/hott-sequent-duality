import CubicalSignatureIndexedRawMergeGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open Signature LedgerIteration ConstructorCharts DeclarativeRaw
open DeclarativeRaw.Named (Names)
open GuardTransitivity.Local (PrefixSupport Vertex)
open FiniteAppendTower (Stage Step)

universe m

namespace MaximalGuardPolicy

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
  {sig : Signature J} {arity : Arity J} (context : Context sig arity)

set_option hygiene false in
local notation "Test" => DemandTest (sig.profile C) arity.scope

/-- A finite presentation of the actual guard tests in a typed context.
    This asks for a cover of tests, rather than an enumeration of all
    constructors, externals or input slots. -/
structure Listing where
  tests : List Test
  exact_tests : ∀ query, query ∈ tests ↔ PrefixAssumptions C context query

abbrev HasListing := Nonempty (Listing C context)

theorem listing_of_guard_cover (guards : List context.Guard) (covers : ∀ guard, guard ∈ guards) :
    HasListing C context := by
  refine ⟨⟨guards.map (context.test C), ?_⟩⟩
  intro query
  constructor
  · intro listed
    obtain ⟨guard, _, same⟩ := List.mem_map.mp listed
    exact ⟨guard, same⟩
  · rintro ⟨guard, rfl⟩
    exact List.mem_map.mpr ⟨guard, covers guard, rfl⟩

/-- Select the full finite basis when it exists. For other scopes the
    fallback still contains only valid written premises. -/
noncomputable def basis : List Test := by
  classical
  exact
  if existsList : HasListing C context then (Classical.choice existsList).tests else []

theorem basis_written (query : Test) (listed : query ∈ basis C context) : PrefixAssumptions C context query := by
  unfold basis at listed
  split at listed
  · exact ((Classical.choice ‹HasListing C context›).exact_tests query).mp listed
  · cases listed

theorem basis_exact (finite : HasListing C context) (query : Test) :
    query ∈ basis C context ↔ PrefixAssumptions C context query := by
  unfold basis
  rw [dite_eq_left finite]
  exact (Classical.choice finite).exact_tests query

/-- Use logical, total equality on the actual finite local comparison
    vocabulary. Certification is still checked by proof-producing paths. -/
noncomputable def support : PrefixSupport C context where
  basis := basis C context
  written := basis_written C context
  comparison _ := some (Classical.typeDecidableEq _)

theorem comparison_available (query : Test) : ((support C context).comparison query).isSome := rfl

/-- Among finite written-premise supports, the selected support certifies
    every derivation whose comparison was available before. -/
theorem preserves (finite : HasListing C context) (prior : PrefixSupport C context) (query : Test)
    (certified : prior.CertifiedQuery query) : (support C context).CertifiedQuery query :=
  ⟨rfl, LocalOverlay.known_monotone (fun test listed =>
    (basis_exact C context finite test).mpr (prior.written test listed)) certified.2⟩

theorem certified_exact (query : Test) :
    (support C context).CertifiedQuery query ↔ GuardTransitivity.Known (basis C context) query :=
  ⟨And.right, fun proved => ⟨rfl, proved⟩⟩

theorem certified_sound (doms : Signature.Domains sig) (query : Test)
    (found : (support C context).CertifiedQuery query) :
    DemandTest.Entails (doms.templates C) (PrefixAssumptions C context) query :=
  (support C context).entails doms found

noncomputable def policy (signature : Signature J) :
    Named.Source.GuardPolicy (sig := signature) C where
  earlier context := support C context
  law _ context := support C context

/-- Add all listed written tests around the existing protected policy.
    The extension itself has total comparison coverage. -/
noncomputable def overlay (prior : PrefixSupport C context) : LocalOverlay.Extension prior where
  added := basis C context
  written := basis_written C context
  comparison _ := some (Classical.typeDecidableEq _)
  coversOriginal _ _ := rfl

/-- Every prior finite basis transfers into the complete written basis
    of a reindexed context. Comparison availability is automatic. -/
theorem covers_reindexed {base : Signature J} {Label : Type m} (lookup : Label → base.Constructor)
    (old : Context (OperationReindex.indexed base lookup) arity)
    (prior : PrefixSupport C old) (finite : HasListing C (OperationReindex.context base lookup old)) :
    OperationReindex.GuardSupport base lookup prior (support C (OperationReindex.context base lookup old)) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro query listed
  exact (basis_exact C (OperationReindex.context base lookup old) finite _).mpr
    (OperationReindex.assumption base lookup old (prior.written query listed))

end MaximalGuardPolicy

namespace IndexedRawMerge

open PointwiseCompiler (headers)
open AppendCommutation (typedContext)
open PolicyConstruction (narrowContext widenSupport)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "CommonHeader" => earlier.compiled.headers
set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts CommonHeader Fresh
set_option hygiene false in
local notation "Solver" => Assembly.classical
set_option hygiene false in
local notation "Complete" => Assembly.classical_complete
set_option hygiene false in
local notation "OriginalPolicy" => earlier.policy CommonHeader

noncomputable def canonicalNewPolicy : Named.Source.GuardPolicy (sig := (Joined).signature) C :=
  MaximalGuardPolicy.policy C (Joined).signature

noncomputable def canonicalShared :
    SharedPolicy.SharedSupport CommonHeader Fresh Solver Complete OriginalPolicy :=
  fun context => MaximalGuardPolicy.overlay C (typedContext CommonHeader Fresh context)
    (widenSupport CommonHeader Fresh Solver Complete ((OriginalPolicy).earlier context))

/-- The actual indexed merge request uses the generated policy and
    shared support. Previously compared old verdicts remain protected. -/
noncomputable def canonicalRequest : PointwiseAppend.Request earlier :=
  request branches (canonicalNewPolicy branches) (canonicalShared branches) .previouslyCompared

set_option hygiene false in
local notation "Request" => canonicalRequest branches
set_option hygiene false in
local notation "JointPolicy" => (Request).joinedPolicy (Joined)

theorem canonical_new_prefix {arity : Arity J} (ctx : Context (Joined).signature arity)
    (fresh : narrowContext CommonHeader Fresh Solver ctx = none) :
    (JointPolicy).earlier ctx = MaximalGuardPolicy.support C ctx := by
  change (SharedPolicy.synthesize CommonHeader Fresh Solver Complete OriginalPolicy
    (canonicalNewPolicy branches) (canonicalShared branches) .previouslyCompared).earlier ctx = _
  unfold SharedPolicy.synthesize
  dsimp only
  rw [fresh]
  rfl

theorem canonical_new_law (op : (Fresh).signature.Operation)
    (ctx : Context (Joined).signature ((Fresh).signature.head op).inputs) :
    (JointPolicy).law (newTyped CommonHeader Fresh op) ctx = MaximalGuardPolicy.support C ctx := by
  rcases op with ⟨root, choice⟩
  rfl

set_option hygiene false in
local notation "Widened(" ctx ")" => typedContext CommonHeader Fresh ctx
set_option hygiene false in
local notation "Prior(" ctx ")" => widenSupport CommonHeader Fresh Solver Complete ((OriginalPolicy).earlier ctx)

theorem canonical_older_prefix {arity : Arity J} (ctx : Context earlier.signature arity) :
    (JointPolicy).earlier (Widened(ctx)) =
      LocalOverlay.support (Prior(ctx)) (canonicalShared branches ctx)
        (fun query => ((Prior(ctx)).comparison query).isSome) := by
  change (SharedPolicy.synthesize CommonHeader Fresh Solver Complete OriginalPolicy
    (canonicalNewPolicy branches) (canonicalShared branches) .previouslyCompared).earlier (Widened(ctx)) = _
  unfold SharedPolicy.synthesize
  dsimp only
  rw [PolicyConstruction.narrowContext_round_trip CommonHeader Fresh Solver Complete ctx]
  rfl

/-- The shared synthesis preserves the exact original success or
    rejection on a formerly compared old-shaped query. -/
theorem canonical_old_protected {arity : Arity J} (ctx : Context earlier.signature arity)
    (query : DemandTest (earlier.signature.profile C) arity.scope)
    (compared : (((OriginalPolicy).earlier ctx).comparison query).isSome) :
    ((JointPolicy).earlier (Widened(ctx))).CertifiedQuery (widenedTest CommonHeader Fresh C query) ↔
      ((OriginalPolicy).earlier ctx).CertifiedQuery query :=
  SharedPolicy.comparable_prefix_exact CommonHeader Fresh Solver Complete OriginalPolicy
    (canonicalNewPolicy branches) (canonicalShared branches) ctx query compared

theorem canonical_earlier_basis {arity : Arity J} (ctx : Context (Joined).signature arity)
    (finite : MaximalGuardPolicy.HasListing C ctx) (query : DemandTest ((Joined).signature.profile C) arity.scope)
    (written : PrefixAssumptions C ctx query) :
    query ∈ ((JointPolicy).earlier ctx).basis := by
  cases decoded : narrowContext CommonHeader Fresh Solver ctx with
  | none =>
    rw [canonical_new_prefix branches ctx decoded]
    exact (MaximalGuardPolicy.basis_exact C ctx finite query).mpr written
  | some actual =>
    have precise := actual.exact
    rw [← precise] at finite written ⊢
    rw [canonical_older_prefix branches actual.original]
    exact List.mem_append_right _ ((MaximalGuardPolicy.basis_exact C _ finite query).mpr written)

theorem canonical_fresh_prefix_support (branch : I) {arity : Arity J}
    (ctx : Context (branchView branches branch) arity)
    (fresh : narrowContext CommonHeader Fresh Solver
      (OperationReindex.context (Joined).signature (jointRoot branches branch) ctx) = none)
    (finite : MaximalGuardPolicy.HasListing C (OperationReindex.context (Joined).signature (jointRoot branches branch) ctx)) :
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch) ((branchPolicy branches branch).earlier ctx)
      ((JointPolicy).earlier (OperationReindex.context (Joined).signature (jointRoot branches branch) ctx)) := by
  rw [canonical_new_prefix branches _ fresh]
  exact MaximalGuardPolicy.covers_reindexed C (jointRoot branches branch) ctx _ finite

theorem canonical_fresh_law_support (branch : I) (root : (branches branch).Root)
    (choice : ((branchView branches branch).declare (Sum.inr root)).Instance)
    (finite : let op : (branchView branches branch).Operation := ⟨Sum.inr root, choice⟩
      MaximalGuardPolicy.HasListing C (OperationReindex.context (Joined).signature (jointRoot branches branch)
        ((branchDomains branches branch).context op))) :
    let op : (branchView branches branch).Operation := ⟨Sum.inr root, choice⟩
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch)
      ((branchPolicy branches branch).law op ((branchDomains branches branch).context op))
      ((JointPolicy).law (OperationReindex.operation (Joined).signature (jointRoot branches branch) op)
        (OperationReindex.context (Joined).signature (jointRoot branches branch) ((branchDomains branches branch).context op))) := by
  dsimp only
  let actual : (Fresh).signature.Operation := ⟨⟨branch, root⟩, choice⟩
  let source : (branchView branches branch).Operation := ⟨Sum.inr root, choice⟩
  let old := (branchDomains branches branch).context source
  let moved := OperationReindex.context (Joined).signature (jointRoot branches branch) old
  let prior := (branchPolicy branches branch).law source old
  exact Eq.mpr (congrArg (fun after : PrefixSupport C moved =>
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch) prior after)
      (canonical_new_law branches actual moved))
    (MaximalGuardPolicy.covers_reindexed C (jointRoot branches branch) old prior finite)

set_option hygiene false in
local notation "Branch(" i ")" => branchView branches i
set_option hygiene false in
local notation "Translate(" i ")" => OperationReindex.context (Joined).signature (jointRoot branches i)
set_option hygiene false in
local notation "OldGuard(" b ")" => branchPolicy branches b

/-- Only the contexts actually visited by a branch prefix need their
    finite basis covered. No global finite arity assumption is made. -/
def FiniteBranchPrefixes : Prop :=
  ∀ branch (op : (Branch(branch)).Operation) {arity} (ctx : Context (Branch(branch)) arity),
    OperationReindex.GuardPrefix (Joined).signature (jointRoot branches branch) ctx
      ((branchDomains branches branch).context op) →
    MaximalGuardPolicy.HasListing C (Translate(branch) ctx)

/-- At a prefix which reads back to the protected old language, check
    availability of precisely the comparisons formerly offered by a
    branch. Fresh prefixes need no such extra compatibility. -/
def SharedPrefixAvailability : Prop :=
  ∀ branch (op : (Branch(branch)).Operation) {arity} (ctx : Context (Branch(branch)) arity),
    OperationReindex.GuardPrefix (Joined).signature (jointRoot branches branch) ctx
      ((branchDomains branches branch).context op) →
    narrowContext CommonHeader Fresh Solver (Translate(branch) ctx) ≠ none →
    ∀ query, (((OldGuard(branch)).earlier ctx).comparison query).isSome →
      (((JointPolicy).earlier (Translate(branch) ctx)).comparison
        (OperationReindex.test (Joined).signature (jointRoot branches branch) C query)).isSome

theorem synthesized_prefix_support
    (finite : FiniteBranchPrefixes branches) (shared : SharedPrefixAvailability branches) :
    BranchPrefixSupport branches (policy := canonicalNewPolicy branches) (overlaps := canonicalShared branches)
      (coverage := .previouslyCompared) := by
  intro branch op arity ctx isPrefix
  have allWritten := finite branch op ctx isPrefix
  cases known : narrowContext CommonHeader Fresh Solver (Translate(branch) ctx) with
  | none => exact canonical_fresh_prefix_support branches branch ctx known allWritten
  | some read =>
    refine ⟨?_, shared branch op ctx isPrefix (by simp [known])⟩
    intro query present
    exact canonical_earlier_basis branches _ allWritten _
      (OperationReindex.assumption (Joined).signature (jointRoot branches branch) ctx
        (((OldGuard(branch)).earlier ctx).written query present))

/-- New law scopes use the full written local basis. Old-law contexts
    continue through the original policy and retain its explicit
    compatibility boundary. -/
def FiniteFreshLawScopes : Prop :=
  ∀ branch (root : (branches branch).Root) (choice : ((Branch(branch)).declare (Sum.inr root)).Instance),
    let op : (Branch(branch)).Operation := ⟨Sum.inr root, choice⟩
    MaximalGuardPolicy.HasListing C (Translate(branch) ((branchDomains branches branch).context op))

def OldLawCompatibility : Prop :=
  ∀ branch (root : earlier.Root) (choice : (earlier.signature.declare root).Instance),
    let op : (Branch(branch)).Operation := ⟨Sum.inl root, choice⟩
    let context := (branchDomains branches branch).context op
    OperationReindex.GuardSupport (Joined).signature (jointRoot branches branch) ((OldGuard(branch)).law op context)
      ((JointPolicy).law (OperationReindex.operation (Joined).signature (jointRoot branches branch) op)
        (Translate(branch) context))

theorem synthesized_law_support (finite : FiniteFreshLawScopes branches) (shared : OldLawCompatibility branches) :
    BranchLawSupport branches (policy := canonicalNewPolicy branches) (overlaps := canonicalShared branches)
      (coverage := .previouslyCompared) := by
  intro branch operation
  rcases operation with ⟨root | root, choice⟩
  · exact shared branch root choice
  · exact canonical_fresh_law_support branches branch root choice (finite branch root choice)

/-- The compiler gives the exact accepted joint certificate obtained
    from the generated local policy, reads, and transported guards. -/
theorem canonical_compiler_replay
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches)
    (sharedPrefixes : SharedPrefixAvailability branches) (sharedLaws : OldLawCompatibility branches) :
    let reads := synthesizeReadings branches (policy := canonicalNewPolicy branches)
      (overlaps := canonicalShared branches) (coverage := .previouslyCompared)
    let prefixSupport := synthesized_prefix_support branches finitePrefixes sharedPrefixes
    let lawSupport := synthesized_law_support branches finiteLaws sharedLaws
    let demanded := (demands_iff_remaining branches ((Request).assemble reads)).mpr
      (remaining_of_branch_support branches prefixSupport lawSupport)
    ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy =
      some (accepted branches reads demanded).next.compiled :=
  compiler_replay_of_branch_support branches
    (synthesized_prefix_support branches finitePrefixes sharedPrefixes)
    (synthesized_law_support branches finiteLaws sharedLaws)

/-- The generated ordinary joint policy accepts without supplying
    any tested guard proofs or comparators for fresh scopes. The two
    stated compatibility inputs concern only routed legacy scopes. -/
theorem canonical_compiler_accepts
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches)
    (sharedPrefixes : SharedPrefixAvailability branches) (sharedLaws : OldLawCompatibility branches) :
    (ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy).isSome :=
  Option.isSome_of_eq_some (canonical_compiler_replay branches finitePrefixes finiteLaws sharedPrefixes sharedLaws)

end IndexedRawMerge

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
