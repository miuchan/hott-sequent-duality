import CubicalSignatureIndexedLegacyPrefixReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open GuardTransitivity.Local (PrefixSupport)
open FiniteAppendTower (Stage Step)
open AppendCommutation (typedContext)
open PointwiseCompiler (headers)
open PolicyConstruction (narrowContext narrowTest widenSupport widened_comparison_availability widenSupport_exact)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

set_option hygiene false in
local notation "Solver" => Assembly.classical
set_option hygiene false in
local notation "Complete" => Assembly.classical_complete

section Routing

variable {O N OL NL : Type m} {old : Table SortLabel VarLabel Token O OL} {fresh : Table SortLabel VarLabel Token N NL}
  (before : Table.Checked sorts old) (after : Table.Checked sorts fresh)

set_option hygiene false in
local notation "Enlarged" => Table.appendChecked old fresh sorts before after

variable (original : Named.Source.GuardPolicy (sig := before.signature) C)
  (introduced : Named.Source.GuardPolicy (sig := (Enlarged).signature) C)
  (shared : SharedPolicy.SharedSupport before after Solver Complete original)
  (mode : SharedPolicy.Coverage)

set_option hygiene false in
local notation "Compiled" => SharedPolicy.compilerPolicy before after Solver Complete original introduced shared mode (Enlarged)
set_option hygiene false in
local notation "Prior(" context ")" => widenSupport before after Solver Complete (original.earlier context)

private noncomputable def comparisonGate {arity : Arity J} (ctx : Context before.signature arity)
    (query : DemandTest ((Enlarged).signature.profile C) arity.scope) : Bool :=
  match mode with
  | .allOriginal => (narrowTest before after Solver query).isSome
  | .previouslyCompared => ((Prior(ctx)).comparison query).isSome

private theorem route_prefix {arity : Arity J} (ctx : Context before.signature arity) :
    (Compiled).earlier (typedContext before after ctx) =
      LocalOverlay.support (Prior(ctx)) (shared ctx) (comparisonGate before after original mode ctx) := by
  change (SharedPolicy.synthesize before after Solver Complete original introduced shared mode).earlier
    (typedContext before after ctx) = _
  unfold SharedPolicy.synthesize
  dsimp only
  rw [PolicyConstruction.narrowContext_round_trip before after Solver Complete ctx]
  cases mode <;> rfl

/-- Both actual branch modes protect an old-shaped query when the
    ordinary original policy already offered a comparison. -/
theorem routed_prefix_certified {arity : Arity J} (ctx : Context before.signature arity)
    (query : DemandTest (before.signature.profile C) arity.scope)
    (priorCompared : ((original.earlier ctx).comparison query).isSome)
    (branchCompared : (((Compiled).earlier (typedContext before after ctx)).comparison
      (widenedTest before after C query)).isSome) :
    (original.earlier ctx).CertifiedQuery query := by
  have gate : comparisonGate before after original mode ctx (widenedTest before after C query) = true := by
    cases mode with
    | allOriginal =>
      change (narrowTest before after Solver (widenedTest before after C query)).isSome = true
      rw [PolicyConstruction.narrowTest_round_trip before after Solver Complete query]
      rfl
    | previouslyCompared =>
      exact (widened_comparison_availability before after Solver Complete (original.earlier ctx) query).trans priorCompared
  have available := Eq.mp (congrArg (fun support => (support.comparison (widenedTest before after C query)).isSome)
    (route_prefix before after original introduced shared mode ctx)) branchCompared
  exact (widenSupport_exact before after Solver Complete (original.earlier ctx) query).mp
    (LocalOverlay.available_protected (Prior(ctx)) (shared ctx)
      (comparisonGate before after original mode ctx) (widenedTest before after C query) gate available)

end Routing

section Retag

variable {L : Type m} {first next : L → Declaration J} (same : first = next)

private def moveContext {arity : Arity J} (ctx : Context (Signature.mk L first) arity) :
    Context (Signature.mk L next) arity :=
  cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) ctx

private def moveTest {scope : DemandScope.{m,m,m} J}
    (query : DemandTest ((Signature.mk L first).profile C) scope) :
    DemandTest ((Signature.mk L next).profile C) scope :=
  cast (congrArg (fun declare => DemandTest ((Signature.mk L declare).profile C) scope) same) query

private theorem comparison_retag (policy : Named.Source.GuardPolicy (sig := Signature.mk L first) C)
    {arity : Arity J} (ctx : Context (Signature.mk L first) arity)
    (query : DemandTest ((Signature.mk L first).profile C) arity.scope) :
    ((((congrArg (Signature.mk L) same ▸ policy : Named.Source.GuardPolicy (sig := Signature.mk L next) C)).earlier
      (moveContext same ctx)).comparison (moveTest same query)).isSome = ((policy.earlier ctx).comparison query).isSome := by
  cases same
  rfl

end Retag

variable {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Solver

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "Old" => earlier.compiled.headers
set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts Old Fresh
set_option hygiene false in
local notation "View(" b ")" => branchView branches b
set_option hygiene false in
local notation "Lift(" b ")" => jointRoot branches b
set_option hygiene false in
local notation "Canon" => (canonicalRequest branches).joinedPolicy (Joined)
set_option hygiene false in
local notation "OriginalPolicy" => earlier.policy Old
set_option hygiene false in
local notation "Prior(" ctx ")" => widenSupport Old Fresh Solver Complete ((OriginalPolicy).earlier ctx)

private theorem declarations_eq (branch : I) : (branches branch).next.signature.declare = (View(branch)).declare :=
  eq_of_heq (Signature.mk.inj (read_branch_signature branches branch)).2

/-- At an old context, a query with no old comparison uses the new
    classical comparison of the generated shared overlay. -/
theorem canonical_available_outside_old {arity : Arity J} (ctx : Context earlier.signature arity)
    (query : DemandTest ((Joined).signature.profile C) arity.scope)
    (absent : ((Prior(ctx)).comparison query).isSome = false) :
    (((Canon).earlier (typedContext Old Fresh ctx)).comparison query).isSome := by
  rw [canonical_older_prefix branches ctx, LocalOverlay.comparison_cases]
  rw [ite_eq_right (fun found => by rw [absent] at found; cases found)]
  rfl

private theorem canonical_available_from_original {arity : Arity J} (ctx : Context earlier.signature arity)
    (query : DemandTest (earlier.signature.profile C) arity.scope)
    (certified : ((OriginalPolicy).earlier ctx).CertifiedQuery query) :
    (((Canon).earlier (typedContext Old Fresh ctx)).comparison (widenedTest Old Fresh C query)).isSome := by
  have widened := PolicyConstruction.widenSupport_preserves Old Fresh Solver Complete ((OriginalPolicy).earlier ctx) query certified
  have replayed := LocalOverlay.retains_original (Prior(ctx)) (canonicalShared branches ctx)
    (fun query => ((Prior(ctx)).comparison query).isSome) widened
  exact Eq.mpr (congrArg (fun support => (support.comparison (widenedTest Old Fresh C query)).isSome = true)
    (canonical_older_prefix branches ctx)) replayed.1

private theorem original_certified_from_branch (branch : I) {arity : Arity J}
    (ctx : Context (View(branch)) arity) (query : DemandTest ((View(branch)).profile C) arity.scope)
    (source : PolicyConstruction.NarrowedContext Old Fresh
      (OperationReindex.context (Joined).signature (Lift(branch)) ctx))
    (oldQuery : PolicyConstruction.NarrowedTest Old Fresh
      (OperationReindex.test (Joined).signature (Lift(branch)) C query))
    (legacyCompared : (((OriginalPolicy).earlier source.original).comparison oldQuery.original).isSome)
    (branchCompared : (((branchPolicy branches branch).earlier ctx).comparison query).isSome) :
    ((OriginalPolicy).earlier source.original).CertifiedQuery oldQuery.original := by
  let actual := branches branch
  let same := declarations_eq branches branch
  let nativeContext := typedContext Old actual.headers source.original
  let nativeQuery := widenedTest Old actual.headers C oldQuery.original
  have contextEq : ctx = moveContext same nativeContext := old_context_reflects branches branch ctx source
  have queryEq : query = moveTest same nativeQuery := old_query_reflects branches branch query oldQuery
  have matchedContext := Eq.mp (congrArg (fun context : Context (View(branch)) arity =>
    (((branchPolicy branches branch).earlier context).comparison query).isSome = true) contextEq) branchCompared
  have matchedQuery := Eq.mp (congrArg (fun ask => (((branchPolicy branches branch).earlier
    (moveContext same nativeContext)).comparison ask).isSome = true) queryEq) matchedContext
  have native : ((actual.next.policy actual.next.compiled.headers).earlier nativeContext |>.comparison nativeQuery).isSome :=
    (comparison_retag same (actual.next.policy actual.next.compiled.headers) nativeContext nativeQuery).symm.trans matchedQuery
  exact routed_prefix_certified Old actual.headers OriginalPolicy actual.newPolicy actual.overlays actual.coverage
    source.original oldQuery.original legacyCompared native

/-- The remaining shared-prefix availability is a consequence of the
    literal branch policies and exact original-prefix reflection. -/
theorem canonical_shared_prefix_availability : SharedPrefixAvailability branches := by
  intro branch op arity ctx earlierPrefix isOld query offered
  let mapped := OperationReindex.context (Joined).signature (Lift(branch)) ctx
  let asked := OperationReindex.test (Joined).signature (Lift(branch)) C query
  cases read : narrowContext Old Fresh Solver mapped with
  | none => exact False.elim (isOld read)
  | some original =>
    have candidate : (((Canon).earlier (typedContext Old Fresh original.original)).comparison asked).isSome := by
      by_cases compared : (((Prior(original.original)).comparison asked).isSome)
      · obtain ⟨query, exactQuery, priorCompared⟩ := widened_available_origin Old Fresh
          ((OriginalPolicy).earlier original.original) asked compared
        have typed := original_certified_from_branch branches branch ctx _ original ⟨query, exactQuery⟩ priorCompared offered
        exact Eq.mp (congrArg (fun ask => (((Canon).earlier (typedContext Old Fresh original.original)).comparison ask).isSome = true)
          exactQuery) (canonical_available_from_original branches original.original query typed)
      · have noneAvailable := Bool.eq_false_iff.mpr compared
        exact canonical_available_outside_old branches original.original asked noneAvailable
    exact Eq.mp (congrArg (fun scopedContext : Context (Joined).signature arity =>
      (((Canon).earlier scopedContext).comparison asked).isSome = true) original.exact) candidate


/-- Finite covers of written tests are carried along the actual
    operation inclusion, without enumerating the branch index type. -/
theorem finite_listing_transfers {base : Signature J} {Label : Type m}
    (lookup : Label → base.Constructor) {arity : Arity J}
    (before : Context (OperationReindex.indexed base lookup) arity)
    (finite : MaximalGuardPolicy.HasListing C before) :
    MaximalGuardPolicy.HasListing C (OperationReindex.context base lookup before) := by
  obtain ⟨listed⟩ := finite
  refine ⟨⟨listed.tests.map (OperationReindex.test base lookup C), ?_⟩⟩
  intro query
  constructor
  · intro present
    obtain ⟨old, oldPresent, rfl⟩ := List.mem_map.mp present
    exact OperationReindex.assumption base lookup before ((listed.exact_tests old).mp oldPresent)
  · rintro ⟨tag, rfl⟩
    let old := before.test C (OperationReindex.oldGuard base lookup before tag)
    exact List.mem_map.mpr ⟨old, (listed.exact_tests old).mpr ⟨_, rfl⟩,
      (OperationReindex.context_test base lookup before tag).symm⟩

def SourcePrefixCovers : Prop :=
  ∀ branch (op : (View(branch)).Operation) {arity} (ctx : Context (View(branch)) arity),
    OperationReindex.GuardPrefix (Joined).signature (Lift(branch)) ctx ((branchDomains branches branch).context op) →
    MaximalGuardPolicy.HasListing C ctx

def SourceFreshLawCovers : Prop :=
  ∀ branch (root : (branches branch).Root) (choice : ((View(branch)).declare (Sum.inr root)).Instance),
    let op : (View(branch)).Operation := ⟨Sum.inr root, choice⟩
    MaximalGuardPolicy.HasListing C ((branchDomains branches branch).context op)

theorem prefix_covers_of_source (covers : SourcePrefixCovers branches) : FiniteBranchPrefixes branches := by
  intro branch operation arity ctx present
  exact finite_listing_transfers (Lift(branch)) ctx (covers branch operation ctx present)

theorem law_covers_of_source (covers : SourceFreshLawCovers branches) : FiniteFreshLawScopes branches := by
  intro branch root choice
  exact finite_listing_transfers (Lift(branch)) _ (covers branch root choice)

/-- On finite covers of the actual local guard tests, the accepted
    indexed merge is determined by its already accepted branches. -/
noncomputable def canonicalAccepted
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches) :
    Step earlier :=
  let r := canonicalRequest branches
  let reads := synthesizeReadings branches (policy := canonicalNewPolicy branches)
    (overlaps := canonicalShared branches) (coverage := .previouslyCompared)
  let keepPrefixes := synthesized_prefix_support branches finitePrefixes (canonical_shared_prefix_availability branches)
  let keepLaws := synthesized_law_support branches finiteLaws (canonical_old_law_compatibility branches)
  let guards := (demands_iff_remaining branches (r.assemble reads)).mpr
    (remaining_of_branch_support branches keepPrefixes keepLaws)
  accepted branches reads guards

/-- The ordinary compiler returns this exact canonical step using
    only the independent accepted branches and finite test covers. -/
theorem canonical_compiler_replay_finite
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches) :
    ProfileCompiler.Independent.check (canonicalRequest branches).written sortEq Solver
      (canonicalRequest branches).joinedPolicy = some (canonicalAccepted branches finitePrefixes finiteLaws).next.compiled :=
  canonical_compiler_replay_without_old_law_witness branches finitePrefixes finiteLaws
    (canonical_shared_prefix_availability branches)

theorem canonical_compiler_accepts_finite
    (finitePrefixes : FiniteBranchPrefixes branches) (finiteLaws : FiniteFreshLawScopes branches) :
    (ProfileCompiler.Independent.check (canonicalRequest branches).written sortEq Solver
      (canonicalRequest branches).joinedPolicy).isSome :=
  Option.isSome_of_eq_some (canonical_compiler_replay_finite branches finitePrefixes finiteLaws)

/-- The covers may be supplied entirely at the checked branch-local
    contexts. No joint scope, guards or compatibility is an input. -/
theorem canonical_compiler_replay_from_branch_covers
    (prefixes : SourcePrefixCovers branches) (laws : SourceFreshLawCovers branches) :
    ProfileCompiler.Independent.check (canonicalRequest branches).written sortEq Solver (canonicalRequest branches).joinedPolicy =
      some (canonicalAccepted branches (prefix_covers_of_source branches prefixes) (law_covers_of_source branches laws)).next.compiled :=
  canonical_compiler_replay_finite branches (prefix_covers_of_source branches prefixes) (law_covers_of_source branches laws)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
