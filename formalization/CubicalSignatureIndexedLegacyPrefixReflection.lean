import CubicalSignatureRawPrefixPolicy
import CubicalSignatureIndexedRawMergeLegacyPolicy

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

open Signature LedgerIteration ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Source" => indexed base lookup

private def readLower {sig : Signature J} {scope : DemandScope.{m,m,m} J} :
    ∀ {i d}, DemandTerm (sig.profile C) scope i d → Code sig scope i d
  | _, _, .var name => .var name
  | _, _, .restrict side body => .restrict side (readLower body)
  | _, _, .project forward body => .project forward (readLower body)
  | _, _, .call op args => .apply op fun slot => readLower (args slot)

private theorem read_lower {sig : Signature J} {scope : DemandScope.{m,m,m} J} {i d}
    (body : Code sig scope i d) : readLower C (body.lower C) = body := by
  induction body with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project f _ ih => exact congrArg (Code.project f) ih
  | apply op _ ih => exact congrArg (Code.apply op) (funext ih)

include C in
theorem code_inj_of_roots (injective : ∀ {left right}, lookup left = lookup right → left = right)
    {scope : DemandScope.{m,m,m} J} {i d} {first next : Code Source scope i d}
    (same : code base lookup first = code base lookup next) : first = next := by
  have lifted := (lower_code (C := C) base lookup (value := first)).symm.trans
    ((congrArg (fun code : Code base scope i d => code.lower C) same).trans (lower_code base lookup next))
  have prior := eq_of_heq (term_heq base lookup injective (first.lower C) (next.lower C) rfl rfl (heq_of_eq lifted))
  exact (read_lower C first).symm.trans ((congrArg (readLower C) prior).trans (read_lower C next))

include C in
private theorem index_inj_of_roots (injective : ∀ {left right}, lookup left = lookup right → left = right)
    {arity : Arity J} {sort : J.Obj} {cube : Nat} {first next : IndexAt Source arity.scope sort cube}
    (same : index base lookup first = index base lookup next) : first = next := by
  cases first with
  | mk i d project face value =>
    cases next with
    | mk j e project' face' value' =>
      obtain ⟨sorts, cubes, p, f, b⟩ := IndexAt.mk.inj same
      cases sorts
      cases cubes
      cases p
      cases f
      exact congrArg (IndexAt.mk i d project face) (code_inj_of_roots C base lookup injective (eq_of_heq b))

include C in
/-- Injective reindexing reflects the whole dependent telescope,
    including every computed field at its written slot. -/
theorem context_inj_of_roots (injective : ∀ {left right}, lookup left = lookup right → left = right)
    {arity : Arity J} {first next : Context Source arity}
    (same : context base lookup first = context base lookup next) : first = next := by
  induction arity with
  | empty => cases first; cases next; rfl
  | extend prior slots sort cube ih =>
    cases first with
    | extend first fields =>
      cases next with
      | extend next other =>
        obtain ⟨preceding, each⟩ := Context.extend.inj same
        have previous := ih preceding
        have selected : fields = other :=
          funext fun i => Option.map_injective (fun _ _ eq => index_inj_of_roots C base lookup injective eq) (congrFun each i)
        cases previous
        cases selected
        rfl

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex


namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open AppendCommutation (typedContext)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

section Transport

variable {L M : Type m} {first next : L → Declaration J} (same : first = next)

private def castContext {arity : Arity J} (ctx : Context (Signature.mk L first) arity) :
    Context (Signature.mk L next) arity :=
  cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) ctx

private def castTest {scope : DemandScope.{m,m,m} J}
    (query : DemandTest ((Signature.mk L first).profile C) scope) :
    DemandTest ((Signature.mk L next).profile C) scope :=
  cast (congrArg (fun declare => DemandTest ((Signature.mk L declare).profile C) scope) same) query
private theorem cast_test_reindex (pick : M → L) {scope : DemandScope.{m,m,m} J}
    (query : DemandTest ((OperationReindex.indexed (Signature.mk L first) pick).profile C) scope) :
    castTest same (OperationReindex.test (Signature.mk L first) pick C query) =
      OperationReindex.test (Signature.mk L next) pick C (castTest (congrArg (fun declarations => declarations ∘ pick) same) query) := by
  cases same
  rfl

end Transport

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

theorem indexed_root_injective (branch : I) :
    ∀ {left right}, jointRoot branches branch left = jointRoot branches branch right → left = right := by
  intro left right same
  rcases left with left | left <;> rcases right with right | right
  · exact congrArg Sum.inl (Sum.inl.inj same)
  · cases same
  · cases same
  · exact congrArg Sum.inr (eq_of_heq ((Sigma.mk.inj (Sum.inr.inj same)).2))

/-- The merged scope reader can identify a branch prefix as old only
    when its source is exactly that same widened original context. -/
theorem old_context_reflects (branch : I) {arity : Arity J} (source : Context (View(branch)) arity)
    (read : PolicyConstruction.NarrowedContext Common Fresh
      (OperationReindex.context (Joined).signature (Lift(branch)) source)) :
    source = castContext (declare_eq branches branch) (typedContext Common (branches branch).headers read.original) :=
  OperationReindex.context_inj_of_roots C (Joined).signature (Lift(branch)) (indexed_root_injective branches branch)
    (read.exact.symm.trans (old_context_square branches branch read.original).symm)

/-- The same exact reflection applies to guard query terms, retaining
    the original observations under the two old inclusions. -/
theorem old_query_reflects (branch : I) {scope : DemandScope.{m,m,m} J}
    (source : DemandTest ((View(branch)).profile C) scope)
    (read : PolicyConstruction.NarrowedTest Common Fresh
      (OperationReindex.test (Joined).signature (Lift(branch)) C source)) :
    source = castTest (declare_eq branches branch) (widenedTest Common (branches branch).headers C read.original) :=
  OperationReindex.test_inj (Joined).signature (Lift(branch)) (indexed_root_injective branches branch)
    (read.exact.symm.trans (old_test_square branches branch read.original).symm)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.LocalOverlay

open Signature LedgerIteration ConstructorCharts
open GuardTransitivity.Local (PrefixSupport Vertex)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {arity : Arity J} {context : Context sig arity}

set_option hygiene false in
local notation "Test" => DemandTest (sig.profile C) arity.scope

theorem comparison_cases (prior : PrefixSupport C context) (more : Extension prior)
    (gate : Test → Bool) (q : Test) :
    (support prior more gate).comparison q =
      (if gate q then
        match prior.decides q with
        | .isTrue _ => more.comparison q
        | .isFalse _ => none
       else more.comparison q) := rfl

theorem available_protected (prior : PrefixSupport C context) (more : Extension prior)
    (gate : Test → Bool) (q : Test) (kept : gate q = true)
    (available : ((support prior more gate).comparison q).isSome) : prior.CertifiedQuery q := by
  rw [comparison_cases, ite_eq_left kept] at available
  split at available
  · assumption
  · cases available

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.LocalOverlay
