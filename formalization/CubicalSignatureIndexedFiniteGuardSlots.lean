import CubicalSignatureIndexedLegacyPrefixAvailability
import CubicalSignatureFiniteLocalChecks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteNamedCompiler (Cover FiniteArity)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

/-- Only present guarded fields at each layer need a finite cover.
    Unguarded groups can have arbitrary external index types. -/
inductive FiniteGuardSlots : ∀ {arity : Arity J}, Context sig arity → Type (m+1) where
  | empty : FiniteGuardSlots .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {earlier : Context sig prior}
      {fields : ∀ tag, Option (IndexAt sig prior.scope (sort tag) (cube tag))} :
      FiniteGuardSlots earlier → Cover {tag // (fields tag).isSome} →
        FiniteGuardSlots (.extend earlier fields)

namespace FiniteGuardSlots

/-- Enumerate actual guards by adjoining the new guarded slots to the
    recursively enumerated earlier context. -/
def guardCover : ∀ {arity : Arity J} {ctx : Context sig arity}, FiniteGuardSlots ctx → Cover ctx.Guard
  | _, _, .empty => Cover.empty
  | _, _, .extend prior current => (guardCover prior).sum current

theorem listing {arity : Arity J} {ctx : Context sig arity} (data : FiniteGuardSlots ctx) :
    MaximalGuardPolicy.HasListing C ctx :=
  MaximalGuardPolicy.listing_of_guard_cover C ctx data.guardCover.entries data.guardCover.covers

def numberedCover {A : Type m} {n : Nat} (lookup : Fin n → A) (onto : ∀ value, ∃ k, lookup k = value) : Cover A where
  entries := (List.finRange n).map lookup
  covers value := by
    obtain ⟨k, exact⟩ := onto value
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, exact⟩

/-- A finite external group only contributes its present guarded
    fields, obtained by filtering its actual slot cover. -/
def fromFiniteArity : ∀ {arity : Arity J}, FiniteArity arity → (ctx : Context sig arity) → FiniteGuardSlots ctx
  | _, .empty, .empty => .empty
  | _, .extend prior cover, .extend earlier fields =>
    .extend (fromFiniteArity prior earlier) (cover.subtype (fun tag => (fields tag).isSome) (fun _ => inferInstance))

/-- A wholly unguarded layer needs no finite cover of its external
    indices, since its guard subtype has no members. -/
def addUnguarded {prior : Arity J} {ctx : Context sig prior}
    (existing : FiniteGuardSlots ctx) {I : Type m} (sort : I → J.Obj) (cube : I → Nat) :
    FiniteGuardSlots (.extend ctx (fun _ => none : ∀ tag : I, Option (IndexAt sig prior.scope (sort tag) (cube tag)))) :=
  .extend existing ⟨[], fun tag => by cases tag.property⟩

theorem unguarded_cover_entries {prior : Arity J} {ctx : Context sig prior}
    (existing : FiniteGuardSlots ctx) {I : Type m} (sort : I → J.Obj) (cube : I → Nat) :
    (addUnguarded existing sort cube).guardCover.entries = existing.guardCover.entries.map Sum.inl := by
  change existing.guardCover.entries.map Sum.inl ++ [] = _
  exact List.append_nil _

variable {base : Signature J} {Label : Type m} (lookup : Label → base.Constructor)

/-- Any proper checked prefix inherits finite guarded-slot coverage
    from the entire source context. -/
theorem at_prefix {arity prior : Arity J} {earlier : Context (OperationReindex.indexed base lookup) arity}
    {complete : Context (OperationReindex.indexed base lookup) prior}
    (visible : OperationReindex.GuardPrefix base lookup earlier complete)
    (bounds : Nonempty (FiniteGuardSlots complete)) :
    Nonempty (FiniteGuardSlots earlier) := by
  induction visible with
  | immediate fields =>
    obtain ⟨data⟩ := bounds
    cases data with
    | extend prior _ => exact ⟨prior⟩
  | step fields _ ih =>
    obtain ⟨data⟩ := bounds
    cases data with
    | extend prior _ => exact ih ⟨prior⟩

end FiniteGuardSlots

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Join" => Table.appendChecked earlier.table (table branches) sorts Before Fresh

/-- Finite guarded-slot coverage of each actual checked constructor
    context supplies all source-local guard-test covers. -/
def BranchGuardedSlots : Prop :=
  ∀ branch (op : (branchView branches branch).Operation),
    Nonempty (FiniteGuardSlots ((branchDomains branches branch).context op))

theorem prefix_covers_of_guarded_slots (slots : BranchGuardedSlots branches) : SourcePrefixCovers branches := by
  intro branch op arity ctx actual
  obtain ⟨data⟩ := FiniteGuardSlots.at_prefix (jointRoot branches branch) actual (slots branch op)
  exact data.listing

theorem law_covers_of_guarded_slots (slots : BranchGuardedSlots branches) : SourceFreshLawCovers branches := by
  intro branch root choice
  obtain ⟨data⟩ := slots branch ⟨Sum.inr root, choice⟩
  exact data.listing

theorem guarded_slots_of_finite_arities
    (finite : ∀ branch (op : (branchView branches branch).Operation),
      Nonempty (FiniteArity ((branchView branches branch).head op).inputs)) :
    BranchGuardedSlots branches := by
  intro branch op
  obtain ⟨arity⟩ := finite branch op
  exact ⟨FiniteGuardSlots.fromFiniteArity arity ((branchDomains branches branch).context op)⟩

/-- A family of accepted branches with finite guarded layers gives
    back the actual canonical joint compiler result. -/
theorem canonical_replay_finite_guarded_slots (slots : BranchGuardedSlots branches) :
    let request := canonicalRequest branches
    let prefixes := prefix_covers_of_guarded_slots branches slots
    let laws := law_covers_of_guarded_slots branches slots
    ProfileCompiler.Independent.check request.written sortEq Assembly.classical request.joinedPolicy =
      some (canonicalAccepted branches (prefix_covers_of_source branches prefixes)
        (law_covers_of_source branches laws)).next.compiled :=
  canonical_compiler_replay_from_branch_covers branches
    (prefix_covers_of_guarded_slots branches slots) (law_covers_of_guarded_slots branches slots)

/-- Ordinary finite external arities generate all the needed guarded
    slot and test covers. The merge checker replays its exact output. -/
theorem canonical_replay_finite_arities
    (finite : ∀ branch (op : (branchView branches branch).Operation),
      Nonempty (FiniteArity ((branchView branches branch).head op).inputs)) :
    let request := canonicalRequest branches
    let slots := guarded_slots_of_finite_arities branches finite
    let prefixes := prefix_covers_of_guarded_slots branches slots
    let laws := law_covers_of_guarded_slots branches slots
    ProfileCompiler.Independent.check request.written sortEq Assembly.classical request.joinedPolicy =
      some (canonicalAccepted branches (prefix_covers_of_source branches prefixes)
        (law_covers_of_source branches laws)).next.compiled :=
  canonical_replay_finite_guarded_slots branches (guarded_slots_of_finite_arities branches finite)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
