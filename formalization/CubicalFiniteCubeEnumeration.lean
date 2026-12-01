import CubicalPresheafKan

namespace NatCubical.Glue.Sections.FiniteCubeEnumeration

open BoundSides (CubeSub Dimension Profile profileDimension signed)
open CCHMGeometry (Literal Formula)

private def subsequences {α : Type} : List α → List (List α)
  | [] => [[]]
  | first :: rest =>
    let without := subsequences rest
    without ++ without.map (List.cons first)

private theorem filter_mem_subsequences {α : Type} (predicate : α → Bool) (items : List α) :
    items.filter predicate ∈ subsequences items := by
  induction items with
  | nil => simp [subsequences]
  | cons first rest inside =>
    cases h : predicate first
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, subsequences]
      exact List.mem_append_left _ inside
    · simp only [List.filter_cons, h, ↓reduceIte, subsequences]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨rest.filter predicate, inside, rfl⟩)

def atoms (d : Nat) : Profile d :=
  (List.finRange d).flatMap (fun name => [(name, false), (name, true)])

theorem mem_atoms (literal : Fin d × Bool) : literal ∈ atoms d := by
  rcases literal with ⟨name, sign⟩
  exact List.mem_flatMap.mpr ⟨name, List.mem_finRange name, by cases sign <;> simp⟩

/-- All clauses drawn from the fixed list of signed atoms, including
    the empty clause. Positive and negative atoms are independent here. -/
def clauses (d : Nat) : List (Profile d) :=
  subsequences (atoms d)

def normalizedClause (clause : Profile d) : Profile d :=
  (atoms d).filter clause.contains

theorem normalizedClause_enumerated (clause : Profile d) :
    normalizedClause clause ∈ clauses d :=
  filter_mem_subsequences clause.contains (atoms d)

theorem in_normalizedClause (clause : Profile d) (literal : Fin d × Bool) :
    literal ∈ normalizedClause clause ↔ literal ∈ clause := by
  simp [normalizedClause, mem_atoms]

def joinClauses : List (Profile d) → Dimension d
  | [] => .bottom
  | first :: rest => .join (profileDimension first) (joinClauses rest)

private theorem joinClauses_erase (items : List (Profile d)) :
    (joinClauses items).erase = CCHMGeometry.fromClauses (items.map signed) := by
  induction items with
  | nil => rfl
  | cons first rest same =>
    simp only [joinClauses, Dimension.erase, List.map_cons, CCHMGeometry.fromClauses, BoundSides.profileDimension_erase, same]

/-- A finite DNF enumeration covers every evaluation class of signed De
    Morgan expressions in the given finite context. -/
def dimensions (d : Nat) : List (Dimension d) :=
  (subsequences (clauses d)).map joinClauses

private def normalizedClauses (dimension : Dimension d) : List (Profile d) :=
  (clauses d).filter (dimension.clauses.map normalizedClause).contains

private theorem in_normalizedClauses (dimension : Dimension d) (profile : Profile d) :
    profile ∈ normalizedClauses dimension ↔ ∃ clause ∈ dimension.clauses, normalizedClause clause = profile := by
  simp only [normalizedClauses, List.mem_filter, List.contains_iff_mem, List.mem_map]
  constructor
  · exact And.right
  · rintro ⟨clause, inClause, rfl⟩
    exact ⟨normalizedClause_enumerated clause, clause, inClause, rfl⟩

private theorem eval_signed_iff (items : List (Profile d)) (valuation : Literal → Bool) :
    (∃ clause ∈ items.map signed, ∀ l ∈ clause, valuation l = true) ↔
      ∃ clause ∈ items, ∀ l ∈ clause, valuation (l.1.val, l.2) = true := by
  constructor
  · rintro ⟨erased, inErased, valued⟩
    obtain ⟨clause, inside, rfl⟩ := List.mem_map.mp inErased
    exact ⟨clause, inside, fun literal found => valued _ (List.mem_map.mpr ⟨literal, found, rfl⟩)⟩
  · rintro ⟨clause, inside, valued⟩
    refine ⟨signed clause, List.mem_map.mpr ⟨clause, inside, rfl⟩, ?_⟩
    intro literal found
    obtain ⟨typed, appears, rfl⟩ := List.mem_map.mp found
    exact valued typed appears

theorem eval_join (items : List (Profile d)) (valuation : Literal → Bool) :
    (joinClauses items).erase.eval valuation = true ↔
      ∃ clause ∈ items, ∀ l ∈ clause, valuation (l.1.val, l.2) = true := by
  rw [joinClauses_erase, CCHMGeometry.eval_fromClauses]
  exact eval_signed_iff _ valuation

theorem eval_dimension (dimension : Dimension d) (valuation : Literal → Bool) :
    dimension.erase.eval valuation = true ↔
      ∃ clause ∈ dimension.clauses, ∀ l ∈ clause, valuation (l.1.val, l.2) = true := by
  rw [CCHMGeometry.eval_iff_clause, BoundSides.Dimension.erase_clauses]
  exact eval_signed_iff _ valuation

private theorem eval_normalized (dimension : Dimension d) (valuation : Literal → Bool) :
    (joinClauses (normalizedClauses dimension)).erase.eval valuation = dimension.erase.eval valuation := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_join, eval_dimension]
  constructor
  · rintro ⟨profile, inside, holds⟩
    obtain ⟨clause, given, rfl⟩ := (in_normalizedClauses dimension profile).mp inside
    exact ⟨clause, given, fun literal inClause => holds literal ((in_normalizedClause clause literal).mpr inClause)⟩
  · rintro ⟨clause, given, holds⟩
    exact ⟨normalizedClause clause, (in_normalizedClauses dimension _).mpr ⟨clause, given, rfl⟩,
      fun literal included => holds literal ((in_normalizedClause clause literal).mp included)⟩

theorem dimensions_complete (dimension : Dimension d) :
    ∃ representative ∈ dimensions d, ∀ valuation, representative.erase.eval valuation = dimension.erase.eval valuation :=
  ⟨joinClauses (normalizedClauses dimension),
    List.mem_map.mpr ⟨normalizedClauses dimension,
      filter_mem_subsequences (dimension.clauses.map normalizedClause).contains (clauses d), rfl⟩,
    eval_normalized dimension⟩

/-- The finite product of the dimension enumerations, one for every
    source name. -/
def cubeMaps : (d e : Nat) → List (CubeSub d e)
  | 0, _ => [Fin.elim0]
  | d+1, e => (dimensions e).flatMap (fun first =>
    (cubeMaps d e).map (fun rest => Fin.cases first rest))

theorem cubeMaps_complete (sub : CubeSub d e) :
    ∃ representative ∈ cubeMaps d e, CubeEquivalent representative sub := by
  induction d with
  | zero => exact ⟨Fin.elim0, by simp [cubeMaps], fun index => Fin.elim0 index⟩
  | succ d ih =>
    obtain ⟨first, included, eval⟩ := dimensions_complete (sub 0)
    obtain ⟨rest, member, values⟩ := ih (fun index => sub index.succ)
    refine ⟨Fin.cases first rest, List.mem_flatMap.mpr ⟨first, included, List.mem_map.mpr ⟨rest, member, rfl⟩⟩, ?_⟩
    intro index
    exact Fin.cases eval values index

/-- Check subsets depth first, stopping as soon as a predicate fails. -/
def allSubsets {α : Type} : List α → (List α → Bool) → Bool
  | [], test => test []
  | first :: rest, test =>
    if allSubsets rest test then
      allSubsets rest (fun subset => test (first :: subset))
    else
      false

theorem allSubsets_iff {α : Type} (items : List α) (test : List α → Bool) :
    allSubsets items test = true ↔ ∀ subset ∈ subsequences items, test subset = true := by
  induction items generalizing test with
  | nil => simp [allSubsets, subsequences]
  | cons first rest ih =>
    change (if allSubsets rest test then allSubsets rest (fun subset => test (first :: subset)) else false) = true ↔
      ∀ subset ∈ subsequences rest ++ (subsequences rest).map (List.cons first), test subset = true
    constructor
    · intro result
      have skipped : allSubsets rest test = true := by
        cases found : allSubsets rest test <;> simp_all
      have taken : allSubsets rest (fun subset => test (first :: subset)) = true := by
        simpa only [skipped, ↓reduceIte] using result
      intro subset listed
      rcases List.mem_append.mp listed with left | right
      · exact (ih test).mp skipped subset left
      · obtain ⟨remaining, inside, rfl⟩ := List.mem_map.mp right
        exact (ih (fun selected => test (first :: selected))).mp taken remaining inside
    · intro every
      have skipped : allSubsets rest test = true := (ih test).mpr (fun subset inside =>
        every subset (List.mem_append_left _ inside))
      have taken : allSubsets rest (fun subset => test (first :: subset)) = true :=
        (ih (fun subset => test (first :: subset))).mpr (fun subset inside =>
          every (first :: subset) (List.mem_append_right _ (List.mem_map.mpr ⟨subset, inside, rfl⟩)))
      rw [skipped, taken]
      rfl

/-- Traverse the dimension representatives without allocating the list
    of candidate DNF expressions. -/
def allDimension (d : Nat) (test : Dimension d → Bool) : Bool :=
  allSubsets (clauses d) (fun subset => test (joinClauses subset))

theorem allDimension_iff (d : Nat) (test : Dimension d → Bool) :
    allDimension d test = true ↔ ∀ value ∈ dimensions d, test value = true := by
  rw [allDimension, allSubsets_iff]
  constructor
  · intro every value listed
    obtain ⟨subset, inside, rfl⟩ := List.mem_map.mp listed
    exact every subset inside
  · intro every subset inside
    exact every (joinClauses subset) (List.mem_map.mpr ⟨subset, inside, rfl⟩)

/-- Traverse the finite product one source name at a time, stopping at
    the first failing cube map. -/
def allCubeMaps : (d e : Nat) → (CubeSub d e → Bool) → Bool
  | 0, _, test => test Fin.elim0
  | d+1, e, test =>
    allDimension e (fun first => allCubeMaps d e (fun rest => test (Fin.cases first rest)))

theorem allCubeMaps_iff (d e : Nat) (test : CubeSub d e → Bool) :
    allCubeMaps d e test = true ↔ ∀ sub ∈ cubeMaps d e, test sub = true := by
  induction d with
  | zero => simp [allCubeMaps, cubeMaps]
  | succ d ih =>
    rw [allCubeMaps, allDimension_iff]
    constructor
    · intro every sub listed
      obtain ⟨first, included, composed⟩ := List.mem_flatMap.mp listed
      obtain ⟨rest, inside, rfl⟩ := List.mem_map.mp composed
      exact (ih (fun rest => test (Fin.cases first rest))).mp (every first included) rest inside
    · intro every first included
      apply (ih (fun rest => test (Fin.cases first rest))).mpr
      intro rest inside
      exact every (Fin.cases first rest) (List.mem_flatMap.mpr
        ⟨first, included, List.mem_map.mpr ⟨rest, inside, rfl⟩⟩)

theorem allDimension_eq_all (d : Nat) (test : Dimension d → Bool) :
    allDimension d test = (dimensions d).all test :=
  Bool.eq_iff_iff.mpr ((allDimension_iff d test).trans List.all_eq_true.symm)

theorem allCubeMaps_eq_all (d e : Nat) (test : CubeSub d e → Bool) :
    allCubeMaps d e test = (cubeMaps d e).all test :=
  Bool.eq_iff_iff.mpr ((allCubeMaps_iff d e test).trans List.all_eq_true.symm)


end NatCubical.Glue.Sections.FiniteCubeEnumeration
