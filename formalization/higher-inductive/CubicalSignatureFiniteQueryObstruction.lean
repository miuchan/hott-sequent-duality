import CubicalSignatureLocalRawSynthesis

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarationCompiler.FiniteQuery

/-- A terminating adaptive observation of an opaque countable family. -/
inductive Test
  | verdict (accepted : Bool)
  | query (address : Nat) (next : Bool → Test)

namespace Test

def run : Test → (Nat → Bool) → Bool
  | .verdict accepted, _ => accepted
  | .query address next, data => (next (data address)).run data

def observed : Test → (Nat → Bool) → List Nat
  | .verdict _, _ => []
  | .query address next, data => address :: (next (data address)).observed data

theorem same_run (test : Test) (first next : Nat → Bool)
    (same : ∀ address ∈ test.observed first, first address = next address) :
    test.run first = test.run next := by
  induction test with
  | verdict _ => rfl
  | query address children ih =>
    change (children (first address)).run first = (children (next address)).run next
    have found := same address (List.mem_cons_self)
    rw [← found]
    exact ih (first address) (fun index read => same index (List.mem_cons_of_mem _ read))

end Test

private def limit : List Nat → Nat
  | [] => 0
  | marker :: rest => max marker (limit rest)

private theorem member_le_limit {addresses : List Nat} {index : Nat} (found : index ∈ addresses) :
    index ≤ limit addresses := by
  induction addresses with
  | nil => exact False.elim ((List.not_mem_nil) found)
  | cons first rest ih =>
    rcases List.mem_cons.mp found with same | later
    · rw [same]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

private abbrev sorts := UnboundedProfile.sorts

def oneSort : HeadResolution.Names sorts.Obj where
  read token := if token = 0 then some () else none
  denotes token _ := token = 0
  exact_read := by intro token value; cases value; simp

/-- The written countable argument family requests the declared sort
    at the true coordinates and an unknown sort at the other coordinates. -/
def written (bits : Nat → Bool) : Written.{0} :=
  .product Nat (fun index => if bits index then 0 else 1) (fun _ => 0) (.result 0 0)

theorem reads_iff (bits : Nat → Bool) :
    (∃ declaration : Telescope sorts .empty, ∃ reader, Reads oneSort (written bits) declaration reader) ↔
      ∀ index, bits index = true := by
  constructor
  · rintro ⟨declaration, reader, accepted⟩
    cases accepted with
    | product observed tail =>
      intro index
      have chosen := observed index
      change (if bits index then 0 else 1) = 0 at chosen
      cases found : bits index <;> simp_all
  · intro available
    refine ⟨.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0), .smallProduct .result,
      .product (fun index => ?_) (.result rfl)⟩
    change (if bits index then 0 else 1) = 0
    rw [available index]
    rfl

theorem checker_iff (solver : Solver.{0}) (complete : solver.Complete) (bits : Nat → Bool) :
    (∃ accepted, check oneSort solver (written bits) .empty = some accepted) ↔ ∀ index, bits index = true :=
  (DeclarationCompiler.check_iff oneSort solver complete _ _).trans (reads_iff bits)

/-- No terminating finite-query test over the opaque branch bits
    recognizes exactly the accepted countable declarations. This
    also covers tests that choose the next index using earlier values. -/
theorem no_exact_finite_queries (solver : Solver.{0}) (complete : solver.Complete) (test : Test) :
    ¬ ∀ bits, test.run bits = true ↔ ∃ accepted, check oneSort solver (written bits) .empty = some accepted := by
  intro exactness
  let first : Nat → Bool := fun _ => true
  let hidden := limit (test.observed first) + 1
  let next : Nat → Bool := fun index => if index = hidden then false else true
  have same : test.run first = test.run next :=
    test.same_run first next fun index seen => by
      have before := member_le_limit seen
      have absent : index ≠ hidden := by
        dsimp [hidden]
        omega
      change true = (if index = hidden then false else true)
      rw [ite_eq_right absent]
  have firstAccepted := (exactness first).mpr ((checker_iff solver complete first).mpr (fun _ => rfl))
  have nextAccepted := (exactness next).mp (same.symm.trans firstAccepted)
  have impossible := (checker_iff solver complete next).mp nextAccepted hidden
  change (if hidden = hidden then false else true) = true at impossible
  simp at impossible

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarationCompiler.FiniteQuery
