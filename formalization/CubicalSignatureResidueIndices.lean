import CubicalSignatureMultivariateIndices

namespace NatCubical.SignatureResidueIndices

abbrev Polynomial := SignatureMultivariateIndices.Formula

/-- The period is one greater than the written parameter, so that every
    branch has a real residue class. Branch selectors may themselves
    use earlier cases and polynomial arithmetic. -/
inductive Formula (period depth : Nat) where
  | var (slot : Fin depth)
  | numeral (value : Nat)
  | add (first next : Formula period depth)
  | mul (first next : Formula period depth)
  | caseOf (probe : Formula period depth) (branch : Fin (period+1) → Formula period depth)

def residue (period value : Nat) : Fin (period+1) :=
  ⟨value % (period+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def extend {A : Type} {depth : Nat} (first : A) (earlier : Fin depth → A) : Fin (depth+1) → A :=
  fun slot => Fin.cases first earlier slot

theorem extend_eta {A : Type} {depth : Nat} (values : Fin (depth+1) → A) :
    extend (values 0) (fun i => values i.succ) = values := by
  funext slot
  exact Fin.cases (motive := fun i => extend (values 0) (fun j => values j.succ) i = values i)
    rfl (fun _ => rfl) slot

namespace Formula

variable {period depth target : Nat}

def evaluate (values : Fin depth → Nat) : Formula period depth → Nat
  | .var slot => values slot
  | .numeral value => value
  | .add first next => first.evaluate values + next.evaluate values
  | .mul first next => first.evaluate values * next.evaluate values
  | .caseOf probe branch => (branch (residue period (probe.evaluate values))).evaluate values

def replace (images : Fin depth → Formula period target) : Formula period depth → Formula period target
  | .var slot => images slot
  | .numeral value => .numeral value
  | .add first next => .add (first.replace images) (next.replace images)
  | .mul first next => .mul (first.replace images) (next.replace images)
  | .caseOf probe branch => .caseOf (probe.replace images) (fun group => (branch group).replace images)

theorem replace_evaluates (images : Fin depth → Formula period target) (values : Fin target → Nat) :
    (body : Formula period depth) → (body.replace images).evaluate values =
      body.evaluate (fun slot => (images slot).evaluate values)
  | .var _ => rfl
  | .numeral _ => rfl
  | .add first next => by rw [replace, evaluate, evaluate, replace_evaluates images values first, replace_evaluates images values next]
  | .mul first next => by rw [replace, evaluate, evaluate, replace_evaluates images values first, replace_evaluates images values next]
  | .caseOf probe branch => by
    rw [replace, evaluate, evaluate, replace_evaluates images values probe]
    exact replace_evaluates images values (branch (residue period (probe.evaluate (fun i => (images i).evaluate values))))

def fromPolynomial : Polynomial depth → Formula period depth
  | .var slot => .var slot
  | .numeral value => .numeral value
  | .add first next => .add (fromPolynomial first) (fromPolynomial next)
  | .mul first next => .mul (fromPolynomial first) (fromPolynomial next)

theorem fromPolynomial_correct (values : Fin depth → Nat) : (source : Polynomial depth) →
    (fromPolynomial (period := period) source).evaluate values = source.evaluate values
  | .var _ => rfl
  | .numeral _ => rfl
  | .add first next => by
    rw [fromPolynomial, evaluate, fromPolynomial_correct values first, fromPolynomial_correct values next,
      SignatureMultivariateIndices.Formula.evaluate]
  | .mul first next => by
    rw [fromPolynomial, evaluate, fromPolynomial_correct values first, fromPolynomial_correct values next,
      SignatureMultivariateIndices.Formula.evaluate]

/-- Equal residues of all variables determine the residue of every
    expression, including the choice of each nested branch. -/
theorem congruent (first next : Fin depth → Nat)
    (agree : ∀ i, first i % (period+1) = next i % (period+1)) :
    (source : Formula period depth) →
      source.evaluate first % (period+1) = source.evaluate next % (period+1)
  | .var slot => agree slot
  | .numeral _ => rfl
  | .add before after => by
    change (before.evaluate first + after.evaluate first) % (period+1) =
      (before.evaluate next + after.evaluate next) % (period+1)
    rw [Nat.add_mod, congruent first next agree before, congruent first next agree after, ← Nat.add_mod]
  | .mul before after => by
    change (before.evaluate first * after.evaluate first) % (period+1) =
      (before.evaluate next * after.evaluate next) % (period+1)
    rw [Nat.mul_mod, congruent first next agree before, congruent first next agree after, ← Nat.mul_mod]
  | .caseOf probe branch => by
    have selected : residue period (probe.evaluate first) = residue period (probe.evaluate next) :=
      Fin.ext (congruent first next agree probe)
    rw [evaluate, evaluate, selected]
    exact congruent first next agree (branch (residue period (probe.evaluate next)))

abbrev Remainders (period depth : Nat) := Fin depth → Fin (period+1)

def point (remainders : Remainders period depth) (quotients : Fin depth → Nat) : Fin depth → Nat :=
  fun slot => (period+1) * quotients slot + (remainders slot).val

theorem point_residue (remainders : Remainders period depth) (quotients : Fin depth → Nat) (slot : Fin depth) :
    residue period (point remainders quotients slot) = remainders slot := by
  apply Fin.ext
  change ((period+1) * quotients slot + (remainders slot).val) % (period+1) = (remainders slot).val
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (remainders slot).isLt]

/-- On a residue class the variables are represented by their still
    unbounded quotients. Every case then specializes to one branch. -/
def specialize (remainders : Remainders period depth) : Formula period depth → Polynomial depth
  | .var slot => .add (.mul (.numeral (period+1)) (.var slot)) (.numeral (remainders slot).val)
  | .numeral value => .numeral value
  | .add first next => .add (first.specialize remainders) (next.specialize remainders)
  | .mul first next => .mul (first.specialize remainders) (next.specialize remainders)
  | .caseOf probe branch =>
    (branch (residue period (probe.evaluate (fun slot => (remainders slot).val)))).specialize remainders

theorem specialize_correct (remainders : Remainders period depth) (quotients : Fin depth → Nat) :
    (source : Formula period depth) → (source.specialize remainders).evaluate quotients =
      source.evaluate (point remainders quotients)
  | .var _ => rfl
  | .numeral _ => rfl
  | .add first next => by
    rw [specialize, SignatureMultivariateIndices.Formula.evaluate, specialize_correct remainders quotients first,
      specialize_correct remainders quotients next, evaluate]
  | .mul first next => by
    rw [specialize, SignatureMultivariateIndices.Formula.evaluate, specialize_correct remainders quotients first,
      specialize_correct remainders quotients next, evaluate]
  | .caseOf probe branch => by
    have same : residue period (probe.evaluate (point remainders quotients)) =
        residue period (probe.evaluate (fun slot => (remainders slot).val)) := by
      apply Fin.ext
      apply congruent
      intro slot
      exact (congrArg Fin.val (point_residue remainders quotients slot)).trans
        (Nat.mod_eq_of_lt (remainders slot).isLt).symm
    rw [specialize, evaluate, same]
    exact specialize_correct remainders quotients _

private def vectors (period : Nat) : (depth : Nat) → List (Remainders period depth)
  | 0 => [fun slot => slot.elim0]
  | depth+1 =>
    (List.ofFn (fun i : Fin (period+1) => i)).flatMap fun first =>
      (vectors period depth).map (extend first)

private theorem vectors_cover (period : Nat) : (depth : Nat) → (remainders : Remainders period depth) →
    remainders ∈ vectors period depth
  | 0, remainders => by
    have only : remainders = (fun slot => slot.elim0) := funext fun slot => slot.elim0
    simp only [vectors, List.mem_singleton, only]
  | depth+1, remainders => by
    apply List.mem_flatMap.mpr
    refine ⟨remainders 0, ?_, ?_⟩
    · exact List.mem_ofFn.mpr ⟨remainders 0, rfl⟩
    · exact List.mem_map.mpr ⟨fun i => remainders i.succ,
        vectors_cover period depth (fun i => remainders i.succ), extend_eta remainders⟩

abbrev Comparison (first next : Formula period depth) :=
  PSum (∀ values, first.evaluate values = next.evaluate values)
    {values : Fin depth → Nat // first.evaluate values ≠ next.evaluate values}

private def compareClasses (first next : Formula period depth) :
    (classes : List (Remainders period depth)) →
    PSum (∀ rest ∈ classes, ∀ quotients,
      (first.specialize rest).evaluate quotients = (next.specialize rest).evaluate quotients)
      {values : Fin depth → Nat // first.evaluate values ≠ next.evaluate values}
  | [] => .inl fun _ impossible => (List.not_mem_nil impossible).elim
  | rest :: classes =>
    match (first.specialize rest).compare (next.specialize rest) with
    | .inr refuted => .inr ⟨point rest refuted.val, fun same => refuted.property
        ((first.specialize_correct rest refuted.val).trans (same.trans (next.specialize_correct rest refuted.val).symm))⟩
    | .inl agreed =>
      match compareClasses first next classes with
      | .inr refuted => .inr refuted
      | .inl more => .inl fun group membership =>
        (List.mem_cons.mp membership).elim (fun equal => equal.symm ▸ agreed) (more group)

/-- A finite residue refinement followed by exact polynomial comparison
    decides equality over all valuations and can return an actual
    valuation where the equations fail. -/
def compare (first next : Formula period depth) : Comparison first next :=
  match compareClasses first next (vectors period depth) with
  | .inr unequal => .inr unequal
  | .inl same => .inl fun values => by
    let remainders := fun slot => residue period (values slot)
    let quotients := fun slot => values slot / (period+1)
    have splits : point remainders quotients = values :=
      funext fun slot => Nat.div_add_mod (values slot) (period+1)
    have result := same remainders (vectors_cover period depth remainders) quotients
    rw [specialize_correct, specialize_correct, splits] at result
    exact result

end Formula
end NatCubical.SignatureResidueIndices
