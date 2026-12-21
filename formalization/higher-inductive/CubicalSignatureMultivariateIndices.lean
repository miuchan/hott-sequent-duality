import CubicalSignatureIndexPolynomials

namespace NatCubical.SignatureMultivariateIndices

open SignatureIndexPolynomials

/-- Polynomial variables are the actual sequence of enclosing constructor
    indices. A new group introduces one more variable at position zero. -/
inductive Formula (depth : Nat) where
  | var (slot : Fin depth)
  | numeral (n : Nat)
  | add (first next : Formula depth)
  | mul (first next : Formula depth)

namespace Formula

def evaluate {depth : Nat} (values : Fin depth → Nat) : Formula depth → Nat
  | .var slot => values slot
  | .numeral n => n
  | .add first next => first.evaluate values + next.evaluate values
  | .mul first next => first.evaluate values * next.evaluate values

def replace {depth target : Nat} (env : Fin depth → Formula target) : Formula depth → Formula target
  | .var slot => env slot
  | .numeral n => .numeral n
  | .add first next => .add (first.replace env) (next.replace env)
  | .mul first next => .mul (first.replace env) (next.replace env)

theorem replace_evaluates {depth target : Nat} (env : Fin depth → Formula target) (values : Fin target → Nat) :
    (source : Formula depth) → (source.replace env).evaluate values =
      source.evaluate (fun slot => (env slot).evaluate values)
  | .var _ => rfl
  | .numeral _ => rfl
  | .add first next => by rw [replace, evaluate, evaluate, replace_evaluates env values first, replace_evaluates env values next]
  | .mul first next => by rw [replace, evaluate, evaluate, replace_evaluates env values first, replace_evaluates env values next]

def ofUnivariate {depth : Nat} (coordinate : Formula depth) :
    SignatureIndexPolynomials.Formula → Formula depth
  | .index => coordinate
  | .numeral n => .numeral n
  | .add first next => .add (ofUnivariate coordinate first) (ofUnivariate coordinate next)
  | .mul first next => .mul (ofUnivariate coordinate first) (ofUnivariate coordinate next)
  | .compose outer inner => ofUnivariate (ofUnivariate coordinate inner) outer

theorem ofUnivariate_correct {depth : Nat} (values : Fin depth → Nat) :
    (source : SignatureIndexPolynomials.Formula) → ∀ coordinate : Formula depth,
      (ofUnivariate coordinate source).evaluate values = source.eval (coordinate.evaluate values)
  | .index, _ => rfl
  | .numeral _, _ => rfl
  | .add first next, coordinate =>
    by rw [ofUnivariate, evaluate, ofUnivariate_correct values first, ofUnivariate_correct values next,
      SignatureIndexPolynomials.Formula.eval]
  | .mul first next, coordinate =>
    by rw [ofUnivariate, evaluate, ofUnivariate_correct values first, ofUnivariate_correct values next,
      SignatureIndexPolynomials.Formula.eval]
  | .compose outer inner, coordinate => by
    rw [ofUnivariate, ofUnivariate_correct values outer, ofUnivariate_correct values inner, SignatureIndexPolynomials.Formula.eval]

end Formula

private abbrev Rows (depth : Nat) := List (Formula depth)

namespace Rows

variable {depth : Nat}

def add : Rows depth → Rows depth → Rows depth
  | [], next => next
  | first, [] => first
  | a :: first, b :: next => Formula.add a b :: add first next

def scale (factor : Formula depth) (entries : Rows depth) : Rows depth :=
  entries.map (Formula.mul factor)

def mul : Rows depth → Rows depth → Rows depth
  | [], _ => []
  | a :: first, next => add (scale a next) (.numeral 0 :: mul first next)

def digits (values : Fin depth → Nat) (row : Rows depth) : List Nat :=
  row.map (Formula.evaluate values)

theorem digits_add (values : Fin depth → Nat) : ∀ (first next : Rows depth),
    digits values (add first next) = Coefficients.plus (digits values first) (digits values next)
  | [], next => rfl
  | a :: first, [] => rfl
  | a :: first, b :: next => by
    change (a.evaluate values + b.evaluate values) :: digits values (add first next) =
      (a.evaluate values + b.evaluate values) :: Coefficients.plus (digits values first) (digits values next)
    rw [digits_add values first next]

theorem digits_scale (values : Fin depth → Nat) (factor : Formula depth) : ∀ (entries : Rows depth),
    digits values (scale factor entries) = Coefficients.scale (factor.evaluate values) (digits values entries)
  | [] => rfl
  | a :: rest => by
    change (factor.evaluate values * a.evaluate values) :: digits values (scale factor rest) =
      (factor.evaluate values * a.evaluate values) :: Coefficients.scale (factor.evaluate values) (digits values rest)
    rw [digits_scale values factor rest]

theorem digits_mul (values : Fin depth → Nat) : ∀ (first next : Rows depth),
    digits values (mul first next) = Coefficients.times (digits values first) (digits values next)
  | [], _ => rfl
  | a :: first, next => by
    rw [mul, digits_add, digits_scale]
    change Coefficients.plus _ (0 :: digits values (mul first next)) =
      Coefficients.plus _ (0 :: Coefficients.times (digits values first) (digits values next))
    rw [digits_mul values first next]

end Rows

namespace Formula

def collect {depth : Nat} : Formula (depth+1) → Rows depth
  | .var slot => Fin.cases (motive := fun _ => Rows depth) [.numeral 0, .numeral 1] (fun older => [.var older]) slot
  | .numeral n => [.numeral n]
  | .add first next => Rows.add first.collect next.collect
  | .mul first next => Rows.mul first.collect next.collect

theorem collect_evaluates {depth : Nat} (values : Fin (depth+1) → Nat) : (source : Formula (depth+1)) →
    Coefficients.value (values 0) (Rows.digits (fun i => values i.succ) source.collect) = source.evaluate values
  | .var slot => by
    refine Fin.cases (motive := fun slot => Coefficients.value (values 0)
      (Rows.digits (fun i => values i.succ) (Formula.var slot).collect) = values slot) ?_ (fun older => ?_) slot
    · change 0 + values 0 * (1 + values 0 * 0) = values 0
      simp
    · change values older.succ + values 0 * 0 = values older.succ
      simp
  | .numeral k => by change k + values 0 * 0 = k; simp
  | .add first next => by
    rw [collect, Rows.digits_add, Coefficients.value_plus, collect_evaluates values first,
      collect_evaluates values next, evaluate]
  | .mul first next => by
    rw [collect, Rows.digits_mul, Coefficients.value_times, collect_evaluates values first,
      collect_evaluates values next, evaluate]

private abbrev Valuation (depth : Nat) := Fin depth → Nat
abbrev Comparison {depth : Nat} (first next : Formula depth) :=
  PSum (∀ values, first.evaluate values = next.evaluate values)
    {values : Valuation depth // first.evaluate values ≠ next.evaluate values}

private def RowEvidence (first next : Rows depth) :=
  PSum (∀ values (degree : Nat), (first.getD degree (.numeral 0)).evaluate values =
    (next.getD degree (.numeral 0)).evaluate values)
    {witness : Valuation depth × Nat //
      (first.getD witness.2 (.numeral 0)).evaluate witness.1 ≠ (next.getD witness.2 (.numeral 0)).evaluate witness.1}

private theorem digit_succ (row : Rows depth) (degree : Nat) :
    row.getD (degree+1) (.numeral 0) = row.tail.getD degree (.numeral 0) := by
  cases row <;> simp

private def extendComparison (first next : Rows depth)
    (head : Comparison (first.getD 0 (.numeral 0)) (next.getD 0 (.numeral 0)))
    (rest : RowEvidence first.tail next.tail) : RowEvidence first next :=
  match head with
  | .inr bad => .inr ⟨(bad.val, 0), bad.property⟩
  | .inl same =>
    match rest with
    | .inl equal => .inl fun values degree => by
      cases degree with
      | zero => exact same values
      | succ degree => rw [digit_succ, digit_succ]; exact equal values degree
    | .inr bad => .inr ⟨(bad.val.1, bad.val.2+1), by
      change (first.getD (bad.val.2+1) (.numeral 0)).evaluate bad.val.1 ≠
        (next.getD (bad.val.2+1) (.numeral 0)).evaluate bad.val.1
      rw [digit_succ, digit_succ]
      exact bad.property⟩

private def compareRows (compare : ∀ first next : Formula depth, Comparison first next) :
    (first next : Rows depth) → RowEvidence first next
  | [], [] => .inl fun _ _ => rfl
  | [], a :: next =>
    extendComparison [] (a :: next) (compare (.numeral 0) a) (compareRows compare [] next)
  | a :: first, [] =>
    extendComparison (a :: first) [] (compare a (.numeral 0)) (compareRows compare first [])
  | a :: first, b :: next =>
    extendComparison (a :: first) (b :: next) (compare a b) (compareRows compare first next)
  termination_by first next => first.length + next.length
  decreasing_by all_goals simp <;> omega

private theorem digits_at (values : Valuation depth) :
    ∀ (row : Rows depth) (degree : Nat),
    (Rows.digits values row).getD degree 0 = (row.getD degree (.numeral 0)).evaluate values
  | [], _ => rfl
  | a :: row, 0 => rfl
  | a :: row, n+1 => by
    simp only [Rows.digits, List.map_cons, List.getD_cons_succ]
    exact digits_at values row n

private theorem at_trim : ∀ (row : List Nat) (degree : Nat),
    (Coefficients.trim row).getD degree 0 = row.getD degree 0
  | [], _ => rfl
  | a :: row, degree => by
    rw [Coefficients.trim]
    split
    · rename_i zero
      cases degree with
      | zero => simpa using zero.1.symm
      | succ degree =>
        rw [List.getD_cons_succ, ← at_trim row degree, zero.2]
        simp
    · cases degree with
      | zero => rfl
      | succ degree => simpa only [List.getD_cons_succ] using at_trim row degree

private theorem value_equal_at (n : Nat) : ∀ (first next : List Nat),
    (∀ index, first.getD index 0 = next.getD index 0) →
      Coefficients.value n first = Coefficients.value n next
  | [], [], _ => rfl
  | [], b :: next, values => by
    have head : 0 = b := values 0
    have rest := value_equal_at n [] next (fun i => values (i+1))
    simp only [Coefficients.value] at rest ⊢
    rw [← head, ← rest]
    simp
  | a :: first, [], values => by
    have head : a = 0 := values 0
    have rest := value_equal_at n first [] (fun i => values (i+1))
    simp only [Coefficients.value] at rest ⊢
    rw [head, rest]
    simp
  | a :: first, b :: next, values => by
    have head : a = b := values 0
    have rest := value_equal_at n first next (fun i => values (i+1))
    simp only [Coefficients.value, head, rest]
  termination_by first next => first.length + next.length
  decreasing_by all_goals simp <;> omega

/-- Specialize the older coordinates at the recursively found witness.
    An explicit base evaluation distinguishes the remaining coefficient
    vectors. The returned valuation refutes equality of the inputs. -/
def compare : ∀ {depth} (first next : Formula depth), Comparison first next
  | 0, first, next =>
    let absent : Valuation 0 := fun i => i.elim0
    if same : first.evaluate absent = next.evaluate absent then
      .inl fun values => by
        have equal : values = absent := funext fun i => i.elim0
        rw [equal, same]
    else .inr ⟨absent, same⟩
  | depth+1, first, next =>
    match compareRows (fun a b => compare a b) first.collect next.collect with
    | .inl equal => .inl fun vals => by
      rw [← collect_evaluates vals first, ← collect_evaluates vals next]
      apply value_equal_at
      intro degree
      rw [digits_at, digits_at]
      exact equal (fun slot => vals slot.succ) degree
    | .inr ⟨⟨older, degree⟩, different⟩ =>
      let firstDigits := Rows.digits older first.collect
      let nextDigits := Rows.digits older next.collect
      let n := Coefficients.distinguishingIndex (Coefficients.trim firstDigits) (Coefficients.trim nextDigits)
      let vals : Valuation (depth+1) := Fin.cases n older
      .inr ⟨vals, by
        have unequal : Coefficients.trim firstDigits ≠ Coefficients.trim nextDigits := fun same =>
          different (by
            have digit := congrArg (fun (entries : List Nat) => entries.getD degree 0) same
            rw [at_trim, at_trim, digits_at, digits_at] at digit
            exact digit)
        intro same
        have unacceptable := Coefficients.different_value (Coefficients.trim_canonical firstDigits)
          (Coefficients.trim_canonical nextDigits) unequal
        apply unacceptable
        rw [Coefficients.trim_value, Coefficients.trim_value]
        exact (collect_evaluates vals first).trans (same.trans (collect_evaluates vals next).symm)⟩

end Formula
end NatCubical.SignatureMultivariateIndices
