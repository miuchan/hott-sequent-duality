import Lean

namespace NatCubical.SignatureIndexPolynomials

/-- A source formula has one unbounded natural index. Composition
    substitutes one entire index expression into another. -/
inductive Formula where
  | index
  | numeral (n : Nat)
  | add (left right : Formula)
  | mul (left right : Formula)
  | compose (outer inner : Formula)

namespace Formula

def eval (n : Nat) : Formula → Nat
  | .index => n
  | .numeral k => k
  | .add first next => first.eval n + next.eval n
  | .mul first next => first.eval n * next.eval n
  | .compose outer inner => outer.eval (inner.eval n)

end Formula

namespace Coefficients

/-- Coefficients run from constant to leading coefficient. -/
def value (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: after => a + x * value x after

def plus : List Nat → List Nat → List Nat
  | [], next => next
  | first, [] => first
  | a :: first, b :: next => (a + b) :: plus first next

def scale (a : Nat) (entries : List Nat) : List Nat := entries.map (a * ·)

def times : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: first, next => plus (scale a next) (0 :: times first next)

def substitute : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: first, argument => plus [a] (times argument (substitute first argument))

theorem value_plus (x : Nat) : ∀ first next, value x (plus first next) = value x first + value x next
  | [], next => by simp only [plus, value, Nat.zero_add]
  | a :: first, [] => by simp only [plus, value, Nat.add_zero]
  | a :: first, b :: next => by
    simp only [plus, value, value_plus x first next, Nat.mul_add]
    ac_rfl

theorem value_scale (x a : Nat) : ∀ entries, value x (scale a entries) = a * value x entries
  | [] => by simp only [scale, List.map_nil, value, Nat.mul_zero]
  | b :: rest => by
    change a * b + x * value x (scale a rest) = a * (b + x * value x rest)
    rw [value_scale x a rest, Nat.mul_add]
    ac_rfl

theorem value_times (x : Nat) : ∀ first next, value x (times first next) = value x first * value x next
  | [], _ => by simp only [times, value, Nat.zero_mul]
  | a :: first, next => by
    simp only [times, value_plus, value_scale, value, value_times x first, Nat.zero_add, Nat.add_mul]
    ac_rfl

theorem value_substitute (x : Nat) : ∀ first argument,
    value x (substitute first argument) = value (value x argument) first
  | [], _ => rfl
  | a :: first, argument => by
    simp only [substitute, value_plus, value, value_times, value_substitute x first, Nat.mul_zero, Nat.add_zero]

/-- Trailing zero coefficients are removed. Internal zero digits retain
    the places of the higher coefficients. -/
def trim : List Nat → List Nat
  | [] => []
  | a :: entries =>
    let rest := trim entries
    if a = 0 ∧ rest = [] then [] else a :: rest

def Canonical : List Nat → Prop
  | [] => True
  | a :: rest => Canonical rest ∧ (rest = [] → a ≠ 0)

theorem trim_value (x : Nat) : ∀ entries, value x (trim entries) = value x entries
  | [] => rfl
  | a :: rest => by
    rw [trim]
    split
    · rename_i zero
      have old := (trim_value x rest).symm
      rw [zero.2] at old
      simp only [value, zero.1, old, Nat.mul_zero, Nat.zero_add]
    · simp only [value, trim_value x rest]

theorem trim_canonical : ∀ entries, Canonical (trim entries)
  | [] => True.intro
  | a :: rest => by
    rw [trim]
    split
    · exact True.intro
    · rename_i carry
      exact ⟨trim_canonical rest, fun empty zero => carry ⟨zero, empty⟩⟩

private def Small (base : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a < base ∧ Small base rest

private theorem small_of_sum (base : Nat) : ∀ entries, entries.sum < base → Small base entries
  | [], _ => True.intro
  | a :: rest, bounded => by
    change a + rest.sum < base at bounded
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bounded,
      small_of_sum base rest (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bounded)⟩

private theorem canonical_positive (base : Nat) (positive : 0 < base) : ∀ entries,
    Canonical entries → entries ≠ [] → 0 < value base entries
  | [], _, nonempty => (nonempty rfl).elim
  | a :: rest, canonical, _ => by
    cases rest with
    | nil =>
      have digit := Nat.pos_of_ne_zero (canonical.2 rfl)
      simpa only [value, Nat.mul_zero, Nat.add_zero] using digit
    | cons b next =>
      have suffix := canonical_positive base positive (b :: next) canonical.1 (List.cons_ne_nil _ _)
      exact Nat.lt_of_lt_of_le (Nat.mul_pos positive suffix) (Nat.le_add_left _ _)

/-- Canonical coefficient tables with digits below a positive base
    can be recovered uniquely from their value at that base. -/
private theorem value_inj (base : Nat) (positive : 0 < base) : ∀ a b,
    Canonical a → Canonical b → Small base a → Small base b → value base a = value base b → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], b :: next, _, canonB, _, _, same =>
    (Nat.ne_of_gt (canonical_positive base positive (b :: next) canonB (List.cons_ne_nil _ _)) same.symm).elim
  | a :: first, [], canonA, _, _, _, same =>
    (Nat.ne_of_gt (canonical_positive base positive (a :: first) canonA (List.cons_ne_nil _ _)) same).elim
  | a :: first, b :: next, canonA, canonB, smallA, smallB, same => by
    have digits := congrArg (· % base) same
    have head : a = b := by
      simpa only [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt smallA.1, Nat.mod_eq_of_lt smallB.1] using digits
    cases head
    have tails : value base first = value base next :=
      Nat.mul_left_cancel positive (Nat.add_left_cancel same)
    exact congrArg (List.cons a) (value_inj base positive first next canonA.1 canonB.1 smallA.2 smallB.2 tails)

/-- A coefficient discrepancy has an explicit natural counterexample.
    The base is chosen from the coefficients, and the digit proof above
    establishes the implication for arbitrary degree. -/
def distinguishingIndex (first next : List Nat) : Nat :=
  max first.sum next.sum + 2

theorem different_value {first next : List Nat} (canonA : Canonical first) (canonB : Canonical next)
    (different : first ≠ next) :
    value (distinguishingIndex first next) first ≠ value (distinguishingIndex first next) next := by
  let base := distinguishingIndex first next
  have belowA : first.sum < base := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (by
    change max first.sum next.sum < max first.sum next.sum + 2
    exact Nat.lt_add_of_pos_right (by decide))
  have belowB : next.sum < base := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (by
    change max first.sum next.sum < max first.sum next.sum + 2
    exact Nat.lt_add_of_pos_right (by decide))
  intro same
  exact different (value_inj base (Nat.lt_of_le_of_lt (Nat.zero_le _) belowA) first next canonA canonB
    (small_of_sum base _ belowA) (small_of_sum base _ belowB) same)

end Coefficients

namespace Formula

open Coefficients

def coefficients : Formula → List Nat
  | .index => [0, 1]
  | .numeral value => [value]
  | .add first next => plus first.coefficients next.coefficients
  | .mul first next => times first.coefficients next.coefficients
  | .compose outer inner => substitute outer.coefficients inner.coefficients

def normal (formula : Formula) : List Nat := trim formula.coefficients

theorem coefficients_correct (n : Nat) : (body : Formula) → value n body.coefficients = body.eval n
  | .index => by simp [coefficients, value, eval]
  | .numeral number => by simp [coefficients, value, eval]
  | .add first next => by rw [coefficients, value_plus, coefficients_correct n first, coefficients_correct n next, eval]
  | .mul first next => by rw [coefficients, value_times, coefficients_correct n first, coefficients_correct n next, eval]
  | .compose outer inner => by
    rw [coefficients, value_substitute, coefficients_correct n inner, coefficients_correct _ outer, eval]

theorem normal_correct (body : Formula) (n : Nat) : value n body.normal = body.eval n :=
  (trim_value n body.coefficients).trans (coefficients_correct n body)

theorem normal_equal_iff (first next : Formula) : first.normal = next.normal ↔ ∀ n, first.eval n = next.eval n := by
  constructor
  · intro equal n
    exact (normal_correct first n).symm.trans ((congrArg (value n) equal).trans (normal_correct next n))
  · intro each
    by_cases equal : first.normal = next.normal
    · exact equal
    · let n := distinguishingIndex first.normal next.normal
      exact (different_value (trim_canonical _) (trim_canonical _) equal
        ((normal_correct first n).trans ((each n).trans (normal_correct next n).symm))).elim

/-- Comparison either proves equality at every natural index or
    returns a particular index and its proof of unequal evaluation. -/
def compare (first next : Formula) :
    PSum (∀ n, first.eval n = next.eval n) {n : Nat // first.eval n ≠ next.eval n} :=
  if equal : first.normal = next.normal then
    .inl ((normal_equal_iff first next).mp equal)
  else
    let n := distinguishingIndex first.normal next.normal
    .inr ⟨n, fun observed => different_value (trim_canonical _) (trim_canonical _) equal
      ((normal_correct first n).trans (observed.trans (normal_correct next n).symm))⟩

end Formula
end NatCubical.SignatureIndexPolynomials
