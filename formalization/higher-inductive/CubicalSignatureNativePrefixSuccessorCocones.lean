import CubicalSignatureNativePrefixArityContinuity

namespace NatCubical.Glue.Sections.SignatureNativePrefixArityContinuity

open PrincipalMatching (SortCategory DirectedStages)

universe x y

variable {C : SortCategory.{x,y}}

/-- A sequential diagram with its actual successor arrows and target.
    Only the successor triangle is needed to assemble the cocone. -/
structure OmegaCocone (C : SortCategory.{x,y}) where
  model : Nat → C.Obj
  tip : C.Obj
  next : ∀ n, C.Hom (model n) (model (n+1))
  leg : ∀ n, C.Hom (model n) tip
  commutes : ∀ n, C.thenDo (next n) (leg (n+1)) = leg n

namespace OmegaCocone

variable (diagram : OmegaCocone C)

def advance (a : Nat) : (b : Nat) → a ≤ b → C.Hom (diagram.model a) (diagram.model b)
  | 0, below => by
    have equal : a = 0 := Nat.eq_zero_of_le_zero below
    subst a
    exact C.id _
  | b+1, below =>
    if same : a = b+1 then by subst a; exact C.id _
    else C.thenDo (advance a b (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne below same))) (diagram.next b)

theorem advance_refl (a : Nat) : diagram.advance a a (Nat.le_refl a) = C.id (diagram.model a) := by
  cases a <;> simp [advance]

theorem advance_step {a b : Nat} (below : a ≤ b) :
    diagram.advance a (b+1) (Nat.le_succ_of_le below) = C.thenDo (diagram.advance a b below) (diagram.next b) := by
  simp [advance, Nat.ne_of_lt (Nat.lt_succ_of_le below)]

theorem advance_comp {a b c : Nat} (first : a ≤ b) (next : b ≤ c) :
    C.thenDo (diagram.advance a b first) (diagram.advance b c next) = diagram.advance a c (Nat.le_trans first next) := by
  induction c with
  | zero =>
    have bZero := Nat.eq_zero_of_le_zero next
    subst b
    have aZero := Nat.eq_zero_of_le_zero first
    subst a
    rw [diagram.advance_refl, C.id_then]
  | succ c ih =>
    by_cases same : b = c+1
    · subst b
      rw [diagram.advance_refl, C.then_id]
    · have short : b ≤ c := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne next same)
      change C.thenDo (diagram.advance a b first) (diagram.advance b (c+1) (Nat.le_succ_of_le short)) =
        diagram.advance a (c+1) (Nat.le_succ_of_le (Nat.le_trans first short))
      rw [diagram.advance_step short, diagram.advance_step (Nat.le_trans first short), ← C.assoc, ih short]

theorem advance_commutes {a b : Nat} (step : a ≤ b) :
    C.thenDo (diagram.advance a b step) (diagram.leg b) = diagram.leg a := by
  induction b with
  | zero =>
    have same := Nat.eq_zero_of_le_zero step
    subst a
    rw [diagram.advance_refl, C.id_then]
  | succ b ih =>
    by_cases same : a = b+1
    · subst a
      rw [diagram.advance_refl, C.id_then]
    · have short : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne step same)
      change C.thenDo (diagram.advance a (b+1) (Nat.le_succ_of_le short)) (diagram.leg (b+1)) = diagram.leg a
      rw [diagram.advance_step short, C.assoc, diagram.commutes, ih short]

/-- Supply the model successor maps directly to generated-arity
    continuity, without supplying arbitrary later transition data. -/
def ofSuccessors : StageCocone DirectedStages.natural C where
  model := diagram.model
  tip := diagram.tip
  advance {_ _} := diagram.advance _ _
  leg := diagram.leg
  identity := diagram.advance_refl
  comp := diagram.advance_comp
  commute := diagram.advance_commutes

end OmegaCocone
end NatCubical.Glue.Sections.SignatureNativePrefixArityContinuity
