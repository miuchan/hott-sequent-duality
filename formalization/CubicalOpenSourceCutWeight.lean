import CubicalOpenSystemSubstitutionLaws

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ : List Family} {family binder : Family}

abbrev VariableWeights (Γ : List Family) : Type 1 :=
  {family : Family} → Variable Γ family → Nat

def VariableWeights.zero : VariableWeights Γ := fun _ => 0

def VariableWeights.extend (weights : VariableWeights Γ) (value : Nat) :
    VariableWeights (binder :: Γ) :=
  fun {_} name => match name with
  | .here => value
  | .there old => weights old

mutual

/-- Count ordinary cuts with multiplicity for substituted arguments,
including one copy that retains the strict argument check. -/
def OpenExpr.cutWeight : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenExpr Γ family d → VariableWeights Γ → Nat
  | _, _, _, .closed _, _ => 0
  | _, _, _, .var name, weights => weights name
  | _, _, _, .unary _ child, weights => child.cutWeight weights
  | _, _, _, .binary _ left right, weights => left.cutWeight weights + right.cutWeight weights
  | _, _, _, .compose _ cap sides, weights => cap.cutWeight weights + sides.cutWeight weights
  | _, _, _, .system _ branches, weights => branches.cutWeight weights
  | _, _, _, .cut argument body, weights =>
    let n := argument.cutWeight weights
    n + body.cutWeight (weights.extend n) + 1

def OpenLines.cutWeight : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenLines Γ family d → VariableWeights Γ → Nat
  | _, _, _, .nil, _ => 0
  | _, _, _, .cons _ body tail, weights => body.cutWeight weights + tail.cutWeight weights

def OpenPoints.cutWeight : {Γ : List Family} → {family : Family} → {d : Nat} →
    OpenPoints Γ family d → VariableWeights Γ → Nat
  | _, _, _, .nil, _ => 0
  | _, _, _, .cons _ body tail, weights => body.cutWeight weights + tail.cutWeight weights

end

private theorem add_equal {a b c d : Nat} (left : a = b) (right : c = d) : a + c = b + d := by
  rw [left, right]

mutual

theorem OpenExpr.cutWeight_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (map : CubeSub d e) → (weights : VariableWeights Γ) →
    (term.reindex map).cutWeight weights = term.cutWeight weights
  | _, _, _, _, .closed _, _, _ => rfl
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, map, weights => child.cutWeight_reindex map weights
  | _, _, _, _, .binary _ left right, map, weights =>
    add_equal (left.cutWeight_reindex map weights) (right.cutWeight_reindex map weights)
  | _, _, _, _, .compose _ cap sides, map, weights =>
    add_equal (cap.cutWeight_reindex map weights) (sides.cutWeight_reindex map weights)
  | _, _, _, _, .system _ branches, map, weights => branches.cutWeight_reindex map weights
  | _, _, _, _, .cut argument body, map, weights => by
    simp only [OpenExpr.reindex, OpenExpr.cutWeight, argument.cutWeight_reindex map weights,
      body.cutWeight_reindex]

theorem OpenLines.cutWeight_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (lines : OpenLines Γ family d) → (map : CubeSub d e) → (weights : VariableWeights Γ) →
    (lines.reindex map).cutWeight weights = lines.cutWeight weights
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, map, weights =>
    add_equal (body.cutWeight_reindex map.lift weights) (tail.cutWeight_reindex map weights)

theorem OpenPoints.cutWeight_reindex : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (map : CubeSub d e) → (weights : VariableWeights Γ) →
    (points.reindex map).cutWeight weights = points.cutWeight weights
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons _ body tail, map, weights =>
    add_equal (body.cutWeight_reindex map weights) (tail.cutWeight_reindex map weights)

end

mutual

theorem OpenExpr.cutWeight_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (rename : Renaming Γ Δ) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (term.renameVars rename).cutWeight next = term.cutWeight old
  | _, _, _, _, .closed _, _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, _, along => along name
  | _, _, _, _, .unary _ child, rename, old, next, along => child.cutWeight_rename rename old next along
  | _, _, _, _, .binary _ left right, rename, old, next, along =>
    add_equal (left.cutWeight_rename rename old next along) (right.cutWeight_rename rename old next along)
  | _, _, _, _, .compose _ cap sides, rename, old, next, along =>
    add_equal (cap.cutWeight_rename rename old next along) (sides.cutWeight_rename rename old next along)
  | _, _, _, _, .system _ branches, rename, old, next, along => branches.cutWeight_rename rename old next along
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, rename, old, next, along => by
    have inner := body.cutWeight_rename (rename.lift binder)
      (old.extend (argument.cutWeight old)) (next.extend (argument.cutWeight old)) (by
        intro family name
        cases name with
        | here => rfl
        | there previous => exact along previous)
    simp only [OpenExpr.renameVars, OpenExpr.cutWeight, argument.cutWeight_rename rename old next along, inner]

theorem OpenLines.cutWeight_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (rename : Renaming Γ Δ) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (lines.renameVars rename).cutWeight next = lines.cutWeight old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, old, next, along =>
    add_equal (body.cutWeight_rename rename old next along) (tail.cutWeight_rename rename old next along)

theorem OpenPoints.cutWeight_rename : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (rename : Renaming Γ Δ) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), next (rename name) = old name) →
    (points.renameVars rename).cutWeight next = points.cutWeight old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body tail, rename, old, next, along =>
    add_equal (body.cutWeight_rename rename old next along) (tail.cutWeight_rename rename old next along)

end

mutual

theorem OpenExpr.cutWeight_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).cutWeight next = old name) →
    (term.substVars substitution).cutWeight next = term.cutWeight old
  | _, _, _, _, .closed _, _, _, _, _ => rfl
  | _, _, _, _, .var name, _, _, _, along => along name
  | _, _, _, _, .unary _ child, substitution, old, next, along =>
    child.cutWeight_subst substitution old next along
  | _, _, _, _, .binary _ left right, substitution, old, next, along => add_equal
    (left.cutWeight_subst substitution old next along) (right.cutWeight_subst substitution old next along)
  | _, _, _, _, .compose _ cap sides, substitution, old, next, along => add_equal
    (cap.cutWeight_subst substitution old next along) (sides.cutWeight_subst substitution old next along)
  | _, _, _, _, .system _ branches, substitution, old, next, along =>
    branches.cutWeight_subst substitution old next along
  | _, target, _, _, @OpenExpr.cut _ binder _ _ argument body, substitution, old, next, along => by
    have inner := body.cutWeight_subst (substitution.lift binder)
      (old.extend (argument.cutWeight old)) (next.extend (argument.cutWeight old)) (by
        intro family name
        cases name with
        | here => rfl
        | there previous =>
          exact ((substitution previous).cutWeight_rename (Renaming.shift target binder)
            next (next.extend (argument.cutWeight old)) (fun _ => rfl)).trans (along previous))
    simp only [OpenExpr.substVars, OpenExpr.cutWeight, argument.cutWeight_subst substitution old next along, inner]

theorem OpenLines.cutWeight_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).cutWeight next = old name) →
    (lines.substVars substitution).cutWeight next = lines.cutWeight old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body tail, substitution, old, next, along => by
    have sides := body.cutWeight_subst substitution.weakenDimension old next (fun name =>
      ((substitution name).cutWeight_reindex CubeSub.weaken next).trans (along name))
    exact add_equal sides (tail.cutWeight_subst substitution old next along)

theorem OpenPoints.cutWeight_subst : {Γ Δ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (substitution : OrdinarySubstitution Γ Δ d) →
    (old : VariableWeights Γ) → (next : VariableWeights Δ) →
    (∀ {family} (name : Variable Γ family), (substitution name).cutWeight next = old name) →
    (points.substVars substitution).cutWeight next = points.cutWeight old
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, .cons _ body tail, substitution, old, next, along => add_equal
    (body.cutWeight_subst substitution old next along) (tail.cutWeight_subst substitution old next along)

end

theorem OpenExpr.cutWeight_single (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (env : VariableWeights Γ) :
    (body.substVars (OrdinarySubstitution.single argument)).cutWeight env =
      body.cutWeight (env.extend (argument.cutWeight env)) :=
  body.cutWeight_subst _ _ _ (by intro family name; cases name <;> rfl)

mutual

theorem OpenExpr.cutWeight_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (term : OpenExpr Γ family d) → (old next : VariableWeights Γ) →
    (∀ {family} (name : Variable Γ family), old name ≤ next name) →
    term.cutWeight old ≤ term.cutWeight next
  | _, _, _, .closed _, _, _, _ => Nat.le_refl _
  | _, _, _, .var name, _, _, along => along name
  | _, _, _, .unary _ child, old, next, along => child.cutWeight_mono old next along
  | _, _, _, .binary _ left right, old, next, along =>
    Nat.add_le_add (left.cutWeight_mono old next along) (right.cutWeight_mono old next along)
  | _, _, _, .compose _ cap sides, old, next, along =>
    Nat.add_le_add (cap.cutWeight_mono old next along) (sides.cutWeight_mono old next along)
  | _, _, _, .system _ branches, old, next, along => branches.cutWeight_mono old next along
  | _, _, _, .cut argument body, old, next, along => by
    have arg := argument.cutWeight_mono old next along
    have inner := body.cutWeight_mono (old.extend (argument.cutWeight old))
      (next.extend (argument.cutWeight next)) (by
        intro family name
        cases name with
        | here => exact arg
        | there previous => exact along previous)
    exact Nat.add_le_add_right (Nat.add_le_add arg inner) 1

theorem OpenLines.cutWeight_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (lines : OpenLines Γ family d) → (old next : VariableWeights Γ) →
    (∀ {family} (name : Variable Γ family), old name ≤ next name) →
    lines.cutWeight old ≤ lines.cutWeight next
  | _, _, _, .nil, _, _, _ => Nat.le_refl _
  | _, _, _, .cons _ body tail, old, next, along =>
    Nat.add_le_add (body.cutWeight_mono old next along) (tail.cutWeight_mono old next along)

theorem OpenPoints.cutWeight_mono : {Γ : List Family} → {family : Family} → {d : Nat} →
    (points : OpenPoints Γ family d) → (old next : VariableWeights Γ) →
    (∀ {family} (name : Variable Γ family), old name ≤ next name) →
    points.cutWeight old ≤ points.cutWeight next
  | _, _, _, .nil, _, _, _ => Nat.le_refl _
  | _, _, _, .cons _ body tail, old, next, along =>
    Nat.add_le_add (body.cutWeight_mono old next along) (tail.cutWeight_mono old next along)

end

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
