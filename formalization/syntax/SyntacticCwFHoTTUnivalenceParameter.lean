import SyntacticCwFHoTTUnivalenceType

namespace SyntacticCwF.HoTTUnivalence

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

theorem uaTypeAt_zero : uaTypeAt 0 = uaType := by
  have same : (Fin.elim0 : Sub 0 0) = Expr.var := funext fun address => Fin.elim0 address
  unfold uaTypeAt
  rw [same, Expr.substitute_identity]

@[simp] theorem uaTypeAt_weaken (n : Nat) : weaken (uaTypeAt n) = uaTypeAt (n+1) :=
  (substitute_projection (uaTypeAt n)).symm.trans (uaTypeAt_substitute (Substitution.projection n))

theorem uaTypeAt_formed (base : WellFormed Γ) : Formed Γ (uaTypeAt n) :=
  uaType_formed.substitute (.empty base)

/-- Declare a named parameter of the closed univalence type. -/
def parameterContext (source : Context n) : Context (n+1) := source.snoc (uaTypeAt n)

theorem parameterContext_empty : parameterContext .empty = Context.empty.snoc uaType :=
  congrArg (Context.snoc Context.empty) uaTypeAt_zero

theorem parameterContext_formed (base : WellFormed Γ) : WellFormed (parameterContext Γ) :=
  .snoc base (uaTypeAt_formed base)

/-- The generic univalence parameter is the newest variable of its
    declared context. -/
def genericUA (n : Nat) : Term (n+1) := newest n

theorem genericUA_typed (base : WellFormed Γ) : HasTerm (parameterContext Γ) (genericUA n) (uaTypeAt (n+1)) := by
  have newestAt : HasTerm (parameterContext Γ) (genericUA n) (weaken (uaTypeAt n)) := .var 0 (parameterContext_formed base)
  rw [uaTypeAt_weaken] at newestAt
  exact newestAt

/-- The lifted substitution keeps the named parameter and reindexes the
    old scope, using the exact base-change equation of its type. -/
theorem parameter_lift {map : Sub n m} (typed : TypedSubstitution Γ Δ map)
    (source : WellFormed Γ) (target : WellFormed Δ) :
    TypedSubstitution (parameterContext Γ) (parameterContext Δ) map.lift := by
  have lifted := typed.lift target (uaTypeAt_formed source)
  rw [uaTypeAt_substitute] at lifted
  exact lifted

@[simp] theorem genericUA_lift (map : Sub n m) : (genericUA n).substitute map.lift = genericUA m := rfl

/-- Reading the parameter through a checked substitution reads exactly
    its last component, at the reindexed closed declaration type. -/
theorem genericUA_read {map : Sub (n+1) m} (base : WellFormed Γ)
    (checked : TypedSubstitution (parameterContext Γ) Δ map) : HasTerm Δ (map 0) (uaTypeAt m) := by
  have read := (genericUA_typed base).substitute checked
  rw [uaTypeAt_substitute] at read
  exact read

/-- A checked argument of the univalence type can be supplied to the
    parameter without changing the older typed substitution. -/
theorem nameUA {map : Sub n m} {value : Term m} (base : WellFormed Γ)
    (checked : TypedSubstitution Γ Δ map) (given : HasTerm Δ value (uaTypeAt m)) :
    TypedSubstitution (parameterContext Γ) Δ (map.snoc value) := by
  apply TypedSubstitution.pair (uaTypeAt_formed base) checked
  rw [uaTypeAt_substitute]
  exact given

end SyntacticCwF.HoTTUnivalence
