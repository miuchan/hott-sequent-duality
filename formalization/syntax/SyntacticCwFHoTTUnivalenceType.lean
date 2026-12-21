import SyntacticCwFHoTTIdentityEquivalence

namespace SyntacticCwF.HoTTUnivalence

open HoTTJudgments
open HoTTEquivalence (arrow arrow_formed Equiv Equiv_formed Equiv_substitute Equiv_weaken identityEquivalence
  identityEquivalence_typed isEquiv isEquiv_formed)
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Substitution)

variable {n m : Nat} {Γ : Context n}

@[simp] theorem universe_substitute (map : Sub n m) : (HoTTRaw.universeType : Ty n).substitute map = HoTTRaw.universeType :=
  Arguments.substitute_node (S := signature) .universe .nil map

@[simp] theorem universe_weaken : weaken (HoTTRaw.universeType : Ty n) = HoTTRaw.universeType :=
  (substitute_projection HoTTRaw.universeType).symm.trans (universe_substitute (Substitution.projection n))

@[simp] theorem decode_substitute (code : Term n) (map : Sub n m) :
    (HoTTRaw.decode code).substitute map = HoTTRaw.decode (code.substitute map) :=
  Arguments.substitute_node (S := signature) .decode (.cons code .nil) map

@[simp] theorem decode_weaken (code : Term n) : weaken (HoTTRaw.decode code) = HoTTRaw.decode (weaken code) := by
  rw [← substitute_projection (HoTTRaw.decode code), decode_substitute, substitute_projection]

theorem codeEquivalenceMotive_formed (base : WellFormed Γ) :
    Formed (identityContext Γ HoTTRaw.universeType) (codeEquivalenceMotive n) := by
  let Θ := identityContext Γ HoTTRaw.universeType
  have contextAt : WellFormed Θ := identityContext_formed base (.universeForm base)
  have first : HasTerm Θ (.var (0 : Fin (n+1)).succ.succ) (weaken (weaken (weaken (HoTTRaw.universeType : Ty n)))) :=
    .var (0 : Fin (n+1)).succ.succ contextAt
  have next : HasTerm Θ (.var (0 : Fin (n+2)).succ) (weaken (weaken (weaken (HoTTRaw.universeType : Ty n)))) :=
    .var (0 : Fin (n+2)).succ contextAt
  simp only [universe_weaken] at first next
  exact Equiv_formed (.decode first) (.decode next)

/-- Reflexive substitution identifies both decoded codes with the fresh
    code variable, so the motive becomes an actual endoequivalence type. -/
theorem codeEquivalenceMotive_diagonal (n : Nat) :
    (codeEquivalenceMotive n).substitute (HoTTRaw.identityDiagonal HoTTRaw.universeType) =
      codeEquivalence (newest n) (newest n) := by
  unfold codeEquivalenceMotive codeEquivalence
  rw [Equiv_substitute, decode_substitute, decode_substitute]
  rfl

theorem codeEquivalenceMotive_arguments (u v p : Term n) :
    (codeEquivalenceMotive n).substitute (identityArguments u v p) = codeEquivalence u v := by
  unfold codeEquivalenceMotive codeEquivalence
  rw [Equiv_substitute, decode_substitute, decode_substitute]
  rfl

theorem idToEquiv_typed {u v p : Term n} (base : WellFormed Γ)
    (first : HasTerm Γ u HoTTRaw.universeType) (next : HasTerm Γ v HoTTRaw.universeType)
    (path : HasTerm Γ p (codePath u v)) : HasTerm Γ (idToEquiv u v p) (codeEquivalence u v) := by
  let U : Ty n := HoTTRaw.universeType
  have universeAt : Formed Γ U := .universeForm base
  have code : HasTerm (Γ.snoc U) (newest n) HoTTRaw.universeType := by
    rw [← universe_weaken (n := n)]
    exact .var 0 (.snoc base universeAt)
  have branch : HasTerm (Γ.snoc U) (identityEquivalence (HoTTRaw.decode (newest n)))
      ((codeEquivalenceMotive n).substitute (HoTTRaw.identityDiagonal U)) := by
    rw [codeEquivalenceMotive_diagonal]
    exact identityEquivalence_typed (.decode code)
  have result := HasTerm.j universeAt (codeEquivalenceMotive_formed base) branch first next path
  rw [codeEquivalenceMotive_arguments] at result
  exact result

theorem codeEquivalence_weaken (u v : Term n) : weaken (codeEquivalence u v) = codeEquivalence (weaken u) (weaken v) := by
  unfold codeEquivalence
  rw [Equiv_weaken, decode_weaken, decode_weaken]

theorem codePath_weaken (u v : Term n) : weaken (codePath u v) = codePath (weaken u) (weaken v) := by
  unfold codePath
  rw [weaken_identityType, universe_weaken]

theorem idToEquivMap_typed {u v : Term n} (base : WellFormed Γ)
    (first : HasTerm Γ u HoTTRaw.universeType) (next : HasTerm Γ v HoTTRaw.universeType) :
    HasTerm Γ (idToEquivMap u v) (arrow (codePath u v) (codeEquivalence u v)) := by
  let P := codePath u v
  have domain : Formed Γ P := .identity (.universeForm base) first next
  have extended : WellFormed (Γ.snoc P) := .snoc base domain
  have firstAt := first.weaken domain
  have nextAt := next.weaken domain
  rw [universe_weaken] at firstAt nextAt
  have path : HasTerm (Γ.snoc P) (newest n) (codePath (weaken u) (weaken v)) := by
    rw [← codePath_weaken]
    exact .var 0 extended
  have body := idToEquiv_typed extended firstAt nextAt path
  rw [← codeEquivalence_weaken] at body
  exact .lambda domain body.type_formed body

/-- The closed declaration type is formed in the empty written context. -/
theorem uaType_formed : Formed .empty uaType := by
  let before := (Context.empty.snoc HoTTRaw.universeType : Context 1)
  let both := (before.snoc HoTTRaw.universeType : Context 2)
  have base : WellFormed Context.empty := .empty
  have beforeAt : WellFormed before := .snoc base (.universeForm base)
  have bothAt : WellFormed both := .snoc beforeAt (.universeForm beforeAt)
  have u : HasTerm both earlierCode (weaken (weaken (HoTTRaw.universeType : Ty 0))) := .var (0 : Fin 1).succ bothAt
  have v : HasTerm both latestCode (weaken (HoTTRaw.universeType : Ty 1)) := .var 0 bothAt
  simp only [universe_weaken] at u v
  have domain : Formed both (codePath earlierCode latestCode) := .identity (.universeForm bothAt) u v
  have codomain : Formed both (codeEquivalence earlierCode latestCode) := Equiv_formed (.decode u) (.decode v)
  exact .pi (.universeForm base) (.pi (.universeForm beforeAt) (isEquiv_formed domain codomain (idToEquivMap_typed bothAt u v)))

/-- The actual closed primitive is available at its weakened declaration type. -/
theorem ua_typed (base : WellFormed Γ) : HasTerm Γ HoTTRaw.ua (uaTypeAt n) :=
  .ua base uaType_formed

theorem ua_closed : HasTerm Context.empty HoTTRaw.ua uaType := by
  have read : (Fin.elim0 : Sub 0 0) = Expr.var := funext fun i => Fin.elim0 i
  have declared := ua_typed WellFormed.empty
  rw [uaTypeAt, read, Expr.substitute_identity] at declared
  exact declared

end SyntacticCwF.HoTTUnivalence
