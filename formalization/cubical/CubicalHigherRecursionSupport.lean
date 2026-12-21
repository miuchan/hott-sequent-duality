import CubicalHigherRecursionSubstitution

namespace NatCubical.HigherRecursion

abbrev PartialRenaming (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Option (Var Δ A)

def PartialRenaming.lift (names : PartialRenaming Γ Δ) : PartialRenaming (A :: Γ) (A :: Δ) :=
  fun {_} name => match name with
    | .here => some .here
    | .there old => (names old).map Var.there

private theorem PartialRenaming.lift_left_inverse (inverse : PartialRenaming Δ Γ) (names : Renaming Γ Δ)
    (law : ∀ {T} (name : Var Γ T), inverse (names name) = some name) :
    ∀ {T} (name : Var (A :: Γ) T), inverse.lift (names.lift name) = some name := by
  intro T name
  cases name with
  | here => rfl
  | there old => simp [PartialRenaming.lift, Renaming.lift, law]

private theorem PartialRenaming.lift_right_inverse (inverse : PartialRenaming Δ Γ) (names : Renaming Γ Δ)
    (law : ∀ {T} {name : Var Δ T} {result : Var Γ T}, inverse name = some result → names result = name) :
    ∀ {T} {name : Var (A :: Δ) T} {result : Var (A :: Γ) T},
      inverse.lift name = some result → names.lift result = name := by
  intro T name result success
  cases name with
  | here => exact congrArg names.lift (Option.some.inj success).symm
  | there old =>
    obtain ⟨candidate, choice, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Var.there (law choice)

private def collect : (n : Nat) → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | n+1, fields =>
    (fields 0).bind fun head => (collect n (fun i => fields i.succ)).map (Fin.cases head)

private theorem collect_eq_some {fields : Fin n → Option α} {result : Fin n → α} :
    collect n fields = some result ↔ ∀ i, fields i = some (result i) := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro _
      exact congrArg some (funext fun i => Fin.elim0 i)
  | succ n ih =>
    constructor
    · intro found
      obtain ⟨head, first, tailFound⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨tail, next, assembled⟩ := Option.map_eq_some_iff.mp tailFound
      subst result
      exact Fin.cases first (ih.mp next)
    · intro fieldsEq
      have tail : collect n (fun i => fields i.succ) = some (fun i => result i.succ) :=
        ih.mpr (fun i => fieldsEq i.succ)
      simp only [collect, fieldsEq 0, Option.bind, tail, Option.map]
      exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- Pull all free names through an option-valued renaming. Its lift
keeps the variable bound by the current lambda. -/
def Term.pullNames (inverse : PartialRenaming Γ Δ) : Term Γ d A → Option (Term Δ d A)
  | .var name => (inverse name).map Term.var
  | .lam body => (body.pullNames inverse.lift).map Term.lam
  | .app function argument =>
    (function.pullNames inverse).bind fun found => (argument.pullNames inverse).map (Term.app found)
  | .pair left right =>
    (left.pullNames inverse).bind fun found => (right.pullNames inverse).map (Term.pair found)
  | .first value => (value.pullNames inverse).map Term.first
  | .second value => (value.pullNames inverse).map Term.second
  | .zero => some .zero
  | .succ predecessor => (predecessor.pullNames inverse).map Term.succ
  | .eliminate input atZero method =>
    (input.pullNames inverse).bind fun scrutinee =>
      (atZero.pullNames inverse).bind fun zero =>
        (method.pullNames inverse).map (Term.eliminate scrutinee zero)
  | .annotated code checked args =>
    (collect _ (fun i => (args i).pullNames inverse)).map (Term.annotated code checked)

theorem Term.pullNames_rename (term : Term Γ d A) (names : Renaming Γ Δ) (inverse : PartialRenaming Δ Γ)
    (law : ∀ {T} (name : Var Γ T), inverse (names name) = some name) :
    (term.rename names).pullNames inverse = some term := by
  induction term generalizing Δ with
  | var name => simp [Term.rename, Term.pullNames, law]
  | lam body ih =>
    simp only [Term.rename, Term.pullNames, ih names.lift inverse.lift (inverse.lift_left_inverse names law), Option.map_some]
  | app function argument f a => simp [Term.rename, Term.pullNames, f names inverse law, a names inverse law]
  | pair left right l r => simp [Term.rename, Term.pullNames, l names inverse law, r names inverse law]
  | first value ih => simp [Term.rename, Term.pullNames, ih names inverse law]
  | second value ih => simp [Term.rename, Term.pullNames, ih names inverse law]
  | zero => rfl
  | succ predecessor ih => simp [Term.rename, Term.pullNames, ih names inverse law]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp [Term.rename, Term.pullNames, inputIH names inverse law, zeroIH names inverse law, methodIH names inverse law]
  | annotated code checked args ih =>
    simp only [Term.rename, Term.pullNames]
    rw [collect_eq_some.mpr (fun i => ih i names inverse law)]
    rfl

theorem Term.pullNames_sound (term : Term Δ d A) (names : Renaming Γ Δ) (inverse : PartialRenaming Δ Γ)
    (law : ∀ {T} {name : Var Δ T} {result : Var Γ T}, inverse name = some result → names result = name)
    {result : Term Γ d A} (success : term.pullNames inverse = some result) :
    result.rename names = term := by
  induction term generalizing Γ with
  | var name =>
    obtain ⟨found, actual, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Term.var (law actual)
  | lam body ih =>
    obtain ⟨found, actual, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Term.lam (ih names.lift inverse.lift (inverse.lift_right_inverse names law) actual)
  | app function argument f a =>
    obtain ⟨foundFunction, functionFound, foundArgument, argumentFound, rfl⟩ := by
      simpa only [Term.pullNames, Option.bind_eq_some_iff, Option.map_eq_some_iff] using success
    simp only [Term.rename, f names inverse law functionFound, a names inverse law argumentFound]
  | pair left right l r =>
    obtain ⟨foundLeft, leftFound, foundRight, rightFound, rfl⟩ := by
      simpa only [Term.pullNames, Option.bind_eq_some_iff, Option.map_eq_some_iff] using success
    simp only [Term.rename, l names inverse law leftFound, r names inverse law rightFound]
  | first value ih =>
    obtain ⟨found, actual, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Term.first (ih names inverse law actual)
  | second value ih =>
    obtain ⟨found, actual, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Term.second (ih names inverse law actual)
  | zero =>
    cases Option.some.inj success
    rfl
  | succ predecessor ih =>
    obtain ⟨found, actual, rfl⟩ := Option.map_eq_some_iff.mp success
    exact congrArg Term.succ (ih names inverse law actual)
  | eliminate input atZero method inputIH zeroIH methodIH =>
    obtain ⟨foundInput, inputFound, foundZero, zeroFound, foundMethod, methodFound, rfl⟩ := by
      simpa only [Term.pullNames, Option.bind_eq_some_iff, Option.map_eq_some_iff] using success
    simp only [Term.rename, inputIH names inverse law inputFound, zeroIH names inverse law zeroFound,
      methodIH names inverse law methodFound]
  | annotated code checked args ih =>
    obtain ⟨found, fields, rfl⟩ := Option.map_eq_some_iff.mp success
    simp only [Term.rename]
    exact congrArg (Term.annotated code checked) (funext fun i =>
      ih i names inverse law (collect_eq_some.mp fields i))

def dropNewest : PartialRenaming (B :: Γ) Γ :=
  fun {_} name => match name with
    | .here => none
    | .there old => some old

/-- Remove the newest variable if it does not occur anywhere in the term,
including in ordinary arguments of checked annotations. -/
def Term.strengthen (term : Term (B :: Γ) d A) : Option (Term Γ d A) :=
  term.pullNames dropNewest

theorem Term.strengthen_weaken (term : Term Γ d A) :
    (term.weaken (B := B)).strengthen = some term :=
  term.pullNames_rename Var.there dropNewest (fun _ => rfl)

theorem Term.weaken_strengthen {term : Term (B :: Γ) d A} {result : Term Γ d A}
    (success : term.strengthen = some result) : result.weaken = term := by
  apply term.pullNames_sound Var.there dropNewest _ success
  intro T name result found
  cases name with
  | here => cases found
  | there old => exact congrArg Var.there (Option.some.inj found).symm

end NatCubical.HigherRecursion
