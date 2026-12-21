import SyntacticCwFHoTTRegularity

namespace SyntacticCwF.HoTTEquivalence

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Substitution)

variable {n m : Nat} {Γ : Context n}

theorem arrow_formed {A B : Ty n} (domain : Formed Γ A) (codomain : Formed Γ B) : Formed Γ (arrow A B) :=
  .pi domain (codomain.weaken domain)

theorem application_typed {A B : Ty n} {f a : Term n} (domain : Formed Γ A) (codomain : Formed Γ B)
    (function : HasTerm Γ f (arrow A B)) (argument : HasTerm Γ a A) : HasTerm Γ (application A B f a) B := by
  have checked := HasTerm.apply domain (codomain.weaken domain) function argument
  rw [HoTTRaw.weaken_termSection] at checked
  exact checked

@[simp] theorem arrow_substitute (A B : Ty n) (map : Sub n m) :
    (arrow A B).substitute map = arrow (A.substitute map) (B.substitute map) := by
  have bodyRead : (weaken B).substitute (map.under 1) = weaken (B.substitute map) := HoTTRaw.weaken_lift B map
  unfold arrow
  rw [HoTTRaw.substitute_pi, bodyRead]

theorem arrow_weaken (A B : Ty n) : weaken (arrow A B) = arrow (weaken A) (weaken B) :=
  by rw [← substitute_projection (arrow A B), arrow_substitute, substitute_projection, substitute_projection]

@[simp] theorem application_substitute (A B : Ty n) (f a : Term n) (map : Sub n m) :
    (application A B f a).substitute map =
    application (A.substitute map) (B.substitute map) (f.substitute map) (a.substitute map) := by
  have applied := Arguments.substitute_node (S := signature) .apply
    (.cons A (.cons (weaken B) (.cons f (.cons a .nil)))) map
  have codomainRead := HoTTRaw.weaken_lift B map
  change (application A B f a).substitute map = _
  exact applied.trans (congrArg (fun body => HoTTRaw.apply (A.substitute map) body (f.substitute map) (a.substitute map)) codomainRead)

theorem fibreBody_formed {A B : Ty n} {f y : Term n} (domain : Formed Γ A) (codomain : Formed Γ B)
    (function : HasTerm Γ f (arrow A B)) (point : HasTerm Γ y B) : Formed (Γ.snoc A) (fibreBody A B f y) := by
  have functionRead := function.weaken domain
  rw [arrow_weaken] at functionRead
  have variableRead : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc (HoTTSequent.formed_context domain) domain)
  exact .identity (codomain.weaken domain)
    (application_typed (domain.weaken domain) (codomain.weaken domain) functionRead variableRead) (point.weaken domain)

theorem Fib_formed {A B : Ty n} {f y : Term n} (domain : Formed Γ A) (codomain : Formed Γ B)
    (function : HasTerm Γ f (arrow A B)) (point : HasTerm Γ y B) : Formed Γ (Fib A B f y) :=
  .sigma domain (fibreBody_formed domain codomain function point)

/-- Applying the fibre family to its domain argument uses the literal
    image of that argument under the supplied function. -/
theorem fibreBody_section (A B : Ty n) (f y a : Term n) :
    (fibreBody A B f y).substitute (Substitution.termSection a) = HoTTRaw.identity B (application A B f a) y := by
  unfold fibreBody
  rw [substitute_identityType, application_substitute, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection,
    HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection]
  rfl

theorem isContr_formed {X : Ty n} (type : Formed Γ X) : Formed Γ (isContr X) :=
  .sigma type (.pi (type.weaken type) (identityHypothesis_formed (HoTTSequent.formed_context type) type))

theorem isEquiv_formed {A B : Ty n} {f : Term n} (domain : Formed Γ A) (codomain : Formed Γ B)
    (function : HasTerm Γ f (arrow A B)) : Formed Γ (isEquiv A B f) := by
  have functionRead := function.weaken codomain
  rw [arrow_weaken] at functionRead
  have point : HasTerm (Γ.snoc B) (newest n) (weaken B) := .var 0 (.snoc (HoTTSequent.formed_context codomain) codomain)
  exact .pi codomain (isContr_formed (Fib_formed (domain.weaken codomain) (codomain.weaken codomain) functionRead point))

theorem Equiv_formed {A B : Ty n} (domain : Formed Γ A) (codomain : Formed Γ B) : Formed Γ (Equiv A B) := by
  let functionType := arrow A B
  have functionAt := arrow_formed domain codomain
  have variableRead : HasTerm (Γ.snoc functionType) (newest n) (arrow (weaken A) (weaken B)) := by
    rw [← arrow_weaken]
    exact .var 0 (.snoc (HoTTSequent.formed_context domain) functionAt)
  exact .sigma functionAt (isEquiv_formed (domain.weaken functionAt) (codomain.weaken functionAt) variableRead)

theorem identityFunction_typed {A : Ty n} (type : Formed Γ A) : HasTerm Γ (identityFunction A) (arrow A A) :=
  .lambda type (type.weaken type) (.var 0 (.snoc (HoTTSequent.formed_context type) type))

@[simp] theorem identityFunction_substitute (A : Ty n) (map : Sub n m) :
    (identityFunction A).substitute map = identityFunction (A.substitute map) := by
  have bodyRead : (weaken A).substitute (map.under 1) = weaken (A.substitute map) := HoTTRaw.weaken_lift A map
  have lambdaRead := Arguments.substitute_node (S := signature) .lambda
    (.cons A (.cons (weaken A) (.cons (newest n) .nil))) map
  exact lambdaRead.trans (congrArg (fun B => HoTTRaw.lambda (A.substitute map) B (newest m)) bodyRead)

/-- Judgmental beta of the actually checked identity function. -/
theorem identityFunction_beta {A : Ty n} {a : Term n} (type : Formed Γ A) (argument : HasTerm Γ a A) :
    TermEquality Γ (application A A (identityFunction A) a) a A :=
  .beta (.pi A (weaken A) (newest n) a) (application_typed type type (identityFunction_typed type) argument) argument

theorem identityFibreCenter_typed {A : Ty n} {y : Term n} (type : Formed Γ A) (point : HasTerm Γ y A) :
    HasTerm Γ (identityFibreCenter A y) (Fib A A (identityFunction A) y) := by
  have path : HasTerm Γ (HoTTRaw.refl A y)
      ((fibreBody A A (identityFunction A) y).substitute (Substitution.termSection y)) := by
    rw [fibreBody_section]
    exact (HasTerm.refl type point).convert (.identityLeft type (identityFunction_beta type point).symm point)
  exact .pair type (fibreBody_formed type type (identityFunction_typed type) point) point path

theorem fibreBody_lift (A B : Ty n) (f y : Term n) (map : Sub n m) :
    (fibreBody A B f y).substitute map.lift = fibreBody (A.substitute map) (B.substitute map) (f.substitute map) (y.substitute map) := by
  unfold fibreBody
  rw [substitute_identityType, application_substitute, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift,
    HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  rfl

@[simp] theorem Fib_substitute (A B : Ty n) (f y : Term n) (map : Sub n m) :
    (Fib A B f y).substitute map = Fib (A.substitute map) (B.substitute map) (f.substitute map) (y.substitute map) := by
  have bodyRead : (fibreBody A B f y).substitute (map.under 1) =
      fibreBody (A.substitute map) (B.substitute map) (f.substitute map) (y.substitute map) := fibreBody_lift A B f y map
  unfold Fib
  rw [HoTTRaw.substitute_sigma, bodyRead]

@[simp] theorem pairedTerm_substitute (A : Ty n) (B : Ty (n+1)) (a b : Term n) (map : Sub n m) :
    (HoTTRaw.pair A B a b).substitute map =
    HoTTRaw.pair (A.substitute map) (B.substitute map.lift) (a.substitute map) (b.substitute map) :=
  Arguments.substitute_node (S := signature) .pair (.cons A (.cons B (.cons a (.cons b .nil)))) map

@[simp] theorem identityFibreCenter_substitute (A : Ty n) (y : Term n) (map : Sub n m) :
    (identityFibreCenter A y).substitute map = identityFibreCenter (A.substitute map) (y.substitute map) := by
  unfold identityFibreCenter
  rw [pairedTerm_substitute, fibreBody_lift, identityFunction_substitute, HoTTRaw.substitute_refl]

theorem identityFunction_weaken (A : Ty n) : weaken (identityFunction A) = identityFunction (weaken A) := by
  rw [← substitute_projection (identityFunction A), identityFunction_substitute, substitute_projection]

theorem application_weaken (A B : Ty n) (f a : Term n) :
    weaken (application A B f a) = application (weaken A) (weaken B) (weaken f) (weaken a) := by
  rw [← substitute_projection (application A B f a), application_substitute, substitute_projection,
    substitute_projection, substitute_projection, substitute_projection]

private theorem identityHypothesis_lifted (A : Ty n) (map : Sub n m) :
    (identityHypothesis A).substitute map.lift.lift = identityHypothesis (A.substitute map) := by
  unfold identityHypothesis
  rw [substitute_identityType, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  rfl

@[simp] theorem isContr_substitute (X : Ty n) (map : Sub n m) :
    (isContr X).substitute map = isContr (X.substitute map) := by
  have bodyRead : (HoTTRaw.pi (weaken X) (identityHypothesis X)).substitute (map.under 1) =
      HoTTRaw.pi (weaken (X.substitute map)) (identityHypothesis (X.substitute map)) := by
    have typeRead : (identityHypothesis X).substitute (map.lift.under 1) = _ := identityHypothesis_lifted X map
    change (HoTTRaw.pi (weaken X) (identityHypothesis X)).substitute map.lift = _

    rw [HoTTRaw.substitute_pi map.lift, HoTTRaw.weaken_lift, typeRead]
  unfold isContr
  rw [HoTTRaw.substitute_sigma, bodyRead]

@[simp] theorem isEquiv_substitute (A B : Ty n) (f : Term n) (map : Sub n m) :
    (isEquiv A B f).substitute map = isEquiv (A.substitute map) (B.substitute map) (f.substitute map) := by
  have bodyRead : (isContr (Fib (weaken A) (weaken B) (weaken f) (newest n))).substitute (map.under 1) =
      isContr (Fib (weaken (A.substitute map)) (weaken (B.substitute map)) (weaken (f.substitute map)) (newest m)) := by
    change (isContr (Fib (weaken A) (weaken B) (weaken f) (newest n))).substitute map.lift = _
    rw [isContr_substitute, Fib_substitute, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
    rfl
  unfold isEquiv
  rw [HoTTRaw.substitute_pi, bodyRead]

@[simp] theorem Equiv_substitute (A B : Ty n) (map : Sub n m) :
    (Equiv A B).substitute map = Equiv (A.substitute map) (B.substitute map) := by
  have bodyRead : (isEquiv (weaken A) (weaken B) (newest n)).substitute (map.under 1) =
      isEquiv (weaken (A.substitute map)) (weaken (B.substitute map)) (newest m) := by
    change (isEquiv (weaken A) (weaken B) (newest n)).substitute map.lift = _
    rw [isEquiv_substitute, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
    rfl
  unfold Equiv
  rw [HoTTRaw.substitute_sigma, arrow_substitute, bodyRead]

theorem Equiv_weaken (A B : Ty n) : weaken (Equiv A B) = Equiv (weaken A) (weaken B) := by
  rw [← substitute_projection (Equiv A B), Equiv_substitute, substitute_projection, substitute_projection]

/-- In the sum defining equivalences, the second component has the
    literal witness type of the function chosen for the first component. -/
theorem isEquiv_section (A B : Ty n) (f : Term n) :
    (isEquiv (weaken A) (weaken B) (newest n)).substitute (Substitution.termSection f) = isEquiv A B f := by
  rw [isEquiv_substitute, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection]
  rfl

end SyntacticCwF.HoTTEquivalence
