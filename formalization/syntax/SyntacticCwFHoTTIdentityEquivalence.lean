import SyntacticCwFHoTTEquivalence

namespace SyntacticCwF.HoTTEquivalence

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m : Nat} {Γ : Context n}

theorem identityFibreElement_typed {A : Ty n} {x y p : Term n} (type : Formed Γ A)
    (first : HasTerm Γ x A) (next : HasTerm Γ y A) (path : HasTerm Γ p (HoTTRaw.identity A x y)) :
    HasTerm Γ (identityFibreElement A x y p) (Fib A A (identityFunction A) y) := by
  have displayed := fibreBody_formed type type (identityFunction_typed type) next
  have value : HasTerm Γ p ((fibreBody A A (identityFunction A) y).substitute (Substitution.termSection x)) := by
    rw [fibreBody_section]
    exact path.convert (.identityLeft type (identityFunction_beta type first).symm next)
  exact .pair type displayed first value

@[simp] theorem identityFibreElement_substitute (A : Ty n) (x y p : Term n) (map : Sub n m) :
    (identityFibreElement A x y p).substitute map =
    identityFibreElement (A.substitute map) (x.substitute map) (y.substitute map) (p.substitute map) := by
  unfold identityFibreElement
  rw [pairedTerm_substitute, fibreBody_lift, identityFunction_substitute]

theorem identityFibrePath_formed {A : Ty n} {x y p : Term n} (type : Formed Γ A)
    (first : HasTerm Γ x A) (next : HasTerm Γ y A) (path : HasTerm Γ p (HoTTRaw.identity A x y)) :
    Formed Γ (identityFibrePath A x y p) :=
  .identity (Fib_formed type type (identityFunction_typed type) next) (identityFibreCenter_typed type next)
    (identityFibreElement_typed type first next path)

@[simp] theorem identityFibrePath_substitute (A : Ty n) (x y p : Term n) (map : Sub n m) :
    (identityFibrePath A x y p).substitute map =
    identityFibrePath (A.substitute map) (x.substitute map) (y.substitute map) (p.substitute map) := by
  unfold identityFibrePath
  rw [substitute_identityType, Fib_substitute, identityFibreCenter_substitute, identityFibreElement_substitute,
    identityFunction_substitute]

theorem identityFibreMotive_formed {A : Ty n} (type : Formed Γ A) : Formed (identityContext Γ A) (identityFibreMotive A) := by
  let Θ := identityContext Γ A
  let AAt := weaken (weaken (weaken A))
  let x : Term (n+3) := .var (0 : Fin (n+1)).succ.succ
  let y : Term (n+3) := .var (0 : Fin (n+2)).succ
  have contextAt : WellFormed Θ := identityContext_formed (HoTTSequent.formed_context type) type
  have xAt : HasTerm Θ x AAt := .var (0 : Fin (n+1)).succ.succ contextAt
  have yAt : HasTerm Θ y AAt := .var (0 : Fin (n+2)).succ contextAt
  have pAt : HasTerm Θ (newest (n+2)) (HoTTRaw.identity AAt x y) := by
    have path : HasTerm Θ (newest (n+2)) (weaken (identityHypothesis A)) := .var 0 contextAt
    unfold identityHypothesis at path
    rw [weaken_identityType] at path
    exact path
  exact identityFibrePath_formed xAt.type_formed xAt yAt pAt

theorem identityFibreMotive_arguments (A : Ty n) (x y p : Term n) :
    (identityFibreMotive A).substitute (identityArguments x y p) = identityFibrePath A x y p := by
  unfold identityFibreMotive identityArguments
  rw [identityFibrePath_substitute, weaken_snoc, weaken_snoc, weaken_snoc, Expr.substitute_identity]
  rfl

private theorem identityFibreMotive_diagonal (A : Ty n) :
    (identityFibreMotive A).substitute (HoTTRaw.identityDiagonal A) =
    HoTTRaw.identity (Fib (weaken A) (weaken A) (identityFunction (weaken A)) (newest n))
      (identityFibreCenter (weaken A) (newest n)) (identityFibreCenter (weaken A) (newest n)) := by
  have oldRead : (weaken (weaken (weaken A))).substitute (HoTTRaw.identityDiagonal A) = weaken A := by
    let earlier := Substitution.projection (S := signature) n
    change (weaken (weaken (weaken A))).substitute
      (((earlier.snoc (newest n)).snoc (newest n)).snoc (HoTTRaw.refl (weaken A) (newest n))) = _
    rw [weaken_snoc, weaken_snoc, weaken_snoc, substitute_projection]
  unfold identityFibreMotive
  rw [identityFibrePath_substitute, oldRead]
  rfl

theorem contractIdentityPair_typed {A : Ty n} {x y p : Term n} (type : Formed Γ A)
    (first : HasTerm Γ x A) (next : HasTerm Γ y A) (path : HasTerm Γ p (HoTTRaw.identity A x y)) :
    HasTerm Γ (contractIdentityPair A x y p) (identityFibrePath A x y p) := by
  have base := HoTTSequent.formed_context type
  have typeAt := type.weaken type
  have q : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc base type)
  have centre := identityFibreCenter_typed typeAt q
  have branch : HasTerm (Γ.snoc A) (fibreCenterRefl (weaken A) (newest n))
      ((identityFibreMotive A).substitute (HoTTRaw.identityDiagonal A)) := by
    rw [identityFibreMotive_diagonal]
    exact .refl centre.type_formed centre
  have typed := HasTerm.j type (identityFibreMotive_formed type) branch first next path
  rw [identityFibreMotive_arguments] at typed
  exact typed

theorem contractionMotive_formed {X : Ty n} {c : Term n} (type : Formed Γ X) (center : HasTerm Γ c X) :
    Formed (Γ.snoc X) (contractionMotive X c) :=
  .identity (type.weaken type) (center.weaken type) (.var 0 (.snoc (HoTTSequent.formed_context type) type))

private abbrev doubleProjection (n : Nat) : Sub n (n+2) :=
  (Substitution.projection n).thenDo (Substitution.projection (n+1))

private theorem doubleProjection_reads {kind : RawBinders.Kind} (expression : Expr signature n kind) :
    expression.substitute (doubleProjection n) = weaken (weaken expression) := by
  rw [← Expr.substitute_comp, substitute_projection, substitute_projection]

private theorem identityFibreBranch_reads (A : Ty n) (y : Term n) :
    (contractionMotive (Fib A A (identityFunction A) y) (identityFibreCenter A y)).substitute
      (sumBranchMap A (fibreBody A A (identityFunction A) y)) =
    identityFibrePath (weaken (weaken A)) (.var (0 : Fin (n+1)).succ) (weaken (weaken y)) (newest (n+1)) := by
  let older := doubleProjection n
  let body := fibreBody A A (identityFunction A) y
  let x : Term (n+2) := .var (0 : Fin (n+1)).succ
  let p : Term (n+2) := newest (n+1)
  let tuple := older.snoc (HoTTRaw.pair (A.substitute older) (body.substitute older.lift) x p)
  change (contractionMotive (Fib A A (identityFunction A) y) (identityFibreCenter A y)).substitute tuple = _
  have familyRead : body.substitute older.lift =
      fibreBody (weaken (weaken A)) (weaken (weaken A)) (identityFunction (weaken (weaken A))) (weaken (weaken y)) := by
    rw [fibreBody_lift, identityFunction_substitute, doubleProjection_reads, doubleProjection_reads]
  unfold contractionMotive identityFibrePath identityFibreElement
  rw [substitute_identityType, weaken_snoc, weaken_snoc, Fib_substitute, identityFibreCenter_substitute,
    identityFunction_substitute, doubleProjection_reads, doubleProjection_reads]
  change HoTTRaw.identity (Fib (weaken (weaken A)) (weaken (weaken A)) (identityFunction (weaken (weaken A))) (weaken (weaken y)))
    (identityFibreCenter (weaken (weaken A)) (weaken (weaken y)))
    (HoTTRaw.pair (A.substitute older) (body.substitute older.lift) x p) = _
  rw [familyRead, doubleProjection_reads]

/-- The two components in the sum branch supply the actual `J` argument.
    Conversion of its proof uses the checked beta step of the identity. -/
theorem identityFibreBranch_typed {A : Ty n} {y : Term n} (type : Formed Γ A) (point : HasTerm Γ y A) :
    HasTerm ((Γ.snoc A).snoc (fibreBody A A (identityFunction A) y)) (identityFibreBranch A y)
      ((contractionMotive (Fib A A (identityFunction A) y) (identityFibreCenter A y)).substitute
        (sumBranchMap A (fibreBody A A (identityFunction A) y))) := by
  let body := fibreBody A A (identityFunction A) y
  let Θ := (Γ.snoc A).snoc body
  let AAt := weaken (weaken A)
  let x : Term (n+2) := .var (0 : Fin (n+1)).succ
  let p : Term (n+2) := newest (n+1)
  let yAt := weaken (weaken y)
  have bodyForm := fibreBody_formed type type (identityFunction_typed type) point
  have contextAt : WellFormed Θ := .snoc (.snoc (HoTTSequent.formed_context type) type) bodyForm
  have xAt : HasTerm Θ x AAt := .var (0 : Fin (n+1)).succ contextAt
  have pointAt : HasTerm Θ yAt AAt := (point.weaken type).weaken bodyForm
  have proofType : weaken body = HoTTRaw.identity AAt (application AAt AAt (identityFunction AAt) x) yAt := by
    unfold body fibreBody
    rw [weaken_identityType, application_weaken, identityFunction_weaken, identityFunction_weaken]
    rfl
  have original : HasTerm Θ p (HoTTRaw.identity AAt (application AAt AAt (identityFunction AAt) x) yAt) := by
    rw [← proofType]
    exact .var 0 contextAt
  have path := original.convert (.identityLeft xAt.type_formed (identityFunction_beta xAt.type_formed xAt) pointAt)
  rw [identityFibreBranch_reads]
  exact contractIdentityPair_typed xAt.type_formed xAt pointAt path

theorem identityFibreContraction_typed {A : Ty n} {y : Term n} (type : Formed Γ A) (point : HasTerm Γ y A) :
    HasTerm Γ (identityFibreContraction A y) (HoTTRaw.pi (Fib A A (identityFunction A) y)
      (contractionMotive (Fib A A (identityFunction A) y) (identityFibreCenter A y))) := by
  have bodyForm := fibreBody_formed type type (identityFunction_typed type) point
  have center := identityFibreCenter_typed type point
  have family := contractionMotive_formed center.type_formed center
  exact .lambda center.type_formed family
    (HoTTSequent.sigmaHead (HoTTSequent.formed_context type) type bodyForm family (identityFibreBranch_typed type point)).checked

private theorem isContrFamily_section (X : Ty n) (center : Term n) :
    (HoTTRaw.pi (weaken X) (identityHypothesis X)).substitute (Substitution.termSection center) =
    HoTTRaw.pi X (contractionMotive X center) := by
  have typeRead : (weaken (weaken X)).substitute (Substitution.termSection center).lift = weaken X :=
    (HoTTRaw.weaken_lift (weaken X) (Substitution.termSection center)).trans
      (congrArg weaken (HoTTRaw.weaken_termSection X center))
  have motiveRead : (identityHypothesis X).substitute ((Substitution.termSection center).under 1) =
      contractionMotive X center := by
    change (HoTTRaw.identity (weaken (weaken X)) _ _).substitute (Substitution.termSection center).lift = _
    rw [substitute_identityType, typeRead]
    rfl
  rw [HoTTRaw.substitute_pi, HoTTRaw.weaken_termSection, motiveRead]

theorem identityFibreContractible_typed {A : Ty n} {y : Term n} (type : Formed Γ A) (point : HasTerm Γ y A) :
    HasTerm Γ (identityFibreContractible A y) (isContr (Fib A A (identityFunction A) y)) := by
  have center := identityFibreCenter_typed type point
  have XAt := center.type_formed
  have family := Formed.pi (XAt.weaken XAt) (identityHypothesis_formed (HoTTSequent.formed_context XAt) XAt)
  have contracts := identityFibreContraction_typed type point
  have contractAt : HasTerm Γ (identityFibreContraction A y)
      ((HoTTRaw.pi (weaken (Fib A A (identityFunction A) y)) (identityHypothesis (Fib A A (identityFunction A) y))).substitute
        (Substitution.termSection (identityFibreCenter A y))) := by
    rw [isContrFamily_section]
    exact contracts
  exact .pair XAt family center contractAt

theorem identityIsEquiv_typed {A : Ty n} (type : Formed Γ A) :
    HasTerm Γ (identityIsEquiv A) (isEquiv A A (identityFunction A)) := by
  have point : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc (HoTTSequent.formed_context type) type)
  have fiber := identityFibreContractible_typed (type.weaken type) point
  have body : HasTerm (Γ.snoc A) (identityFibreContractible (weaken A) (newest n))
      (isContr (Fib (weaken A) (weaken A) (weaken (identityFunction A)) (newest n))) := by
    rw [identityFunction_weaken]
    exact fiber
  exact .lambda type body.type_formed body

theorem identityEquivalence_typed {A : Ty n} (type : Formed Γ A) :
    HasTerm Γ (identityEquivalence A) (Equiv A A) := by
  have functionType := arrow_formed type type
  have variableRead : HasTerm (Γ.snoc (arrow A A)) (newest n) (arrow (weaken A) (weaken A)) := by
    rw [← arrow_weaken]
    exact .var 0 (.snoc (HoTTSequent.formed_context type) functionType)
  have witness : HasTerm Γ (identityIsEquiv A)
      ((isEquiv (weaken A) (weaken A) (newest n)).substitute (Substitution.termSection (identityFunction A))) := by
    rw [isEquiv_section]
    exact identityIsEquiv_typed type
  exact .pair functionType (isEquiv_formed (type.weaken functionType) (type.weaken functionType) variableRead)
    (identityFunction_typed type) witness

end SyntacticCwF.HoTTEquivalence
