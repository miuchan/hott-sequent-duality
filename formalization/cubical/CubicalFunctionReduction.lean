import CubicalSimpleFunctions

namespace NatCubical.SimpleFunctions

open BoundSides (Profile)

def Environment.identity : Environment Γ Γ d := fun {_} name => .var name

private theorem Environment.identity_lift :
    (Environment.identity.lift : Environment (A :: Γ) (A :: Γ) d) =
      (Environment.identity : Environment (A :: Γ) (A :: Γ) d) := by
  funext T name
  cases name <;> rfl

theorem Term.subst_identity (term : Term Γ d A) :
    term.subst Environment.identity = term := by
  induction term with
  | var name => rfl
  | lam body ih => simp only [Term.subst, Environment.identity_lift, ih]
  | app function argument functionIH argumentIH => simp only [Term.subst, functionIH, argumentIH]
  | natOp code typed arguments ih => simp only [Term.subst, ih]

private theorem Renaming.lift_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (fun {T} (name : Var (A :: Γ) T) => next.lift (first.lift name)) =
      (Renaming.lift (fun {_} name => next (first name)) : Renaming (A :: Γ) (A :: Θ)) := by
  funext T name
  cases name <;> rfl

theorem Term.rename_comp (term : Term Γ d A) (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (term.rename first).rename next = term.rename (fun {_} name => next (first name)) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.rename, ih, Renaming.lift_comp]
  | app function argument functionIH argumentIH => simp only [Term.rename, functionIH, argumentIH]
  | natOp code typed arguments ih => simp only [Term.rename, ih]

private theorem Environment.lift_rename (env : Environment Γ Δ d) (names : Renaming Δ Θ) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).rename names.lift) =
      (Environment.lift (fun {_} name => (env name).rename names) :
        Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there older =>
    change ((env older).rename Var.there).rename names.lift =
      ((env older).rename names).rename Var.there
    rw [Term.rename_comp, Term.rename_comp]
    rfl

theorem Term.rename_subst (term : Term Γ d A) (env : Environment Γ Δ d) (names : Renaming Δ Θ) :
    (term.subst env).rename names = term.subst (fun {_} name => (env name).rename names) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.subst, Term.rename, ih, Environment.lift_rename]
  | app function argument functionIH argumentIH => simp only [Term.subst, Term.rename, functionIH, argumentIH]
  | natOp code typed arguments ih => simp only [Term.subst, Term.rename, ih]

private theorem Environment.lift_input_rename (names : Renaming Γ Δ) (env : Environment Δ Θ d) :
    (fun {T} (name : Var (A :: Γ) T) => env.lift (names.lift name)) =
      (Environment.lift (fun {_} name => env (names name)) : Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name <;> rfl

theorem Term.subst_rename (term : Term Γ d A) (names : Renaming Γ Δ) (env : Environment Δ Θ d) :
    (term.rename names).subst env = term.subst (fun {_} name => env (names name)) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.rename, Term.subst, ih, Environment.lift_input_rename]
  | app function argument functionIH argumentIH => simp only [Term.rename, Term.subst, functionIH, argumentIH]
  | natOp code typed arguments ih => simp only [Term.rename, Term.subst, ih]

theorem Term.subst_weaken (term : Term Γ d A) (env : Environment Γ Δ d) :
    (term.weaken (B := B)).subst env.lift = (term.subst env).weaken (B := B) := by
  rw [Term.weaken, Term.subst_rename, Term.weaken, Term.rename_subst]
  rfl

private theorem Environment.lift_comp (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (fun {T} (name : Var (A :: Γ) T) => (first.lift (A := A) name).subst next.lift) =
      (Environment.lift (fun {_} name => (first name).subst next) :
        Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there older => exact (first older).subst_weaken next

theorem Term.subst_comp (term : Term Γ d A) (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (term.subst first).subst next = term.subst (fun {_} name => (first name).subst next) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.subst, ih, Environment.lift_comp]
  | app function argument functionIH argumentIH => simp only [Term.subst, functionIH, argumentIH]
  | natOp code typed arguments ih => simp only [Term.subst, ih]

def Environment.extend (env : Environment Γ Δ d) (argument : Term Δ d A) :
    Environment (A :: Γ) Δ d :=
  fun {_} name => match name with
    | .here => argument
    | .there prior => env prior

private theorem Environment.lift_single (env : Environment Γ Δ d) (argument : Term Δ d A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).subst (Environment.single argument)) =
      (env.extend argument : Environment (A :: Γ) Δ d) := by
  funext T name
  cases name with
  | here => rfl
  | there prior =>
    change ((env prior).rename Var.there).subst (Environment.single argument) = env prior
    rw [Term.subst_rename]
    exact (env prior).subst_identity

/-- Closing a lambda body and then performing its head cut is exactly
    simultaneous substitution by the extended environment. -/
theorem beta_subst_lift (body : Term (A :: Γ) d B) (env : Environment Γ Δ d)
    (argument : Term Δ d A) :
    beta (body.subst env.lift) argument = body.subst (env.extend argument) := by
  simp only [beta, Term.subst_comp, Environment.lift_single]

/-- A closed Nat result is an original cubical code with no ordinary
    Nat inputs left to evaluate. -/
def packNat (value : ClosedNat d) : Term [] d .nat :=
  .natOp value.code value.typed Fin.elim0

/-- Resolve the actual arguments of a cubical Nat operation by the
    typed term substitution of the original cubical fragment. -/
def instantiateNat (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (values : Fin n → ClosedNat d) : ClosedNat d :=
  ⟨BoundSides.replace (fun i => (values i).code) code,
    typed.replaceTerms _ (fun i => (values i).typed)⟩

private theorem ClosedNat.same_code {left right : ClosedNat d} (same : left.code = right.code) :
    left = right := by
  cases left
  cases right
  cases same
  rfl

private theorem instantiateNat_empty (value : ClosedNat d) :
    instantiateNat value.code value.typed Fin.elim0 = value := by
  apply ClosedNat.same_code
  have env : (fun (name : Fin 0) => ((Fin.elim0 name : ClosedNat d)).code) =
      (fun name => (BoundSides.Expr.var name : BoundSides.Expr 0 d)) :=
    funext (fun name => Fin.elim0 name)
  change BoundSides.replace (fun name => ((Fin.elim0 name : ClosedNat d)).code) value.code = value.code
  rw [env, BoundSides.replace_identity]

/-- Closed typed call-by-value evaluation. The application rule performs
    the actual syntactic head cut, and the ground rule substitutes the
    evaluated arguments into the original cubical operation. -/
inductive Evaluates {d : Nat} : {A : Ty} → Term [] d A → Term [] d A → Prop
  | lam (body : Term [A] d B) : Evaluates (.lam body) (.lam body)
  | app : Evaluates function (.lam body) → Evaluates argument argumentValue →
      Evaluates (beta body argumentValue) result → Evaluates (.app function argument) result
  | natOp (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      (arguments : Fin n → Term [] d .nat) (values : Fin n → ClosedNat d) :
      (∀ i, Evaluates (arguments i) (packNat (values i))) →
      Evaluates (.natOp code typed arguments) (packNat (instantiateNat code typed values))

theorem Evaluates.packed (value : ClosedNat d) : Evaluates (packNat value) (packNat value) := by
  have ran := Evaluates.natOp value.code value.typed (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rwa [instantiateNat_empty] at ran

theorem Evaluates.self {term result : Term [] d A} (ran : Evaluates term result) :
    Evaluates result result := by
  induction ran with
  | lam body => exact .lam body
  | app _ _ _ _ _ finalIH => exact finalIH
  | natOp code typed _ values _ _ => exact .packed (instantiateNat code typed values)

private def ValueComputable : (A : Ty) → Term [] d A → Prop
  | .nat, value => ∃ packed : ClosedNat d, value = packNat packed
  | .arrow A B, value =>
    ∃ body : Term [A] d B, value = .lam body ∧
      ∀ argument : Term [] d A,
        (∃ evaluated, Evaluates argument evaluated ∧ ValueComputable A evaluated) →
        ∃ result, Evaluates (beta body argument) result ∧ ValueComputable B result

private def Computable (term : Term [] d A) : Prop :=
  ∃ value, Evaluates term value ∧ ValueComputable A value

private theorem Term.computable_subst (term : Term Γ d A) (env : Environment Γ [] d)
    (good : ∀ {T} (name : Var Γ T), Computable (env name)) :
    Computable (term.subst env) := by
  induction term with
  | var name => exact good name
  | lam body ih =>
    refine ⟨.lam (body.subst env.lift), .lam _, _, rfl, ?_⟩
    intro argument argumentGood
    rw [beta_subst_lift]
    apply ih
    intro T name
    cases name with
    | here => exact argumentGood
    | there older => exact good older
  | app function argument functionIH argumentIH =>
    obtain ⟨functionValue, ranFunction, body, rfl, bodyGood⟩ := functionIH env good
    obtain ⟨argumentValue, ranArgument, argumentReady⟩ := argumentIH env good
    have valueGood : Computable argumentValue := ⟨argumentValue, ranArgument.self, argumentReady⟩
    obtain ⟨result, ranBody, resultReady⟩ := bodyGood argumentValue valueGood
    exact ⟨result, .app ranFunction ranArgument ranBody, resultReady⟩
  | @natOp arity _ _ code typed arguments ih =>
    have byInput : ∀ index, ∃ value : ClosedNat _, Evaluates ((arguments index).subst env) (packNat value) := by
      intro index
      obtain ⟨_, ran, value, rfl⟩ := ih index env good
      exact ⟨value, ran⟩
    let values := fun index => Classical.choose (byInput index)
    refine ⟨packNat (instantiateNat code typed values), ?_, _, rfl⟩
    exact .natOp code typed _ values (fun index => Classical.choose_spec (byInput index))

private theorem Term.computable_closed (term : Term [] d A) : Computable term := by
  have closed := term.computable_subst Environment.identity (fun {_} name => nomatch name)
  rwa [Term.subst_identity] at closed

/-- Every closed well-typed term evaluates to a source result. -/
theorem Term.source_evaluates (term : Term [] d A) : ∃ value, Evaluates term value := by
  obtain ⟨value, ran, _⟩ := term.computable_closed
  exact ⟨value, ran⟩

theorem Term.source_evaluates_nat (term : Term [] d .nat) :
    ∃ value : ClosedNat d, Evaluates term (packNat value) := by
  obtain ⟨_, ran, packed, rfl⟩ := term.computable_closed
  exact ⟨packed, ran⟩

private theorem packNat_denote (value : ClosedNat d) :
    (packNat value).evalClosedNat = value := by
  have inputs : (fun (index : Fin 0) =>
    (Fin.elim0 index : Term [] d .nat).evalClosedNat) = (Fin.elim0 : Fin 0 → ClosedNat d) :=
    funext (fun index => Fin.elim0 index)
  change instantiateNat value.code value.typed (fun index =>
    (Fin.elim0 index : Term [] d .nat).evalClosedNat) = value
  rw [inputs, instantiateNat_empty]

/-- The independently constructed source evaluation has the same
    denotation as the higher-order evaluator. -/
theorem Evaluates.denote_eq {term result : Term [] d A} (ran : Evaluates term result) :
    term.denote Valuation.empty = result.denote Valuation.empty := by
  induction ran with
  | lam body => rfl
  | app function argument body functionIH argumentIH bodyIH =>
    rw [Term.denote, functionIH, argumentIH]
    exact (denote_beta _ _ Valuation.empty).trans bodyIH
  | natOp code typed arguments values runs ih =>
    have computed (index : Fin _) : (arguments index).evalClosedNat = values index := by
      exact (ih index).trans (packNat_denote (values index))
    change instantiateNat code typed (fun index => (arguments index).evalClosedNat) =
      (packNat (instantiateNat code typed values)).evalClosedNat
    rw [packNat_denote]
    exact congrArg (instantiateNat code typed) (funext computed)

theorem Evaluates.closedNat_eq {term : Term [] d .nat} {value : ClosedNat d}
    (ran : Evaluates term (packNat value)) : value = term.evalClosedNat :=
  (packNat_denote value).symm.trans ran.denote_eq.symm

def normalizeNatOn (chart : Profile d) (value : ClosedNat d) : ClosedNat d :=
  ⟨BoundSides.chartPreparedValue chart value.code,
    (BoundSides.chartPreparedValue_sound chart value.typed).typed.right⟩

def numeralNat (d n : Nat) : ClosedNat d :=
  ⟨BoundSides.numeral n, by induction n with
    | zero => exact .zero
    | succ _ ih => exact .succ ih⟩

/-- Contextual closure of typed beta and the checked Nat computation.
    A finite Nat argument family can be reduced in parallel. The final
    chart step uses the existing cubical source normalization. -/
inductive Reduces {d : Nat} (chart : Profile d) : {A : Ty} → Term [] d A → Term [] d A → Prop
  | refl (term : Term [] d A) : Reduces chart term term
  | trans : Reduces chart a b → Reduces chart b c → Reduces chart a c
  | beta (body : Term [A] d B) (argument : Term [] d A) :
      Reduces chart (.app (.lam body) argument) (SimpleFunctions.beta body argument)
  | appFun : Reduces chart f g → Reduces chart (.app f a) (.app g a)
  | appArg : Reduces chart a b → Reduces chart (.app f a) (.app f b)
  | natArguments (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      {left right : Fin n → Term [] d .nat} :
      (∀ i, Reduces chart (left i) (right i)) →
      Reduces chart (.natOp code typed left) (.natOp code typed right)
  | natCompute (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      (values : Fin n → ClosedNat d) :
      Reduces chart (.natOp code typed (fun i => packNat (values i))) (packNat (instantiateNat code typed values))
  | natNormalize (value : ClosedNat d) :
      Reduces chart (packNat value) (packNat (normalizeNatOn chart value))

theorem Evaluates.reduces {term result : Term [] d A} (ran : Evaluates term result)
    (chart : Profile d) : Reduces chart term result := by
  induction ran with
  | lam body => exact .refl _
  | app function argument body functionIH argumentIH bodyIH =>
    exact (Reduces.appFun functionIH).trans
      ((Reduces.appArg argumentIH).trans ((Reduces.beta _ _).trans bodyIH))
  | natOp code typed arguments values runs ih =>
    exact (Reduces.natArguments code typed ih).trans (Reduces.natCompute code typed values)

/-- A closed ground term reduces through checked cubical code to the
    numeral computed by the existing evaluator. -/
theorem Term.reduces_to_numeral (term : Term [] d .nat) (chart : Profile d) :
    Reduces chart term (packNat (numeralNat d term.groundNumeral)) := by
  obtain ⟨value, ran⟩ := term.source_evaluates_nat
  have final : normalizeNatOn chart value = numeralNat d term.groundNumeral := by
    apply ClosedNat.same_code
    rw [ran.closedNat_eq]
    exact term.ground_canonicity chart
  have finalStep := Reduces.natNormalize (chart := chart) value
  rw [final] at finalStep
  exact (ran.reduces chart).trans finalStep

theorem Evaluates.ground_unique {term : Term [] d .nat} {left right : ClosedNat d}
    (ranLeft : Evaluates term (packNat left)) (ranRight : Evaluates term (packNat right)) :
    left = right :=
  ranLeft.closedNat_eq.trans ranRight.closedNat_eq.symm

private theorem packNat_injective {left right : ClosedNat d} (same : packNat left = packNat right) :
    left = right := by
  have evaluated := congrArg Term.evalClosedNat same
  rwa [packNat_denote, packNat_denote] at evaluated

/-- Big-step evaluation has a unique syntactic result, including at
    function types. This is stronger than equality of denotations. -/
theorem Evaluates.deterministic {term left right : Term [] d A}
    (first : Evaluates term left) (second : Evaluates term right) : left = right := by
  induction first with
  | lam body =>
    cases second
    rfl
  | app function argument body functionIH argumentIH bodyIH =>
    cases second with
    | app otherFunction otherArgument otherBody =>
      have sameBody := Term.lam.inj (functionIH otherFunction)
      have sameArgument := argumentIH otherArgument
      rw [← sameBody, ← sameArgument] at otherBody
      exact bodyIH otherBody
  | natOp code typed arguments values runs ih =>
    cases second with
    | natOp _ _ _ otherValues otherRuns =>
      have same : values = otherValues := funext (fun i => packNat_injective (ih i (otherRuns i)))
      rw [same]

/-- Success on a consistent chart gives actual source reductions to a
    common numeral. -/
theorem checkGroundEqn_reduces_together (chart : Profile d)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart)) {left right : Term [] d .nat}
    (accepted : checkGroundEqn chart left right = true) :
    ∃ number : Nat, Reduces chart left (packNat (numeralNat d number)) ∧
      Reduces chart right (packNat (numeralNat d number)) := by
  have related := (checkGroundEqn_iff chart left right).mp accepted
  have same : left.groundNumeral = right.groundNumeral := related.readNat valid Fin.elim0
  exact ⟨left.groundNumeral, left.reduces_to_numeral chart, same.symm ▸ right.reduces_to_numeral chart⟩

section Examples

private def twice : Term [] 1 (.arrow (.arrow .nat .nat) (.arrow .nat .nat)) :=
  .lam (.lam (.app (.var (.there .here)) (.app (.var (.there .here)) (.var .here))))

private def boxedSuccessor : BoundSides.Expr 1 1 :=
  .box (.succ (.var 0)) (.cons [(0, true)] (.succ (.var 0)) .empty)

private theorem boxedSuccessor_typed : BoundSides.Typed boxedSuccessor :=
  BoundSides.Typed.singletonBox [(0, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def runTwice : Term [] 1 .nat :=
  .app (.app twice (.lam (.natOp boxedSuccessor boxedSuccessor_typed (fun _ => .var .here))))
    (packNat (numeralNat 1 0))

example : Reduces [(0, true)] runTwice (packNat (numeralNat 1 2)) :=
  runTwice.reduces_to_numeral [(0, true)]

end Examples

end NatCubical.SimpleFunctions
