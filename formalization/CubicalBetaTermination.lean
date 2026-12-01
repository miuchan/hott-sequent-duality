import CubicalBetaStep

namespace NatCubical.SimpleFunctions

/-- A pointwise order at function types, together with numerical
    observation and a uniform increase at the ground type. -/
private structure CostOrder where
  Carrier : Type
  le : Carrier → Carrier → Prop
  lt : Carrier → Carrier → Prop
  leRefl : ∀ value, le value value
  leTrans : ∀ {a b c}, le a b → le b c → le a c
  ltLe : ∀ {a b}, lt a b → le a b
  zero : Carrier
  magnitude : Carrier → Nat
  magnitudeMono : ∀ {a b}, le a b → magnitude a ≤ magnitude b
  magnitudeStrict : ∀ {a b}, lt a b → magnitude a < magnitude b
  shift : Nat → Carrier → Carrier
  shiftMono : ∀ {m n a b}, m ≤ n → le a b → le (shift m a) (shift n b)
  shiftStrictValue : ∀ {n a b}, lt a b → lt (shift n a) (shift n b)
  shiftStrictAmount : ∀ {m n a b}, m < n → le a b → lt (shift m a) (shift n b)
  shiftPositive : ∀ {n a}, 0 < n → lt a (shift n a)

private structure CostMap (domain codomain : CostOrder) where
  run : domain.Carrier → codomain.Carrier
  mono : ∀ {a b}, domain.le a b → codomain.le (run a) (run b)

private theorem CostMap.extensional {A B : CostOrder} {a b : CostMap A B}
    (same : ∀ x, a.run x = b.run x) : a = b := by
  cases a
  cases b
  have h := funext same
  cases h
  rfl

private def natCost : CostOrder where
  Carrier := Nat
  le := Nat.le
  lt := Nat.lt
  leRefl := Nat.le_refl
  leTrans := Nat.le_trans
  ltLe := Nat.le_of_lt
  zero := 0
  magnitude := id
  magnitudeMono := id
  magnitudeStrict := id
  shift := Nat.add
  shiftMono := Nat.add_le_add
  shiftStrictValue := by
    intro n a b less
    exact Nat.add_lt_add_left less n
  shiftStrictAmount := by
    intro m n a b amounts values
    exact Nat.add_lt_add_of_lt_of_le amounts values
  shiftPositive := by
    intro n a positive
    change a < n + a
    omega

private def arrowCost (domain codomain : CostOrder) : CostOrder where
  Carrier := CostMap domain codomain
  le := fun a b => ∀ input, codomain.le (a.run input) (b.run input)
  lt := fun a b => ∀ input, codomain.lt (a.run input) (b.run input)
  leRefl := fun _ _ => codomain.leRefl _
  leTrans := fun ab bc input => codomain.leTrans (ab input) (bc input)
  ltLe := fun ab input => codomain.ltLe (ab input)
  zero := ⟨fun _ => codomain.zero, fun _ => codomain.leRefl _⟩
  magnitude := fun value => codomain.magnitude (value.run domain.zero)
  magnitudeMono := fun ab => codomain.magnitudeMono (ab domain.zero)
  magnitudeStrict := fun ab => codomain.magnitudeStrict (ab domain.zero)
  shift := fun n value =>
    ⟨fun input => codomain.shift n (value.run input),
      fun ab => codomain.shiftMono (Nat.le_refl n) (value.mono ab)⟩
  shiftMono := fun amounts ab input => codomain.shiftMono amounts (ab input)
  shiftStrictValue := fun ab input => codomain.shiftStrictValue (ab input)
  shiftStrictAmount := fun amounts ab input => codomain.shiftStrictAmount amounts (ab input)
  shiftPositive := fun positive _ => codomain.shiftPositive positive

private def typeCost : Ty → CostOrder
  | .nat => natCost
  | .arrow domain codomain => arrowCost (typeCost domain) (typeCost codomain)

private abbrev CostValue (A : Ty) := (typeCost A).Carrier
private abbrev CostEnv (Γ : List Ty) := ∀ {A}, Var Γ A → CostValue A

private def CostEnv.extend (env : CostEnv Γ) (value : CostValue A) : CostEnv (A :: Γ) :=
  fun {_} name => match name with
    | .here => value
    | .there old => env old

private def CostEnv.le (a b : CostEnv Γ) : Prop :=
  ∀ {A} (name : Var Γ A), (typeCost A).le (a name) (b name)

private theorem CostEnv.leRefl (env : CostEnv Γ) : env.le env :=
  fun {_} name => (typeCost _).leRefl (env name)

private theorem CostEnv.leExtend {a b : CostEnv Γ} (env : a.le b)
    {x y : CostValue A} (xy : (typeCost A).le x y) : CostEnv.le (CostEnv.extend a x) (CostEnv.extend b y) := by
  intro _ name
  cases name with
  | here => exact xy
  | there old => exact env old

private def sumCosts : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, values => values 0 + sumCosts (fun i : Fin n => values i.succ)

private theorem sumCosts_mono {left right : Fin n → Nat} (same : ∀ i, left i ≤ right i) :
    sumCosts left ≤ sumCosts right := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (same 0) (ih (fun i => same i.succ))

private theorem sumCosts_strict {left right : Fin n → Nat} (same : ∀ i, left i ≤ right i)
    {changed : Fin n} (less : left changed < right changed) :
    sumCosts left < sumCosts right := by
  induction n with
  | zero => exact Fin.elim0 changed
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) changed less
    · intro first
      have rest := sumCosts_mono (fun (i : Fin n) => same i.succ)
      simp only [sumCosts]
      omega
    · intro changedValue
      have rest := ih (fun i => same i.succ) changedValue
      have first := same 0
      simp only [sumCosts]
      omega

private def applyCost (function : CostValue (.arrow A B)) (argument : CostValue A) : CostValue B :=
  (typeCost B).shift ((typeCost A).magnitude argument + 1) (function.run argument)

private theorem applyCost_mono {left right : CostValue (.arrow A B)} {a b : CostValue A}
    (functions : (typeCost (.arrow A B)).le left right) (args : (typeCost A).le a b) :
    (typeCost B).le (applyCost left a) (applyCost right b) :=
  (typeCost B).shiftMono (Nat.add_le_add_right ((typeCost A).magnitudeMono args) 1)
    ((typeCost B).leTrans (functions a) (right.mono args))

private structure CostInterpretation (Γ : List Ty) (A : Ty) where
  run : CostEnv Γ → CostValue A
  mono : ∀ {a b}, a.le b → (typeCost A).le (run a) (run b)

private def Term.costInterpretation : Term Γ d A → CostInterpretation Γ A
  | .var name => ⟨fun env => env name, fun h => h name⟩
  | .lam body =>
    let bodyCost := body.costInterpretation
    ⟨fun env => ⟨fun input => bodyCost.run (env.extend input),
        fun h => bodyCost.mono (CostEnv.leExtend env.leRefl h)⟩,
      fun h input => bodyCost.mono (CostEnv.leExtend h ((typeCost _).leRefl input))⟩
  | .app function argument =>
    let f := function.costInterpretation
    let a := argument.costInterpretation
    ⟨fun env => applyCost (f.run env) (a.run env),
      fun h => applyCost_mono (f.mono h) (a.mono h)⟩
  | .natOp _ _ args =>
    ⟨fun env => sumCosts (fun i => (args i).costInterpretation.run env),
      fun h => sumCosts_mono (fun i => (args i).costInterpretation.mono h)⟩

private def Term.cost (term : Term Γ d A) (env : CostEnv Γ) : CostValue A :=
  term.costInterpretation.run env

private theorem CostEnv.rename_extend (target : CostEnv Δ) (names : Renaming Γ Δ)
    (argument : CostValue A) :
    (fun {T} (name : Var (A :: Γ) T) => (target.extend argument) (names.lift name)) =
      (CostEnv.extend (fun {_} name => target (names name)) argument : CostEnv (A :: Γ)) := by
  funext type name
  cases name <;> rfl

private theorem Term.cost_rename (term : Term Γ d A) (names : Renaming Γ Δ) (env : CostEnv Δ) :
    (term.rename names).cost env = term.cost (fun {_} name => env (names name)) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    apply CostMap.extensional
    intro input
    change (body.rename names.lift).cost (env.extend input) =
      body.cost (CostEnv.extend (fun {_} name => env (names name)) input)
    rw [ih, CostEnv.rename_extend]
  | app function argument functionIH argumentIH =>
    change applyCost ((function.rename names).cost env) ((argument.rename names).cost env) =
      applyCost (function.cost (fun {_} name => env (names name)))
        (argument.cost (fun {_} name => env (names name)))
    rw [functionIH, argumentIH]
  | natOp code typed args ih =>
    change sumCosts (fun i => ((args i).rename names).cost env) =
      sumCosts (fun i => (args i).cost (fun {_} name => env (names name)))
    exact congrArg sumCosts (funext fun i => ih i names env)

private theorem Term.cost_weaken (term : Term Γ d A) (env : CostEnv Γ) (input : CostValue B) :
    (term.weaken (B := B)).cost (env.extend input) = term.cost env :=
  term.cost_rename Var.there (env.extend input)

private theorem CostEnv.subst_extend (values : CostEnv Δ) (env : Environment Γ Δ d)
    (argument : CostValue A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).cost (values.extend argument)) =
      (CostEnv.extend (fun {_} name => (env name).cost values) argument : CostEnv (A :: Γ)) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (env old).cost_weaken values argument

private theorem Term.cost_subst (term : Term Γ d A) (env : Environment Γ Δ d)
    (values : CostEnv Δ) :
    (term.subst env).cost values = term.cost (fun {_} name => (env name).cost values) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    apply CostMap.extensional
    intro input
    change (body.subst env.lift).cost (values.extend input) =
      body.cost (CostEnv.extend (fun {_} name => (env name).cost values) input)
    rw [ih, CostEnv.subst_extend]
  | app function argument functionIH argumentIH =>
    change applyCost ((function.subst env).cost values) ((argument.subst env).cost values) =
      applyCost (function.cost (fun {_} name => (env name).cost values))
        (argument.cost (fun {_} name => (env name).cost values))
    rw [functionIH, argumentIH]
  | natOp code typed args ih =>
    change sumCosts (fun i => ((args i).subst env).cost values) =
      sumCosts (fun i => (args i).cost (fun {_} name => (env name).cost values))
    exact congrArg sumCosts (funext fun i => ih i env values)

private theorem CostEnv.subst_single (env : CostEnv Γ) (argument : Term Γ d A) :
    (fun {T} (name : Var (A :: Γ) T) => ((Environment.single argument) name).cost env) =
      (env.extend (argument.cost env) : CostEnv (A :: Γ)) := by
  funext type name
  cases name <;> rfl

private theorem cost_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) (env : CostEnv Γ) :
    (beta body argument).cost env = body.cost (env.extend (argument.cost env)) := by
  rw [beta, body.cost_subst, CostEnv.subst_single]

private theorem BetaStep.cost_decreases {left right : Term Γ d A} (step : BetaStep left right) :
    ∀ env, (typeCost A).lt (right.cost env) (left.cost env) := by
  induction step with
  | head body argument =>
    intro env
    rw [cost_beta]
    apply (typeCost _).shiftPositive
    exact Nat.succ_pos _
  | lam _ ih =>
    intro env input
    exact ih (env.extend input)
  | @appFun Γ d domain codomain left right argument _ ih =>
    intro env
    exact (typeCost codomain).shiftStrictValue (ih env (argument.cost env))
  | @appArg Γ d domain codomain function left right _ ih =>
    intro env
    have less := ih env
    exact (typeCost codomain).shiftStrictAmount
      (Nat.add_lt_add_right ((typeCost domain).magnitudeStrict less) 1)
      ((function.cost env).mono ((typeCost domain).ltLe less))
  | @natArg n dimensions context code typed args index result _ ih =>
    intro env
    change sumCosts (fun i => (updateNatArg args index result i).cost env) <
      sumCosts (fun i => (args i).cost env)
    apply sumCosts_strict (changed := index)
    · intro i
      by_cases atIndex : i = index
      · subst i
        simpa [updateNatArg] using Nat.le_of_lt (ih env)
      · simpa [updateNatArg, atIndex] using Nat.le_refl ((args i).cost env)
    · have chosen : updateNatArg args index result index = result := by simp [updateNatArg]
      rw [chosen]
      exact ih env

/-- Observe the numerical cost of a term in the zero valuation. -/
def betaMeasure (term : Term Γ d A) : Nat :=
  (typeCost A).magnitude (term.cost (fun {_} _ => (typeCost _).zero))

private theorem Term.cost_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e)
    (env : CostEnv Γ) : (term.reindex sub).cost env = term.cost env := by
  induction term generalizing e with
  | var name => rfl
  | lam body ih =>
    apply CostMap.extensional
    intro input
    exact ih sub (env.extend input)
  | app function argument functionIH argumentIH =>
    change applyCost ((function.reindex sub).cost env) ((argument.reindex sub).cost env) =
      applyCost (function.cost env) (argument.cost env)
    rw [functionIH, argumentIH]
  | natOp code typed args ih =>
    change sumCosts (fun i => ((args i).reindex sub).cost env) =
      sumCosts (fun i => (args i).cost env)
    exact congrArg sumCosts (funext fun i => ih i sub env)

/-- Dimension reindexing leaves the ordinary beta cost unchanged. -/
theorem betaMeasure_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    betaMeasure (term.reindex sub) = betaMeasure term := by
  exact congrArg (typeCost A).magnitude (term.cost_reindex sub _)

theorem BetaStep.measure_decreases {left right : Term Γ d A} (step : BetaStep left right) :
    betaMeasure right < betaMeasure left :=
  (typeCost A).magnitudeStrict (step.cost_decreases _)

/-- Every sequence of ordinary contextual beta steps terminates, also
    in open contexts and with native cubical Nat argument contexts. -/
theorem betaStep_wellFounded (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun reduct term : Term Γ d A => BetaStep term reduct) :=
  Subrelation.wf (fun step => BetaStep.measure_decreases step) (measure betaMeasure).wf

/-- Equality of the ordinary beta cost in every valuation. The cost
    interpretation itself stays private. -/
def BetaCostEq (left right : Term Γ d A) : Prop :=
  ∀ env, left.cost env = right.cost env

theorem BetaCostEq.refl (term : Term Γ d A) : BetaCostEq term term :=
  fun _ => rfl

theorem BetaCostEq.measure_eq {left right : Term Γ d A} (same : BetaCostEq left right) :
    betaMeasure left = betaMeasure right :=
  congrArg (typeCost A).magnitude (same _)

theorem BetaCostEq.lam {left right : Term (A :: Γ) d B} (same : BetaCostEq left right) :
    BetaCostEq (.lam left) (.lam right) := by
  intro env
  apply CostMap.extensional
  intro input
  exact same (env.extend input)

theorem BetaCostEq.app {left right : Term Γ d (.arrow A B)} {a b : Term Γ d A}
    (function : BetaCostEq left right) (argument : BetaCostEq a b) :
    BetaCostEq (.app left a) (.app right b) := by
  intro env
  change applyCost (left.cost env) (a.cost env) = applyCost (right.cost env) (b.cost env)
  rw [function env, argument env]

theorem BetaCostEq.natOp {leftCode rightCode : BoundSides.Expr n d}
    {leftTyped : BoundSides.Typed leftCode} {rightTyped : BoundSides.Typed rightCode}
    {a b : Fin n → Term Γ d .nat} (same : ∀ i, BetaCostEq (a i) (b i)) :
    BetaCostEq (.natOp leftCode leftTyped a) (.natOp rightCode rightTyped b) := by
  intro env
  exact congrArg sumCosts (funext (fun i => same i env))

private theorem sumCosts_ofFn (values : Fin n → Nat) : sumCosts values = (List.ofFn values).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [sumCosts, List.sum_cons, ih]

/-- Rebracketing one native operation costs the same if the induced
    sum of the ordinary argument costs is preserved. -/
theorem BetaCostEq.natOp_splice {oldCode : BoundSides.Expr n d} {newCode : BoundSides.Expr q d}
    {oldTyped : BoundSides.Typed oldCode} {newTyped : BoundSides.Typed newCode}
    {outer : Fin n → Term Γ d .nat} {inner : Fin m → Term Γ d .nat}
    {inserted : Fin q → Term Γ d .nat} {slot : Fin n}
    {innerCode : BoundSides.Expr m d} {innerTyped : BoundSides.Typed innerCode}
    (selected : outer slot = .natOp innerCode innerTyped inner)
    (sumAgrees : ∀ weight : Term Γ d .nat → Nat,
      (List.ofFn (fun i => weight (inserted i))).sum + weight (outer slot) =
        (List.ofFn (fun i => weight (outer i))).sum + (List.ofFn (fun i => weight (inner i))).sum) :
    BetaCostEq (.natOp oldCode oldTyped outer) (.natOp newCode newTyped inserted) := by
  intro env
  let weight (term : Term Γ d .nat) : Nat := term.cost env
  change sumCosts (fun i => weight (outer i)) = sumCosts (fun i => weight (inserted i))
  have conserved := sumAgrees weight
  rw [selected] at conserved
  change (List.ofFn (fun i => weight (inserted i))).sum + sumCosts (fun i => weight (inner i)) =
    (List.ofFn (fun i => weight (outer i))).sum + (List.ofFn (fun i => weight (inner i))).sum at conserved
  rw [sumCosts_ofFn] at conserved
  rw [sumCosts_ofFn, sumCosts_ofFn]
  exact (Nat.add_right_cancel conserved).symm

end NatCubical.SimpleFunctions
