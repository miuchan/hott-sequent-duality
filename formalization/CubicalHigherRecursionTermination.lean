import CubicalHigherRecursionSyntax

namespace NatCubical.HigherRecursion

open Glue.Sections.RecursiveAnnotatedNat (Affine)

private structure CostOrder where
  Carrier : Type
  le : Carrier → Carrier → Prop
  lt : Carrier → Carrier → Prop
  leRefl : ∀ x, le x x
  leTrans : ∀ {x y z}, le x y → le y z → le x z
  ltLe : ∀ {x y}, lt x y → le x y
  leLtTrans : ∀ {x y z}, le x y → lt y z → lt x z
  ltLeTrans : ∀ {x y z}, lt x y → le y z → lt x z
  zero : Carrier
  magnitude : Carrier → Nat
  magnitudeMono : ∀ {x y}, le x y → magnitude x ≤ magnitude y
  magnitudeStrict : ∀ {x y}, lt x y → magnitude x < magnitude y
  plus : Carrier → Carrier → Carrier
  plusMono : ∀ {a b x y}, le a b → le x y → le (plus a x) (plus b y)
  plusStrictLeft : ∀ {a b x y}, lt a b → le x y → lt (plus a x) (plus b y)
  plusStrictRight : ∀ {a b x y}, le a b → lt x y → lt (plus a x) (plus b y)
  lePlusLeft : ∀ x y, le x (plus x y)
  lePlusRight : ∀ x y, le y (plus x y)
  shift : Nat → Carrier → Carrier
  shiftMono : ∀ {m n x y}, m ≤ n → le x y → le (shift m x) (shift n y)
  shiftStrictValue : ∀ {n x y}, lt x y → lt (shift n x) (shift n y)
  shiftStrictAmount : ∀ {m n x y}, m < n → le x y → lt (shift m x) (shift n y)
  shiftPositive : ∀ {n x}, 0 < n → lt x (shift n x)

private structure CostMap (domain codomain : CostOrder) where
  run : domain.Carrier → codomain.Carrier
  mono : ∀ {a b}, domain.le a b → codomain.le (run a) (run b)

private theorem CostMap.ext {domain codomain : CostOrder} {first next : CostMap domain codomain}
    (agrees : ∀ input, first.run input = next.run input) : first = next := by
  cases first
  cases next
  cases funext agrees
  rfl

private def natCost : CostOrder where
  Carrier := Nat
  le := Nat.le
  lt := Nat.lt
  leRefl := Nat.le_refl
  leTrans := Nat.le_trans
  ltLe := Nat.le_of_lt
  leLtTrans := Nat.lt_of_le_of_lt
  ltLeTrans := Nat.lt_of_lt_of_le
  zero := 0
  magnitude := id
  magnitudeMono := id
  magnitudeStrict := id
  plus := Nat.add
  plusMono := Nat.add_le_add
  plusStrictLeft := Nat.add_lt_add_of_lt_of_le
  plusStrictRight := Nat.add_lt_add_of_le_of_lt
  lePlusLeft := Nat.le_add_right
  lePlusRight := fun x y => Nat.le_add_left y x
  shift := Nat.add
  shiftMono := Nat.add_le_add
  shiftStrictValue := fun less => Nat.add_lt_add_left less _
  shiftStrictAmount := Nat.add_lt_add_of_lt_of_le
  shiftPositive := by intro n x hn; change x < n + x; omega

private def arrowCost (domain codomain : CostOrder) : CostOrder where
  Carrier := CostMap domain codomain
  le := fun a b => ∀ input, codomain.le (a.run input) (b.run input)
  lt := fun a b => ∀ input, codomain.lt (a.run input) (b.run input)
  leRefl := fun _ _ => codomain.leRefl _
  leTrans := fun ab bc input => codomain.leTrans (ab input) (bc input)
  ltLe := fun ab input => codomain.ltLe (ab input)
  leLtTrans := fun ab bc input => codomain.leLtTrans (ab input) (bc input)
  ltLeTrans := fun ab bc input => codomain.ltLeTrans (ab input) (bc input)
  zero := ⟨fun _ => codomain.zero, fun _ => codomain.leRefl _⟩
  magnitude := fun value => codomain.magnitude (value.run domain.zero)
  magnitudeMono := fun ab => codomain.magnitudeMono (ab domain.zero)
  magnitudeStrict := fun ab => codomain.magnitudeStrict (ab domain.zero)
  plus x y := ⟨fun input => codomain.plus (x.run input) (y.run input),
    fun ab => codomain.plusMono (x.mono ab) (y.mono ab)⟩
  plusMono := fun a b input => codomain.plusMono (a input) (b input)
  plusStrictLeft := fun a b input => codomain.plusStrictLeft (a input) (b input)
  plusStrictRight := fun a b input => codomain.plusStrictRight (a input) (b input)
  lePlusLeft := fun _ _ _ => codomain.lePlusLeft _ _
  lePlusRight := fun _ _ _ => codomain.lePlusRight _ _
  shift n value := ⟨fun input => codomain.shift n (value.run input),
    fun ab => codomain.shiftMono (Nat.le_refl n) (value.mono ab)⟩
  shiftMono := fun amounts ab input => codomain.shiftMono amounts (ab input)
  shiftStrictValue := fun ab input => codomain.shiftStrictValue (ab input)
  shiftStrictAmount := fun amounts ab input => codomain.shiftStrictAmount amounts (ab input)
  shiftPositive := fun positive _ => codomain.shiftPositive positive

private def productCost (left right : CostOrder) : CostOrder where
  Carrier := left.Carrier × right.Carrier
  le := fun value next => left.le value.1 next.1 ∧ right.le value.2 next.2
  lt := fun value next => left.lt value.1 next.1 ∧ right.lt value.2 next.2
  leRefl value := ⟨left.leRefl value.1, right.leRefl value.2⟩
  leTrans first next := ⟨left.leTrans first.1 next.1, right.leTrans first.2 next.2⟩
  ltLe less := ⟨left.ltLe less.1, right.ltLe less.2⟩
  leLtTrans first next := ⟨left.leLtTrans first.1 next.1, right.leLtTrans first.2 next.2⟩
  ltLeTrans first next := ⟨left.ltLeTrans first.1 next.1, right.ltLeTrans first.2 next.2⟩
  zero := (left.zero, right.zero)
  magnitude := fun value => left.magnitude value.1 + right.magnitude value.2
  magnitudeMono order := Nat.add_le_add (left.magnitudeMono order.1) (right.magnitudeMono order.2)
  magnitudeStrict order := Nat.add_lt_add (left.magnitudeStrict order.1) (right.magnitudeStrict order.2)
  plus first next := (left.plus first.1 next.1, right.plus first.2 next.2)
  plusMono first next := ⟨left.plusMono first.1 next.1, right.plusMono first.2 next.2⟩
  plusStrictLeft first next := ⟨left.plusStrictLeft first.1 next.1, right.plusStrictLeft first.2 next.2⟩
  plusStrictRight first next := ⟨left.plusStrictRight first.1 next.1, right.plusStrictRight first.2 next.2⟩
  lePlusLeft first next := ⟨left.lePlusLeft first.1 next.1, right.lePlusLeft first.2 next.2⟩
  lePlusRight first next := ⟨left.lePlusRight first.1 next.1, right.lePlusRight first.2 next.2⟩
  shift n value := (left.shift n value.1, right.shift n value.2)
  shiftMono amounts order := ⟨left.shiftMono amounts order.1, right.shiftMono amounts order.2⟩
  shiftStrictValue less := ⟨left.shiftStrictValue less.1, right.shiftStrictValue less.2⟩
  shiftStrictAmount amounts order := ⟨left.shiftStrictAmount amounts order.1, right.shiftStrictAmount amounts order.2⟩
  shiftPositive positive := ⟨left.shiftPositive positive, right.shiftPositive positive⟩

private def typeCost : Ty → CostOrder
  | .nat => natCost
  | .arrow domain codomain => arrowCost (typeCost domain) (typeCost codomain)
  | .product left right => productCost (typeCost left) (typeCost right)

private abbrev CostValue (A : Ty) := (typeCost A).Carrier
private abbrev CostEnv (Γ : List Ty) := ∀ {A}, Var Γ A → CostValue A

private def CostEnv.extend (env : CostEnv Γ) (value : CostValue A) : CostEnv (A :: Γ) :=
  fun {_} name => match name with
  | .here => value
  | .there old => env old

private def CostEnv.le (first next : CostEnv Γ) : Prop :=
  ∀ {A} (name : Var Γ A), (typeCost A).le (first name) (next name)

private theorem CostEnv.le_refl (env : CostEnv Γ) : env.le env :=
  fun {_} name => (typeCost _).leRefl (env name)

private theorem CostEnv.le_extend {first next : CostEnv Γ} (related : first.le next)
    {a b : CostValue A} (values : (typeCost A).le a b) :
    CostEnv.le (CostEnv.extend first a) (CostEnv.extend next b) := by
  intro _ name
  cases name with
  | here => exact values
  | there old => exact related old

/-- Each projection observes a charge for the other field. This keeps
a reduction in either field strictly visible after any projection. -/
private def pairCost (left : CostValue A) (right : CostValue B) : CostValue (.product A B) :=
  ((typeCost A).shift ((typeCost B).magnitude right + 1) left,
    (typeCost B).shift ((typeCost A).magnitude left + 1) right)

private theorem pairCost_mono {left nextLeft : CostValue A} {right nextRight : CostValue B}
    (first : (typeCost A).le left nextLeft) (next : (typeCost B).le right nextRight) :
    (typeCost (.product A B)).le (pairCost left right) (pairCost nextLeft nextRight) :=
  ⟨(typeCost A).shiftMono (Nat.add_le_add_right ((typeCost B).magnitudeMono next) 1) first,
    (typeCost B).shiftMono (Nat.add_le_add_right ((typeCost A).magnitudeMono first) 1) next⟩

private theorem pairCost_lt_left {left next : CostValue A} (right : CostValue B) (less : (typeCost A).lt left next) :
    (typeCost (.product A B)).lt (pairCost left right) (pairCost next right) :=
  ⟨(typeCost A).shiftStrictValue less,
    (typeCost B).shiftStrictAmount (Nat.add_lt_add_right ((typeCost A).magnitudeStrict less) 1) ((typeCost B).leRefl _)⟩

private theorem pairCost_lt_right (left : CostValue A) {right next : CostValue B} (less : (typeCost B).lt right next) :
    (typeCost (.product A B)).lt (pairCost left right) (pairCost left next) :=
  ⟨(typeCost A).shiftStrictAmount (Nat.add_lt_add_right ((typeCost B).magnitudeStrict less) 1) ((typeCost A).leRefl _),
    (typeCost B).shiftStrictValue less⟩

private def applyCost (function : CostValue (.arrow A B)) (argument : CostValue A) : CostValue B :=
  (typeCost B).shift ((typeCost A).magnitude argument + 1) (function.run argument)

private theorem applyCost_mono {first next : CostValue (.arrow A B)} {a b : CostValue A}
    (functions : (typeCost (.arrow A B)).le first next) (arguments : (typeCost A).le a b) :
    (typeCost B).le (applyCost first a) (applyCost next b) :=
  (typeCost B).shiftMono (Nat.add_le_add_right ((typeCost A).magnitudeMono arguments) 1)
    ((typeCost B).leTrans (functions a) (next.mono arguments))

private theorem applyCost_lt_fun {first next : CostValue (.arrow A B)} (argument : CostValue A)
    (functions : (typeCost (.arrow A B)).lt first next) :
    (typeCost B).lt (applyCost first argument) (applyCost next argument) :=
  (typeCost B).shiftStrictValue (functions argument)

private theorem applyCost_lt_arg (function : CostValue (.arrow A B)) {first next : CostValue A}
    (arguments : (typeCost A).lt first next) :
    (typeCost B).lt (applyCost function first) (applyCost function next) :=
  (typeCost B).shiftStrictAmount
    (Nat.add_lt_add_right ((typeCost A).magnitudeStrict arguments) 1)
    (function.mono ((typeCost A).ltLe arguments))

private abbrev MethodCost (A : Ty) := CostValue (.arrow .nat (.arrow A A))

private def methodCost (method : MethodCost A) (predecessor : Nat) (result : CostValue A) : CostValue A :=
  applyCost (applyCost method predecessor) result

private theorem methodCost_mono {first next : MethodCost A} {predecessor : Nat} {a b : CostValue A}
    (methods : (typeCost (.arrow .nat (.arrow A A))).le first next) (results : (typeCost A).le a b) :
    (typeCost A).le (methodCost first predecessor a) (methodCost next predecessor b) :=
  applyCost_mono (applyCost_mono methods (Nat.le_refl predecessor)) results

private theorem methodCost_lt {first next : MethodCost A} (predecessor : Nat) (result : CostValue A)
    (methods : (typeCost (.arrow .nat (.arrow A A))).lt first next) :
    (typeCost A).lt (methodCost first predecessor result) (methodCost next predecessor result) :=
  applyCost_lt_fun (A := A) (B := A) result (applyCost_lt_fun (A := .nat) (B := .arrow A A) predecessor methods)

/-- A recursor's previous cost and the cost of its successor method are
charged pointwise at the result type. In particular, a step in either
method still lowers cost even when the currently observed input is zero. -/
private def recCost (atZero : CostValue A) (method : MethodCost A) : Nat → CostValue A
  | 0 => (typeCost A).shift 1 ((typeCost A).plus atZero (methodCost method 0 (typeCost A).zero))
  | predecessor + 1 =>
    let previous := recCost atZero method predecessor
    (typeCost A).shift 1 ((typeCost A).plus previous (methodCost method predecessor previous))

private theorem recCost_lt_succ (atZero : CostValue A) (method : MethodCost A) (n : Nat) :
    (typeCost A).lt (recCost atZero method n) (recCost atZero method (n+1)) :=
  (typeCost A).leLtTrans ((typeCost A).lePlusLeft _ _) ((typeCost A).shiftPositive Nat.one_pos)

private theorem recCost_mono_input (atZero : CostValue A) (method : MethodCost A) {a b : Nat}
    (inputs : a ≤ b) : (typeCost A).le (recCost atZero method a) (recCost atZero method b) := by
  induction inputs with
  | refl => exact (typeCost A).leRefl _
  | step _ prior => exact (typeCost A).leTrans prior ((typeCost A).ltLe (recCost_lt_succ _ _ _))

private theorem recCost_lt_input (atZero : CostValue A) (method : MethodCost A) {a b : Nat}
    (inputs : a < b) : (typeCost A).lt (recCost atZero method a) (recCost atZero method b) :=
  (typeCost A).ltLeTrans (recCost_lt_succ _ _ _) (recCost_mono_input _ _ inputs)

private theorem recCost_mono_components {firstZero nextZero : CostValue A} {firstMethod nextMethod : MethodCost A}
    (zeroes : (typeCost A).le firstZero nextZero)
    (methods : (typeCost (.arrow .nat (.arrow A A))).le firstMethod nextMethod) :
    ∀ n, (typeCost A).le (recCost firstZero firstMethod n) (recCost nextZero nextMethod n)
  | 0 => (typeCost A).shiftMono (Nat.le_refl _)
      ((typeCost A).plusMono zeroes (methodCost_mono methods ((typeCost A).leRefl _)))
  | n+1 =>
    let prior := recCost_mono_components zeroes methods n
    (typeCost A).shiftMono (Nat.le_refl _) ((typeCost A).plusMono prior (methodCost_mono methods prior))

private theorem recCost_lt_components {firstZero nextZero : CostValue A} {firstMethod nextMethod : MethodCost A}
    (base : (typeCost A).lt (recCost firstZero firstMethod 0) (recCost nextZero nextMethod 0))
    (methods : (typeCost (.arrow .nat (.arrow A A))).le firstMethod nextMethod) :
    ∀ n, (typeCost A).lt (recCost firstZero firstMethod n) (recCost nextZero nextMethod n)
  | 0 => base
  | n+1 =>
    let prior := recCost_lt_components base methods n
    (typeCost A).shiftStrictValue ((typeCost A).plusStrictLeft prior (methodCost_mono methods ((typeCost A).ltLe prior)))

private def sumCosts : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, costs => costs 0 + sumCosts (fun i : Fin n => costs i.succ)

private theorem sumCosts_mono {first next : Fin n → Nat} (values : ∀ i, first i ≤ next i) :
    sumCosts first ≤ sumCosts next := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (values 0) (ih (fun i => values i.succ))

private theorem sumCosts_strict {first next : Fin n → Nat} (values : ∀ i, first i ≤ next i)
    {changed : Fin n} (less : first changed < next changed) : sumCosts first < sumCosts next := by
  induction n with
  | zero => exact Fin.elim0 changed
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) changed less
    · intro firstLess
      exact Nat.add_lt_add_of_lt_of_le firstLess (sumCosts_mono (fun (i : Fin n) => values i.succ))
    · intro nextLess
      exact Nat.add_lt_add_of_le_of_lt (values 0) (ih (fun i => values i.succ) nextLess)

private theorem affine_mono (form : Affine n) {first next : Fin n → Nat} (values : ∀ i, first i ≤ next i) :
    form.eval first ≤ form.eval next := by
  cases form with
  | constant => exact Nat.le_refl _
  | shifted i offset => exact Nat.add_le_add_right (values i) offset

private def annotatedCost (form : Affine n) (values : Fin n → Nat) : Nat :=
  form.eval values + sumCosts values + 1

private theorem annotatedCost_mono (form : Affine n) {first next : Fin n → Nat} (values : ∀ i, first i ≤ next i) :
    annotatedCost form first ≤ annotatedCost form next :=
  Nat.add_le_add_right (Nat.add_le_add (affine_mono form values) (sumCosts_mono values)) 1

private theorem annotatedCost_lt (form : Affine n) {first next : Fin n → Nat} (values : ∀ i, first i ≤ next i)
    {changed : Fin n} (less : first changed < next changed) :
    annotatedCost form first < annotatedCost form next :=
  Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt (affine_mono form values) (sumCosts_strict values less)) 1

private structure Interpretation (Γ : List Ty) (A : Ty) where
  run : CostEnv Γ → CostValue A
  mono : ∀ {a b}, a.le b → (typeCost A).le (run a) (run b)

private def Term.interpretation : Term Γ d A → Interpretation Γ A
  | .var name => ⟨fun env => env name, fun h => h name⟩
  | .lam body =>
    let cost := body.interpretation
    ⟨fun env => ⟨fun input => cost.run (env.extend input),
      fun h => cost.mono (CostEnv.le_extend env.le_refl h)⟩,
      fun h input => cost.mono (CostEnv.le_extend h ((typeCost _).leRefl input))⟩
  | .app function argument =>
    let f := function.interpretation
    let a := argument.interpretation
    ⟨fun env => applyCost (f.run env) (a.run env), fun h => applyCost_mono (f.mono h) (a.mono h)⟩
  | .pair left right =>
    let l := left.interpretation
    let r := right.interpretation
    ⟨fun env => pairCost (l.run env) (r.run env), fun related => pairCost_mono (l.mono related) (r.mono related)⟩
  | .first value =>
    let cost := value.interpretation
    ⟨fun env => (cost.run env).1, fun related => (cost.mono related).1⟩
  | .second value =>
    let cost := value.interpretation
    ⟨fun env => (cost.run env).2, fun related => (cost.mono related).2⟩
  | .zero => ⟨fun _ => (0 : Nat), fun _ => Nat.le_refl _⟩
  | .succ predecessor =>
    let cost := predecessor.interpretation
    ⟨fun env => Nat.succ (cost.run env), fun h => Nat.add_le_add_right (cost.mono h) 1⟩
  | .eliminate input atZero method =>
    let n := input.interpretation
    let z := atZero.interpretation
    let m := method.interpretation
    ⟨fun env => recCost (z.run env) (m.run env) (n.run env), fun h =>
      (typeCost _).leTrans (recCost_mono_components (z.mono h) (m.mono h) _) (recCost_mono_input _ _ (n.mono h))⟩
  | .annotated code _ args =>
    ⟨fun env => annotatedCost code.affineRead (fun i => (args i).interpretation.run env),
      fun h => annotatedCost_mono _ (fun i => (args i).interpretation.mono h)⟩

private def Term.cost (term : Term Γ d A) (env : CostEnv Γ) : CostValue A := term.interpretation.run env

private theorem CostEnv.rename_extend (target : CostEnv Δ) (names : Renaming Γ Δ) (value : CostValue A) :
    (fun {T} (name : Var (A :: Γ) T) => (target.extend value) (names.lift name)) =
      (CostEnv.extend (fun {_} name => target (names name)) value : CostEnv (A :: Γ)) := by
  funext type name
  cases name <;> rfl

private theorem Term.cost_rename (term : Term Γ d A) (names : Renaming Γ Δ) (env : CostEnv Δ) :
    (term.rename names).cost env = term.cost (fun {_} name => env (names name)) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    apply CostMap.ext
    intro input
    change (body.rename names.lift).cost (env.extend input) =
      body.cost (CostEnv.extend (fun {_} name => env (names name)) input)
    rw [ih, CostEnv.rename_extend]
  | app function argument functionIH argumentIH =>
    change applyCost ((function.rename names).cost env) ((argument.rename names).cost env) =
      applyCost (function.cost (fun {_} name => env (names name))) (argument.cost (fun {_} name => env (names name)))
    rw [functionIH, argumentIH]
  | pair left right leftIH rightIH =>
    change pairCost ((left.rename names).cost env) ((right.rename names).cost env) =
      pairCost (left.cost (fun {_} name => env (names name))) (right.cost (fun {_} name => env (names name)))
    rw [leftIH, rightIH]
  | first value ih => exact congrArg Prod.fst (ih names env)
  | second value ih => exact congrArg Prod.snd (ih names env)
  | zero => rfl
  | succ predecessor ih =>
    exact congrArg Nat.succ (ih names env)
  | eliminate input atZero method inputIH zeroIH methodIH =>
    let oldEnv : CostEnv _ := fun {_} name => env (names name)
    change recCost ((atZero.rename names).cost env) ((method.rename names).cost env) ((input.rename names).cost env) =
      recCost (atZero.cost oldEnv) (method.cost oldEnv) (input.cost oldEnv)
    rw [inputIH, zeroIH, methodIH]
  | annotated code checked args ih =>
    change annotatedCost code.affineRead (fun i => ((args i).rename names).cost env) =
      annotatedCost code.affineRead (fun i => (args i).cost (fun {_} name => env (names name)))
    exact congrArg (annotatedCost code.affineRead) (funext fun i => ih i names env)

private theorem Term.cost_weaken (term : Term Γ d A) (env : CostEnv Γ) (input : CostValue B) :
    (term.weaken (B := B)).cost (env.extend input) = term.cost env :=
  term.cost_rename Var.there (env.extend input)

private theorem CostEnv.subst_extend (values : CostEnv Δ) (env : Environment Γ Δ d) (value : CostValue A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).cost (values.extend value)) =
      (CostEnv.extend (fun {_} name => (env name).cost values) value : CostEnv (A :: Γ)) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (env old).cost_weaken values value

private theorem Term.cost_subst (term : Term Γ d A) (env : Environment Γ Δ d) (values : CostEnv Δ) :
    (term.subst env).cost values = term.cost (fun {_} name => (env name).cost values) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih =>
    apply CostMap.ext
    intro input
    change (body.subst env.lift).cost (values.extend input) =
      body.cost (CostEnv.extend (fun {_} name => (env name).cost values) input)
    rw [ih, CostEnv.subst_extend]
  | app function argument functionIH argumentIH =>
    change applyCost ((function.subst env).cost values) ((argument.subst env).cost values) =
      applyCost (function.cost (fun {_} name => (env name).cost values)) (argument.cost (fun {_} name => (env name).cost values))
    rw [functionIH, argumentIH]
  | pair left right leftIH rightIH =>
    change pairCost ((left.subst env).cost values) ((right.subst env).cost values) =
      pairCost (left.cost (fun {_} name => (env name).cost values)) (right.cost (fun {_} name => (env name).cost values))
    rw [leftIH, rightIH]
  | first value ih => exact congrArg Prod.fst (ih env values)
  | second value ih => exact congrArg Prod.snd (ih env values)
  | zero => rfl
  | succ predecessor ih =>
    exact congrArg Nat.succ (ih env values)
  | eliminate input atZero method inputIH zeroIH methodIH =>
    let oldValues : CostEnv _ := fun {_} name => (env name).cost values
    change recCost ((atZero.subst env).cost values) ((method.subst env).cost values) ((input.subst env).cost values) =
      recCost (atZero.cost oldValues) (method.cost oldValues) (input.cost oldValues)
    rw [inputIH, zeroIH, methodIH]
  | annotated code checked args ih =>
    change annotatedCost code.affineRead (fun i => ((args i).subst env).cost values) =
      annotatedCost code.affineRead (fun i => (args i).cost (fun {_} name => (env name).cost values))
    exact congrArg (annotatedCost code.affineRead) (funext fun i => ih i env values)

private theorem cost_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) (env : CostEnv Γ) :
    (beta body argument).cost env = body.cost (env.extend (argument.cost env)) := by
  rw [beta, body.cost_subst]
  congr 1
  funext type name
  cases name <;> rfl

private theorem Term.cost_addOffset (base : Term Γ d .nat) (env : CostEnv Γ) (offset : Nat) :
    (base.addOffset offset).cost env = Nat.add (base.cost env) offset := by
  induction offset with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem Term.cost_ofAffine (args : Fin n → Term Γ d .nat) (form : Affine n) (env : CostEnv Γ) :
    (Term.ofAffine args form).cost env = form.eval (fun i => (args i).cost env) := by
  cases form with
  | constant =>
    simp only [Term.ofAffine, Term.cost_addOffset, Affine.eval]
    exact Nat.zero_add _
  | shifted =>
    simp only [Term.ofAffine, Term.cost_addOffset, Affine.eval]
    rfl

/-- Every compatible step decreases the interpretation pointwise at its
actual type. At arrows this means strict decrease at every input. -/
private theorem Step.cost_decreases {first next : Term Γ d A} (step : Step first next) :
    ∀ env, (typeCost A).lt (next.cost env) (first.cost env) := by
  induction step with
  | beta body argument =>
    intro env
    rw [cost_beta]
    apply (typeCost _).shiftPositive
    exact Nat.succ_pos _
  | firstCut left right =>
    intro env
    exact (typeCost _).shiftPositive (Nat.succ_pos ((typeCost _).magnitude (right.cost env)))
  | secondCut left right =>
    intro env
    exact (typeCost _).shiftPositive (Nat.succ_pos ((typeCost _).magnitude (left.cost env)))
  | zeroCut atZero method =>
    intro env
    exact (typeCost _).leLtTrans ((typeCost _).lePlusLeft _ _) ((typeCost _).shiftPositive Nat.one_pos)
  | successorCut predecessor atZero method =>
    intro env
    exact (typeCost _).leLtTrans ((typeCost _).lePlusRight _ _) ((typeCost _).shiftPositive Nat.one_pos)
  | annotation code checked args =>
    intro env
    rw [Term.cost_ofAffine]
    change _ < annotatedCost code.affineRead (fun i => (args i).cost env)
    unfold annotatedCost
    omega
  | lam _ ih =>
    intro env input
    exact ih (env.extend input)
  | appFun argument _ ih =>
    intro env
    exact applyCost_lt_fun (argument.cost env) (ih env)
  | appArg function _ ih =>
    intro env
    exact applyCost_lt_arg (function.cost env) (ih env)
  | pairLeft right _ ih =>
    intro env
    exact pairCost_lt_left (right.cost env) (ih env)
  | pairRight left _ ih =>
    intro env
    exact pairCost_lt_right (left.cost env) (ih env)
  | firstArg _ ih =>
    intro env
    exact (ih env).1
  | secondArg _ ih =>
    intro env
    exact (ih env).2
  | succ _ ih =>
    intro env
    exact Nat.succ_lt_succ (ih env)
  | eliminateInput atZero method _ ih =>
    intro env
    exact recCost_lt_input (atZero.cost env) (method.cost env) (ih env)
  | eliminateZero input method _ ih =>
    intro env
    apply recCost_lt_components _ (fun _ => (typeCost _).leRefl _)
    exact (typeCost _).shiftStrictValue ((typeCost _).plusStrictLeft (ih env) ((typeCost _).leRefl _))
  | eliminateMethod input atZero _ ih =>
    intro env
    apply recCost_lt_components _ (fun predecessor value => (typeCost _).ltLe (ih env predecessor value))
    exact (typeCost _).shiftStrictValue
      ((typeCost _).plusStrictRight ((typeCost _).leRefl _) (methodCost_lt 0 ((typeCost _).zero) (ih env)))
  | @annotatedArg _ _ _ result code checked args index _ ih =>
    intro env
    change annotatedCost code.affineRead (fun i => (updateArg args index _ i).cost env) <
      annotatedCost code.affineRead (fun i => (args i).cost env)
    apply annotatedCost_lt _ (changed := index)
    · intro i
      by_cases atIndex : i = index
      · subst i
        simpa [updateArg] using Nat.le_of_lt (ih env)
      · simpa [updateArg, atIndex] using Nat.le_refl ((args i).cost env)
    · rw [show updateArg args index result index = result by simp [updateArg]]
      exact ih env

/-- A natural-number bound on the length of any reduction sequence in
the higher-type compatible source calculus. No ordinary valuation is
required from the caller. -/
def Term.reductionCost (term : Term Γ d A) : Nat :=
  (typeCost A).magnitude (term.cost (fun {T} _ => (typeCost T).zero))

theorem Step.reductionCost_decreases {first next : Term Γ d A} (step : Step first next) :
    next.reductionCost < first.reductionCost :=
  (typeCost A).magnitudeStrict (step.cost_decreases _)

theorem step_wellFounded (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun next first : Term Γ d A => Step first next) :=
  Subrelation.wf (fun step => step.reductionCost_decreases) (measure Term.reductionCost).wf

theorem trace_length_le_cost (trace : Nat → Term Γ d A) (count : Nat)
    (steps : ∀ index < count, Step (trace index) (trace (index + 1))) :
    (trace count).reductionCost + count ≤ (trace 0).reductionCost := by
  induction count with
  | zero => exact Nat.le_refl _
  | succ count ih =>
    have previous := ih (fun index before => steps index (Nat.lt_trans before (Nat.lt_succ_self _)))
    have decrease := (steps count (Nat.lt_succ_self _)).reductionCost_decreases
    omega

private theorem Term.cost_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) (env : CostEnv Γ) :
    (term.reindex sub).cost env = term.cost env := by
  induction term generalizing e with
  | var name => rfl
  | lam body ih =>
    apply CostMap.ext
    intro input
    exact ih sub (env.extend input)
  | app function argument functionIH argumentIH =>
    change applyCost ((function.reindex sub).cost env) ((argument.reindex sub).cost env) =
      applyCost (function.cost env) (argument.cost env)
    rw [functionIH, argumentIH]
  | pair left right leftIH rightIH =>
    change pairCost ((left.reindex sub).cost env) ((right.reindex sub).cost env) =
      pairCost (left.cost env) (right.cost env)
    rw [leftIH, rightIH]
  | first value ih => exact congrArg Prod.fst (ih sub env)
  | second value ih => exact congrArg Prod.snd (ih sub env)
  | zero => rfl
  | succ predecessor ih => exact congrArg Nat.succ (ih sub env)
  | eliminate input atZero method inputIH zeroIH methodIH =>
    change recCost ((atZero.reindex sub).cost env) ((method.reindex sub).cost env) ((input.reindex sub).cost env) =
      recCost (atZero.cost env) (method.cost env) (input.cost env)
    rw [inputIH, zeroIH, methodIH]
  | annotated code checked args ih =>
    change annotatedCost (code.reindex sub).affineRead (fun i => ((args i).reindex sub).cost env) =
      annotatedCost code.affineRead (fun i => (args i).cost env)
    rw [Glue.Sections.OpenNatElimination.affineRead_reindex]
    exact congrArg (annotatedCost code.affineRead) (funext fun i => ih i sub env)

theorem Term.reductionCost_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    (term.reindex sub).reductionCost = term.reductionCost :=
  congrArg (typeCost A).magnitude (term.cost_reindex sub _)

/-- Directed eta contraction at arrow and product types, in each
well-typed term context. The duplicated product argument is literally
the same term and the function is weakened under the eta binder. -/
inductive EtaStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | function (term : Term Γ d (.arrow A B)) :
      EtaStep (.lam (.app term.weaken (.var .here))) term
  | product (term : Term Γ d (.product A B)) :
      EtaStep (.pair (.first term) (.second term)) term
  | lam {left right : Term (A :: Γ) d B} : EtaStep left right → EtaStep (.lam left) (.lam right)
  | appFun (argument : Term Γ d A) {left right : Term Γ d (.arrow A B)} :
      EtaStep left right → EtaStep (.app left argument) (.app right argument)
  | appArg (function : Term Γ d (.arrow A B)) {left right : Term Γ d A} :
      EtaStep left right → EtaStep (.app function left) (.app function right)
  | pairLeft (right : Term Γ d B) {first next : Term Γ d A} :
      EtaStep first next → EtaStep (.pair first right) (.pair next right)
  | pairRight (left : Term Γ d A) {first next : Term Γ d B} :
      EtaStep first next → EtaStep (.pair left first) (.pair left next)
  | firstArg {left right : Term Γ d (.product A B)} : EtaStep left right → EtaStep (.first left) (.first right)
  | secondArg {left right : Term Γ d (.product A B)} : EtaStep left right → EtaStep (.second left) (.second right)
  | succ {first next : Term Γ d .nat} : EtaStep first next → EtaStep (.succ first) (.succ next)
  | eliminateInput (atZero : Term Γ d A) (method : Term Γ d (.arrow .nat (.arrow A A))) {first next : Term Γ d .nat} :
      EtaStep first next → EtaStep (.eliminate first atZero method) (.eliminate next atZero method)
  | eliminateZero (input : Term Γ d .nat) (method : Term Γ d (.arrow .nat (.arrow A A))) {first next : Term Γ d A} :
      EtaStep first next → EtaStep (.eliminate input first method) (.eliminate input next method)
  | eliminateMethod (input : Term Γ d .nat) (atZero : Term Γ d A)
      {first next : Term Γ d (.arrow .nat (.arrow A A))} :
      EtaStep first next → EtaStep (.eliminate input atZero first) (.eliminate input atZero next)
  | annotatedArg (code : Glue.Sections.RecursiveAnnotatedNat.Term arity d)
      (checked : code.symbolicCheck = true) (args : Fin arity → Term Γ d .nat) (index : Fin arity) :
      EtaStep (args index) next → EtaStep (.annotated code checked args) (.annotated code checked (updateArg args index next))

private theorem EtaStep.cost_decreases {first next : Term Γ d A} (move : EtaStep first next) :
    ∀ env, (typeCost A).lt (next.cost env) (first.cost env) := by
  induction move with
  | @function Γ d A B term =>
    intro env input
    change (typeCost B).lt ((term.cost env).run input)
      (applyCost ((term.weaken (B := A)).cost (env.extend input)) input)
    rw [term.cost_weaken]
    exact (typeCost B).shiftPositive (Nat.succ_pos _)
  | @product Γ d A B term =>
    intro env
    exact ⟨(typeCost A).shiftPositive (Nat.succ_pos _),
      (typeCost B).shiftPositive (Nat.succ_pos _)⟩
  | lam _ ih => exact fun env input => ih (env.extend input)
  | appFun argument _ ih => exact fun env => applyCost_lt_fun (argument.cost env) (ih env)
  | appArg function _ ih => exact fun env => applyCost_lt_arg (function.cost env) (ih env)
  | pairLeft right _ ih => exact fun env => pairCost_lt_left (right.cost env) (ih env)
  | pairRight left _ ih => exact fun env => pairCost_lt_right (left.cost env) (ih env)
  | firstArg _ ih => exact fun env => (ih env).1
  | secondArg _ ih => exact fun env => (ih env).2
  | succ _ ih => exact fun env => Nat.succ_lt_succ (ih env)
  | eliminateInput atZero method _ ih =>
    exact fun env => recCost_lt_input (atZero.cost env) (method.cost env) (ih env)
  | eliminateZero input method _ ih =>
    intro env
    apply recCost_lt_components _ (fun _ => (typeCost _).leRefl _)
    exact (typeCost _).shiftStrictValue ((typeCost _).plusStrictLeft (ih env) ((typeCost _).leRefl _))
  | eliminateMethod input atZero _ ih =>
    intro env
    apply recCost_lt_components _ (fun predecessor value => (typeCost _).ltLe (ih env predecessor value))
    exact (typeCost _).shiftStrictValue
      ((typeCost _).plusStrictRight ((typeCost _).leRefl _) (methodCost_lt 0 ((typeCost _).zero) (ih env)))
  | @annotatedArg _ _ _ result code checked args index _ ih =>
    intro env
    change annotatedCost code.affineRead (fun i => (updateArg args index _ i).cost env) <
      annotatedCost code.affineRead (fun i => (args i).cost env)
    apply annotatedCost_lt _ (changed := index)
    · intro i
      by_cases atIndex : i = index
      · subst i
        simpa [updateArg] using Nat.le_of_lt (ih env)
      · simpa [updateArg, atIndex] using Nat.le_refl ((args i).cost env)
    · rw [show updateArg args index result index = result by simp [updateArg]]
      exact ih env

theorem EtaStep.reductionCost_decreases {first next : Term Γ d A} (move : EtaStep first next) :
    next.reductionCost < first.reductionCost :=
  (typeCost A).magnitudeStrict (move.cost_decreases (fun {_} _ => (typeCost _).zero))

abbrev StepWithEta (first next : Term Γ d A) : Prop := Step first next ∨ EtaStep first next

theorem StepWithEta.reductionCost_decreases {first next : Term Γ d A} (move : StepWithEta first next) :
    next.reductionCost < first.reductionCost :=
  move.elim Step.reductionCost_decreases EtaStep.reductionCost_decreases

/-- The compatible eta contractions can be freely interleaved with
all computational steps without weakening the natural-valued bound. -/
theorem stepWithEta_wellFounded (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun next first : Term Γ d A => StepWithEta first next) :=
  Subrelation.wf (fun move => StepWithEta.reductionCost_decreases move) (measure Term.reductionCost).wf

end NatCubical.HigherRecursion
