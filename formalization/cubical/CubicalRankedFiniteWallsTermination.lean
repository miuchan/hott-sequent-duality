import CubicalRankedFiniteWalls

namespace NatCubical.RankedFiniteWalls

open BoundSides (CubeSub Dimension)
open SimpleFunctions (Ty Var Renaming ReductionPath)
open NatCubical.Glue.Sections

/-- Pointwise costs of higher-order terms. Addition at function type
combines all potential computations at the same supplied argument. -/
private structure CostOrder where
  Carrier : Type
  le : Carrier → Carrier → Prop
  lt : Carrier → Carrier → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  zero : Carrier
  magnitude : Carrier → Nat
  magMono : ∀ {a b}, le a b → magnitude a ≤ magnitude b
  magStrict : ∀ {a b}, lt a b → magnitude a < magnitude b
  add : Carrier → Carrier → Carrier
  addMono : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  addStrictLeft : ∀ {a b c}, lt a b → lt (add a c) (add b c)
  addStrictRight : ∀ {a b c}, lt a b → lt (add c a) (add c b)
  leAddLeft : ∀ a b, le a (add a b)
  leAddRight : ∀ a b, le b (add a b)
  shift : Nat → Carrier → Carrier
  shiftMono : ∀ {m n a b}, m ≤ n → le a b → le (shift m a) (shift n b)
  shiftStrictValue : ∀ {n a b}, lt a b → lt (shift n a) (shift n b)
  shiftStrictAmount : ∀ {m n a b}, m < n → le a b → lt (shift m a) (shift n b)
  shiftPositive : ∀ {n a}, 0 < n → lt a (shift n a)

private structure CostMap (a b : CostOrder) where
  run : a.Carrier → b.Carrier
  mono : ∀ {first next}, a.le first next → b.le (run first) (run next)

private theorem CostMap.ext {a b : CostOrder} {first next : CostMap a b}
    (equal : ∀ input, first.run input = next.run input) : first = next := by
  cases first
  cases next
  have h := funext equal
  cases h
  rfl

private def natCost : CostOrder where
  Carrier := Nat
  le := Nat.le
  lt := Nat.lt
  refl := Nat.le_refl
  trans := Nat.le_trans
  le_of_lt := Nat.le_of_lt
  lt_of_le_of_lt := Nat.lt_of_le_of_lt
  zero := 0
  magnitude := id
  magMono := id
  magStrict := id
  add := Nat.add
  addMono := Nat.add_le_add
  addStrictLeft := fun h => Nat.add_lt_add_right h _
  addStrictRight := fun h => Nat.add_lt_add_left h _
  leAddLeft := by intro a b; change a ≤ a+b; omega
  leAddRight := by intro a b; change b ≤ a+b; omega
  shift := Nat.add
  shiftMono := Nat.add_le_add
  shiftStrictValue := fun h => Nat.add_lt_add_left h _
  shiftStrictAmount := Nat.add_lt_add_of_lt_of_le
  shiftPositive := by intro n a positive; change a < n+a; omega

private def arrowCost (a b : CostOrder) : CostOrder where
  Carrier := CostMap a b
  le f g := ∀ x, b.le (f.run x) (g.run x)
  lt f g := ∀ x, b.lt (f.run x) (g.run x)
  refl _ _ := b.refl _
  trans fg gh x := b.trans (fg x) (gh x)
  le_of_lt h x := b.le_of_lt (h x)
  lt_of_le_of_lt fg gh x := b.lt_of_le_of_lt (fg x) (gh x)
  zero := ⟨fun _ => b.zero, fun _ => b.refl _⟩
  magnitude f := b.magnitude (f.run a.zero)
  magMono h := b.magMono (h a.zero)
  magStrict h := b.magStrict (h a.zero)
  add f g := ⟨fun x => b.add (f.run x) (g.run x), fun h => b.addMono (f.mono h) (g.mono h)⟩
  addMono fg hk x := b.addMono (fg x) (hk x)
  addStrictLeft h x := b.addStrictLeft (h x)
  addStrictRight h x := b.addStrictRight (h x)
  leAddLeft f g x := b.leAddLeft (f.run x) (g.run x)
  leAddRight f g x := b.leAddRight (f.run x) (g.run x)
  shift n f := ⟨fun x => b.shift n (f.run x), fun h => b.shiftMono (Nat.le_refl _) (f.mono h)⟩
  shiftMono n h x := b.shiftMono n (h x)
  shiftStrictValue h x := b.shiftStrictValue (h x)
  shiftStrictAmount n h x := b.shiftStrictAmount n (h x)
  shiftPositive n _ := b.shiftPositive n

private def costs : Ty → CostOrder
  | .nat => natCost
  | .arrow a b => arrowCost (costs a) (costs b)

private abbrev Value (A : Ty) := (costs A).Carrier
private abbrev Valuation (Γ : List Ty) := ∀ {A}, Var Γ A → Value A

private def Valuation.extend (env : Valuation Γ) (value : Value A) : Valuation (A :: Γ) :=
  fun {_} name => match name with
  | .here => value
  | .there prev => env prev

private def Valuation.le (first next : Valuation Γ) : Prop :=
  ∀ {A} (name : Var Γ A), (costs A).le (first name) (next name)

private theorem Valuation.extend_le {first next : Valuation Γ} (env : first.le next)
    {a b : Value A} (values : (costs A).le a b) :
    Valuation.le (first.extend a) (next.extend b) := by
  intro T name
  cases name with
  | here => exact values
  | there prev => exact env prev

private structure Cost (Γ : List Ty) (A : Ty) where
  run : Valuation Γ → Value A
  mono : ∀ {first next}, first.le next → (costs A).le (run first) (run next)

private def lambdaCost (body : Cost (A :: Γ) B) : Cost Γ (.arrow A B) where
  run env := ⟨fun input => body.run (env.extend input),
    fun h => body.mono (Valuation.extend_le (fun name => (costs _).refl (env name)) h)⟩
  mono h input := body.mono (Valuation.extend_le h ((costs _).refl input))

private def applyCost (f : Value (.arrow A B)) (a : Value A) : Value B :=
  (costs B).shift ((costs A).magnitude a + 1) (f.run a)

private def applicationCost (fn : Cost Γ (.arrow A B)) (arg : Cost Γ A) : Cost Γ B where
  run env := applyCost (fn.run env) (arg.run env)
  mono {first next} h := (costs B).shiftMono
    (Nat.add_le_add_right ((costs A).magMono (arg.mono h)) 1)
    ((costs B).trans ((fn.mono h) (arg.run first)) ((fn.run next).mono (arg.mono h)))

variable {rank : Ty}
mutual
private def Term.costFn : Term rank Γ d A → Cost Γ A
  | .var name => ⟨fun env => env name, fun h => h name⟩
  | .lam body => lambdaCost body.costFn
  | .app fn arg => applicationCost fn.costFn arg.costFn
  | .cut arg body => applicationCost (lambdaCost body.costFn) arg.costFn
  | .box bottom sides =>
    let cap := bottom.costFn
    let wall := sides.costFn
    ⟨fun env => (costs rank).shift 1 ((costs rank).add (cap.run env) (wall.run env)),
      fun h => (costs rank).shiftMono (Nat.le_refl _) ((costs rank).addMono (cap.mono h) (wall.mono h))⟩

private def Walls.costFn : Walls rank Γ d → Cost Γ rank
  | .nil => ⟨fun _ => (costs rank).zero, fun _ => (costs rank).refl _⟩
  | .cons _ side rest =>
    let first := side.costFn
    let next := rest.costFn
    ⟨fun env => (costs rank).add (first.run env) (next.run env),
      fun h => (costs rank).addMono (first.mono h) (next.mono h)⟩
end

private abbrev Term.cost (term : Term rank Γ d A) (env : Valuation Γ) := term.costFn.run env
private abbrev Walls.cost (walls : Walls rank Γ d) (env : Valuation Γ) := walls.costFn.run env

private theorem valuation_rename_extend (env : Valuation Δ) (names : Renaming Γ Δ) (input : Value A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.extend input) (names.lift name)) =
      (Valuation.extend (fun {_} name => env (names name)) input : Valuation (A :: Γ)) := by
  funext T name
  cases name <;> rfl

mutual
private theorem Term.cost_rename (names : Renaming Γ Δ) (env : Valuation Δ) :
    (term : Term rank Γ d A) → (term.rename names).cost env = term.cost (fun {_} name => env (names name))
  | .var _ => rfl
  | .lam body => by
    apply CostMap.ext
    intro input
    change (body.rename names.lift).cost (env.extend input) =
      body.cost (Valuation.extend (fun {_} name => env (names name)) input)
    rw [body.cost_rename names.lift, valuation_rename_extend]
  | .app fn arg => by
    change applyCost ((fn.rename names).cost env) ((arg.rename names).cost env) =
      applyCost (fn.cost (fun {_} name => env (names name))) (arg.cost (fun {_} name => env (names name)))
    rw [fn.cost_rename, arg.cost_rename]
  | .cut arg body => by
    simp only [Term.rename, Term.cost, Term.costFn, applicationCost, lambdaCost, applyCost,
      arg.cost_rename, body.cost_rename, valuation_rename_extend]
  | .box cap wall => by
    simp only [Term.rename, Term.cost, Term.costFn, cap.cost_rename, wall.cost_rename]

private theorem Walls.cost_rename (names : Renaming Γ Δ) (env : Valuation Δ) :
    (wall : Walls rank Γ d) → (wall.rename names).cost env = wall.cost (fun {_} name => env (names name))
  | .nil => rfl
  | .cons _ side rest => by
    simp only [Walls.rename, Walls.cost, Walls.costFn, side.cost_rename, rest.cost_rename]
end

mutual
private theorem Term.cost_reindex (sub : CubeSub d e) (env : Valuation Γ) :
    (term : Term rank Γ d A) → (term.reindex sub).cost env = term.cost env
  | .var _ => rfl
  | .lam body => CostMap.ext (fun input => body.cost_reindex sub (env.extend input))
  | .app fn arg => by simp only [Term.reindex, Term.cost, Term.costFn, applicationCost, fn.cost_reindex, arg.cost_reindex]
  | .cut arg body => by
    simp only [Term.reindex, Term.cost, Term.costFn, applicationCost, lambdaCost, applyCost,
      arg.cost_reindex, body.cost_reindex]
  | .box cap wall => by simp only [Term.reindex, Term.cost, Term.costFn, cap.cost_reindex, wall.cost_reindex]

private theorem Walls.cost_reindex (sub : CubeSub d e) (env : Valuation Γ) :
    (wall : Walls rank Γ d) → (wall.reindex sub).cost env = wall.cost env
  | .nil => rfl
  | .cons _ side rest => by
    simp only [Walls.reindex, Walls.cost, Walls.costFn, side.cost_reindex, rest.cost_reindex]
end

private theorem valuation_subst_extend (env : Valuation Δ) (replacement : Environment rank Γ Δ d) (input : Value A) :
    (fun {T} (name : Var (A :: Γ) T) => (replacement.lift name).cost (env.extend input)) =
      (Valuation.extend (fun {_} name => (replacement name).cost env) input : Valuation (A :: Γ)) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (replacement old).cost_rename Var.there (env.extend input)

private theorem valuation_subst_weaken (env : Valuation Δ) (replacement : Environment rank Γ Δ d) :
    (fun {T} (name : Var Γ T) => ((replacement.reindex (CubeSub.weaken : CubeSub d (d+1))) name).cost env) =
      (fun {T} (name : Var Γ T) => (replacement name).cost env) := by
  funext T name
  exact (replacement name).cost_reindex CubeSub.weaken env

mutual
private theorem Term.cost_subst (replacement : Environment rank Γ Δ d) (env : Valuation Δ) :
    (term : Term rank Γ d A) → (term.subst replacement).cost env =
      term.cost (fun {_} name => (replacement name).cost env)
  | .var _ => rfl
  | .lam body => by
    apply CostMap.ext
    intro input
    change (body.subst replacement.lift).cost (env.extend input) =
      body.cost (Valuation.extend (fun {_} name => (replacement name).cost env) input)
    rw [body.cost_subst, valuation_subst_extend]
  | .app fn arg => by
    simp only [Term.subst, Term.cost, Term.costFn, applicationCost, fn.cost_subst, arg.cost_subst]
  | .cut arg body => by
    simp only [Term.subst, Term.cost, Term.costFn, applicationCost, lambdaCost, applyCost,
      arg.cost_subst, body.cost_subst, valuation_subst_extend]
  | .box cap wall => by simp only [Term.subst, Term.cost, Term.costFn, cap.cost_subst, wall.cost_subst]

private theorem Walls.cost_subst (replacement : Environment rank Γ Δ d) (env : Valuation Δ) :
    (wall : Walls rank Γ d) → (wall.subst replacement).cost env =
      wall.cost (fun {_} name => (replacement name).cost env)
  | .nil => rfl
  | .cons _ side rest => by
    simp only [Walls.subst, Walls.cost, Walls.costFn, side.cost_subst, rest.cost_subst, valuation_subst_weaken]
end

private theorem cost_beta (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A) (env : Valuation Γ) :
    (body.subst (Environment.single arg)).cost env = body.cost (env.extend (arg.cost env)) := by
  rw [body.cost_subst]
  apply congrArg (fun env : Valuation (A :: Γ) => body.cost env)
  funext T name
  cases name <;> rfl

private theorem Active.cost_le {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) (env : Valuation Γ) :
    (costs rank).le (side.cost env) (walls.cost env) := by
  induction active with
  | here _ first rest _ => exact (costs rank).leAddLeft (first.cost env) (rest.cost env)
  | there _ first _ ih => exact (costs rank).trans (ih env) ((costs rank).leAddRight _ _)

mutual
private theorem Step.cost_decreases {first next : Term rank Γ d A} (move : Step rank first next) :
    ∀ env, (costs A).lt (next.cost env) (first.cost env) :=
  match move with
  | .beta operand body => fun env => by
    rw [cost_beta]
    exact (costs _).shiftPositive (Nat.succ_pos _)
  | .principal operand body => fun env => by
    rw [cost_beta]
    exact (costs _).shiftPositive (Nat.succ_pos _)
  | .lam step => fun env input => Step.cost_decreases step (env.extend input)
  | .fn operand step => fun env => (costs _).shiftStrictValue (Step.cost_decreases step env (operand.cost env))
  | .arg function step => fun env => by
    have less := Step.cost_decreases step env
    exact (costs _).shiftStrictAmount (Nat.add_lt_add_right ((costs _).magStrict less) 1)
      ((function.cost env).mono ((costs _).le_of_lt less))
  | .cutArg body step => fun env => by
    have less := Step.cost_decreases step env
    exact (costs _).shiftStrictAmount (Nat.add_lt_add_right ((costs _).magStrict less) 1)
      (body.costFn.mono (Valuation.extend_le (fun name => (costs _).refl (env name)) ((costs _).le_of_lt less)))
  | .cutBody operand step => fun env => (costs _).shiftStrictValue (Step.cost_decreases step (env.extend (operand.cost env)))
  | .full bottom member => fun env => by
    rw [Term.cost_reindex]
    exact (costs rank).lt_of_le_of_lt ((costs rank).trans (member.cost_le env) ((costs rank).leAddRight _ _))
      ((costs rank).shiftPositive (by decide))
  | .cap wall step => fun env => (costs rank).shiftStrictValue ((costs rank).addStrictLeft (Step.cost_decreases step env))
  | .walls bottom step => fun env => (costs rank).shiftStrictValue ((costs rank).addStrictRight (WallStep.cost_decreases step env))

private theorem WallStep.cost_decreases {first next : Walls rank Γ d} (move : WallStep rank first next) :
    ∀ env, (costs rank).lt (next.cost env) (first.cost env) :=
  match move with
  | .head _ _ step => fun env => (costs rank).addStrictLeft (Step.cost_decreases step env)
  | .tail _ _ step => fun env => (costs rank).addStrictRight (WallStep.cost_decreases step env)
end

/-- The cost pays for every written wall, regardless of its present
guard. Restriction can activate any wall without changing this cost. -/
def Term.measure (term : Term rank Γ d A) : Nat :=
  (costs A).magnitude (term.cost (fun {_} _ => (costs _).zero))

private theorem cost_zero_le (type : Ty) (value : Value type) : (costs type).le (costs type).zero value :=
  match type with
  | .nat => Nat.zero_le value
  | .arrow _ result => fun arg => cost_zero_le result (value.run arg)

private theorem cost_shift_magnitude (type : Ty) (n : Nat) (value : Value type) :
    (costs type).magnitude ((costs type).shift n value) = n + (costs type).magnitude value :=
  match type with
  | .nat => rfl
  | .arrow arg result => cost_shift_magnitude result n (value.run (costs arg).zero)

theorem Term.measure_lam (body : Term rank (A :: Γ) d B) : (Term.lam body).measure = body.measure := by
  change (costs B).magnitude (body.cost (Valuation.extend (fun {_} _ => (costs _).zero) (costs A).zero)) = _
  unfold Term.measure
  congr 2
  funext T name
  cases name <;> rfl

theorem Term.measure_app_fn (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A) :
    fn.measure ≤ (Term.app fn arg).measure := by
  let env : Valuation Γ := fun {_} _ => (costs _).zero
  let f := fn.cost env
  let a := arg.cost env
  change (costs B).magnitude (f.run (costs A).zero) ≤
    (costs B).magnitude ((costs B).shift ((costs A).magnitude a + 1) (f.run a))
  apply (costs B).magMono
  exact (costs B).trans (f.mono (cost_zero_le A a))
    ((costs B).le_of_lt ((costs B).shiftPositive (Nat.succ_pos _)))

theorem Term.measure_app_arg (fn : Term rank Γ d (.arrow A B)) (arg : Term rank Γ d A) :
    arg.measure ≤ (Term.app fn arg).measure := by
  let env : Valuation Γ := fun {_} _ => (costs _).zero
  change arg.measure ≤ (costs B).magnitude
    ((costs B).shift (arg.measure + 1) ((fn.cost env).run (arg.cost env)))
  rw [cost_shift_magnitude]
  omega

theorem Term.measure_cut_arg (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
    arg.measure ≤ (Term.cut arg body).measure :=
  Term.measure_app_arg (.lam body) arg

theorem Term.measure_cut_body (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
    body.measure ≤ (Term.cut arg body).measure :=
  Nat.le_trans (Nat.le_of_eq (Term.measure_lam body).symm) (Term.measure_app_fn (.lam body) arg)

theorem Term.measure_box_cap (cap : Term rank Γ d rank) (wall : Walls rank Γ d) :
    cap.measure ≤ (Term.box cap wall).measure := by
  let order := costs rank
  apply order.magMono
  exact order.trans (order.leAddLeft _ _) (order.le_of_lt (order.shiftPositive (by decide)))

theorem Term.measure_box_head (cap : Term rank Γ d rank) (guard : Dimension d)
    (head : Term rank Γ (d+1) rank) (tail : Walls rank Γ d) :
    head.measure ≤ (Term.box cap (.cons guard head tail)).measure := by
  let order := costs rank
  apply order.magMono
  exact order.trans (order.leAddLeft _ _) (order.trans (order.leAddRight _ _)
    (order.le_of_lt (order.shiftPositive (by decide))))

theorem Term.measure_box_tail (cap : Term rank Γ d rank) (guard : Dimension d)
    (head : Term rank Γ (d+1) rank) (tail : Walls rank Γ d) :
    (Term.box cap tail).measure ≤ (Term.box cap (.cons guard head tail)).measure := by
  let order := costs rank
  apply order.magMono
  exact order.shiftMono (Nat.le_refl _) (order.addMono (order.refl _) (order.leAddRight _ _))

theorem Step.decreases {first next : Term rank Γ d A} (move : Step rank first next) :
    next.measure < first.measure :=
  (costs A).magStrict (move.cost_decreases _)

theorem Term.measure_reindex (term : Term rank Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).measure = term.measure :=
  congrArg (costs A).magnitude (term.cost_reindex sub _)

theorem stronglyNormalizing (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun after before : Term rank Γ d A => Step rank before after) :=
  Subrelation.wf (fun move => Step.decreases move) (measure Term.measure).wf

abbrev Selected (walls : Walls rank Γ d) :=
  {side : Term rank Γ (d+1) rank // Active rank walls side}

/-- Choose the first currently full wall. This is a search strategy
for the nondeterministic relation at the present cube. -/
def Walls.firstActive : (walls : Walls rank Γ d) → Option (Selected walls)
  | .nil => none
  | .cons guard side rest =>
    if openFace : (GeneratedGuard.face guard).check CubeSub.identity = true then
      some ⟨side, .here guard side rest ((GeneratedGuard.check_iff (.face guard) _).mp openFace)⟩
    else rest.firstActive.map (fun selected => ⟨selected.val, .there guard side selected.property⟩)

theorem Active.first_isSome {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) : walls.firstActive.isSome = true := by
  induction active with
  | here guard side rest detected =>
    have active := (GeneratedGuard.check_iff (.face guard) _).mpr detected
    simp [Walls.firstActive, active]
  | there guard side active ih =>
    simp only [Walls.firstActive]
    split <;> simp [ih]

abbrev Reduct (term : Term rank Γ d A) := {result : Term rank Γ d A // Step rank term result}
abbrev WallReduct (walls : Walls rank Γ d) := {result : Walls rank Γ d // WallStep rank walls result}

private def appHead (arg : Term rank Γ d A) :
    (fn : Term rank Γ d (.arrow A B)) → Option (Reduct (.app fn arg))
  | .lam body => some ⟨_, .beta arg body⟩
  | _ => none

mutual
def Term.next : (term : Term rank Γ d A) → Option (Reduct term)
  | .var _ => none
  | .lam body => body.next.map fun move => ⟨.lam move.val, .lam move.property⟩
  | .app fn arg => (appHead arg fn).orElse (fun _ =>
      (fn.next.map fun move => ⟨.app move.val arg, .fn arg move.property⟩).orElse
        (fun _ => arg.next.map fun move => ⟨.app fn move.val, .arg fn move.property⟩))
  | .cut arg body => some ⟨_, .principal arg body⟩
  | .box cap walls =>
    (walls.firstActive.map fun found => ⟨_, .full cap found.property⟩).orElse (fun _ =>
      (cap.next.map fun move => ⟨.box move.val walls, .cap walls move.property⟩).orElse
        (fun _ => walls.next.map fun move => ⟨.box cap move.val, .walls cap move.property⟩))

def Walls.next : (walls : Walls rank Γ d) → Option (WallReduct walls)
  | .nil => none
  | .cons guard side rest =>
    (side.next.map fun move => ⟨.cons guard move.val rest, .head guard rest move.property⟩).orElse
      (fun _ => rest.next.map fun move => ⟨.cons guard side move.val, .tail guard side move.property⟩)
end

mutual
theorem Step.next_isSome : {first next : Term rank Γ d A} → Step rank first next → first.next.isSome = true
  | _, _, .beta _ _ | _, _, .principal _ _ | _, _, .cutArg _ _ | _, _, .cutBody _ _ => rfl
  | _, _, .lam move => by simpa only [Term.next, Option.isSome_map] using Step.next_isSome move
  | _, _, .fn (first := first) operand move => by
    cases find : appHead operand first <;> simp [Term.next, find, Step.next_isSome move]
  | _, _, .arg function (first := first) move => by
    cases find : appHead first function <;> simp [Term.next, find, Step.next_isSome move]
  | _, _, .full bottom active => by simp [Term.next, active.first_isSome]
  | _, _, .cap sides move => by simp [Term.next, Step.next_isSome move]
  | _, _, .walls bottom move => by simp [Term.next, WallStep.next_isSome move]

theorem WallStep.next_isSome : {first next : Walls rank Γ d} →
    WallStep rank first next → first.next.isSome = true
  | _, _, .head _ _ move => by simp [Walls.next, Step.next_isSome move]
  | _, _, .tail _ _ move => by simp [Walls.next, WallStep.next_isSome move]
end

abbrev Steps {Γ : List Ty} {d : Nat} {A : Ty} :
    Term rank Γ d A → Term rank Γ d A → Prop := ReductionPath (Step rank)

structure Normalization (term : Term rank Γ d A) where
  normal : Term rank Γ d A
  path : Steps term normal
  terminal : ∀ more, ¬ Step rank normal more

/-- The priority algorithm is terminating and exhausts every kind of
redex, even though competing active walls can lead to different results. -/
def Term.normalize (term : Term rank Γ d A) : Normalization term :=
  match found : term.next with
  | none => ⟨term, .refl term, by
      intro _ move
      have available := move.next_isSome
      rw [found] at available
      cases available⟩
  | some move =>
    let rest := move.val.normalize
    ⟨rest.normal, .more move.property rest.path, rest.terminal⟩
termination_by term.measure
decreasing_by exact move.property.decreases

theorem Steps.reindex (sub : CubeSub d e) {first next : Term rank Γ d A} (steps : Steps first next) :
    Steps (first.reindex sub) (next.reindex sub) := by
  induction steps with
  | refl _ => exact .refl _
  | more first _ ih => exact .more (first.reindex sub) ih

/-- Pullback retains the selected path as a path in the full relation.
A newly available earlier branch can change the priority readback. -/
theorem Term.pulledNormalization (term : Term rank Γ d A) (sub : CubeSub d e) :
    Steps (term.reindex sub) (term.normalize.normal.reindex sub) :=
  term.normalize.path.reindex sub

namespace ConflictingWalls

private def first : Term .nat [.nat, .nat] d .nat := .var .here
private def second : Term .nat [.nat, .nat] d .nat := .var (.there .here)

def source : Term .nat [.nat, .nat] 1 .nat :=
  .box first (.cons (.literal 0 true) first (.cons .top second .nil))

private def high : CubeSub 1 0 := fun _ => .top

theorem generic_priority : source.normalize.normal = second := by
  rw [Term.normalize]
  change (second (d := 1)).normalize.normal = _
  rw [Term.normalize]
  rfl

theorem restricted_priority : (source.reindex high).normalize.normal = first := by
  rw [Term.normalize]
  change (first (d := 0)).normalize.normal = _
  rw [Term.normalize]
  rfl

theorem priority_changes_under_restriction :
    source.normalize.normal.reindex high ≠ (source.reindex high).normalize.normal := by
  rw [generic_priority, restricted_priority]
  intro equal
  cases equal

theorem conflicting_choices :
    Step .nat (source.reindex high) first ∧ Step .nat (source.reindex high) second := by
  constructor
  · exact .full first (.here .top first (.cons .top second .nil) (by rfl))
  · exact .full first (.there .top first (.here .top second .nil (by rfl)))

private theorem variable_terminal (name : Var Γ A) {result : Term rank Γ d A} :
    Steps (.var name) result → result = .var name := by
  intro path
  cases path with
  | refl _ => rfl
  | more impossible _ => cases impossible

/-- Active guards alone do not impose side agreement. Unrestricted
raw full-wall reduction can select distinct unrelated normal variables. -/
theorem raw_choices_do_not_join : ¬ ∃ result : Term .nat [.nat, .nat] 0 .nat,
    Steps first result ∧ Steps second result := by
  rintro ⟨result, a, b⟩
  have firstRead := variable_terminal .here a
  have secondRead := variable_terminal (.there .here) b
  cases firstRead.symm.trans secondRead

end ConflictingWalls

namespace FunctionalWall

private abbrev functionRank := Ty.arrow .nat .nat

private def immediate : Term functionRank [.nat] d functionRank := .lam (.var .here)
private def delayed : Term functionRank [.nat] d functionRank :=
  .lam (.cut (.var .here) (.var .here))

/-- A box with three whole walls selects its third row, yielding an
actual function which is applied and normalized through a principal cut. -/
def program : Term functionRank [.nat] 0 .nat :=
  .app (.box immediate (.cons .bottom immediate (.cons .bottom immediate (.cons .top delayed .nil))))
    (.var .here)

theorem later_wall_then_function_beta : program.normalize.normal = .var .here := by
  rw [Term.normalize]
  change (Term.app (delayed (d := 0)) (.var .here)).normalize.normal = _
  rw [Term.normalize]
  change (Term.cut (.var .here) (.var .here) : Term functionRank [.nat] 0 .nat).normalize.normal = _
  rw [Term.normalize]
  change (Term.var .here : Term functionRank [.nat] 0 .nat).normalize.normal = _
  rw [Term.normalize]
  rfl

end FunctionalWall

end NatCubical.RankedFiniteWalls
