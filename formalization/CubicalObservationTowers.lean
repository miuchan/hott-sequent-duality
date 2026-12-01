import CubicalObservationTransport

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment ReductionJoin ReductionPath Ty Var)

-- A terminal term retains its actual result family. Each observed Nat
-- weakens the same local telescope before exposing the rest of the tower.
inductive ObservationTower : (Γ : List Ty) → (d : Nat) → LocalContext Γ d → Type
  | return (term : LocalTerm Γ d ctx family) : ObservationTower Γ d ctx
  | bindOf {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
      (index : LocalTerm Γ d ctx (.base .nat)) (tail : ObservationTower (.nat :: Γ) d lifted)
      (extension : ctx.weakenNat = lifted) : ObservationTower Γ d ctx

def ObservationTower.bind (index : LocalTerm Γ d ctx (.base .nat))
    (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat) : ObservationTower Γ d ctx :=
  .bindOf index tail rfl

def ObservationTower.substOrdinary (env : Environment Γ Δ d) :
    ObservationTower Γ d ctx → ObservationTower Δ d (ctx.subst env)
  | .return term => .return (term.substOrdinary env)
  | .bindOf index tail extension =>
    .bindOf (index.substOrdinary env) (tail.substOrdinary env.lift)
      ((ctx.weakenNat_subst env).symm.trans (congrArg (fun c => c.subst env.lift) extension))

def ObservationTower.substLocals {source target : LocalContext Γ d} (replace : LocalAssignment source target) :
    ObservationTower Γ d source → ObservationTower Γ d target
  | .return term => .return (term.substLocals replace)
  | .bindOf index tail extension => .bind (index.substLocals replace) (tail.substLocals (replace.lift extension))

def ObservationTower.castContext {ctx next : LocalContext Γ d} (same : ctx = next)
    (tower : ObservationTower Γ d ctx) : ObservationTower Γ d next :=
  same ▸ tower

/-- Resolve a visible ordinary index into every remaining observation and
    the result term, transporting the weakened local telescope back. -/
def ObservationTower.headCut {ctx : LocalContext Γ d} (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat)
    (index : NatIndex Γ d) : ObservationTower Γ d ctx :=
  (tail.substOrdinary (Environment.single index)).castContext (ctx.weakenNat_instantiate index)

inductive ObservationTowerStep : {Γ : List Ty} → {d : Nat} → {ctx : LocalContext Γ d} →
    ObservationTower Γ d ctx → ObservationTower Γ d ctx → Prop
  | returned {left right : LocalTerm Γ d ctx family} (move : LocalContextStep left right) :
      ObservationTowerStep (.return left) (.return right)
  | index {ctx : LocalContext Γ d} {left right : LocalTerm Γ d ctx (.base .nat)}
      (move : LocalContextStep left right) (tail : ObservationTower (.nat :: Γ) d lifted)
      (extension : ctx.weakenNat = lifted) :
      ObservationTowerStep (.bindOf left tail extension) (.bindOf right tail extension)
  | tail {ctx : LocalContext Γ d} (index : LocalTerm Γ d ctx (.base .nat))
      {left right : ObservationTower (.nat :: Γ) d lifted} (move : ObservationTowerStep left right)
      (extension : ctx.weakenNat = lifted) :
      ObservationTowerStep (.bindOf index left extension) (.bindOf index right extension)
  | resolve {ctx : LocalContext Γ d} (index : NatIndex Γ d) (tail : ObservationTower (.nat :: Γ) d lifted)
      (extension : ctx.weakenNat = lifted) :
      ObservationTowerStep (.bindOf (.inherited (.base index)) tail extension)
        ((tail.castContext extension.symm).headCut index)

abbrev ObservationTowerSteps {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} :=
  ReductionPath (ObservationTowerStep : ObservationTower Γ d ctx → ObservationTower Γ d ctx → Prop)

def ObservationTower.binderCount : ObservationTower Γ d ctx → Nat
  | .return _ => 0
  | .bindOf _ tail _ => tail.binderCount + 1

def ObservationTower.localCost : ObservationTower Γ d ctx → Nat
  | .return term => term.contextMeasure
  | .bindOf index tail _ => index.contextMeasure + tail.localCost

def ObservationTower.measure (tower : ObservationTower Γ d ctx) : Nat × Nat :=
  (tower.binderCount, tower.localCost)

private theorem ObservationTower.binderCount_castContext {ctx next : LocalContext Γ d}
    (tower : ObservationTower Γ d ctx) (same : ctx = next) :
    (tower.castContext same).binderCount = tower.binderCount := by
  cases same
  rfl

private theorem ObservationTower.binderCount_substOrdinary (tower : ObservationTower Γ d ctx)
    (env : Environment Γ Δ d) : (tower.substOrdinary env).binderCount = tower.binderCount := by
  induction tower generalizing Δ with
  | «return» _ => rfl
  | bindOf index tail extension ih => simp only [substOrdinary, binderCount, ih env.lift]

theorem ObservationTowerStep.measure_decreases {left right : ObservationTower Γ d ctx}
    (step : ObservationTowerStep left right) : Prod.Lex Nat.lt Nat.lt right.measure left.measure := by
  induction step with
  | returned move => exact .right _ move.measure_decreases
  | index move tail extension => exact .right _ (Nat.add_lt_add_right move.measure_decreases _)
  | tail index move extension ih =>
    rcases Prod.lex_def.mp ih with smaller | ⟨same, cheaper⟩
    · exact .left _ _ (Nat.succ_lt_succ smaller)
    · exact Prod.lex_def.mpr (.inr ⟨congrArg (fun n : Nat => n + 1) same, Nat.add_lt_add_left cheaper _⟩)
  | resolve index tail extension =>
    apply Prod.Lex.left
    change ((tail.castContext extension.symm).headCut index).binderCount < tail.binderCount + 1
    unfold ObservationTower.headCut
    erw [ObservationTower.binderCount_castContext, ObservationTower.binderCount_substOrdinary,
      ObservationTower.binderCount_castContext]
    exact Nat.lt_succ_self _

theorem observationTowerStep_wellFounded (ctx : LocalContext Γ d) :
    WellFounded (fun next current : ObservationTower Γ d ctx => ObservationTowerStep current next) :=
  Subrelation.wf (fun step => step.measure_decreases)
    (InvImage.wf ObservationTower.measure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

abbrev ObservationTowerReduct (tower : ObservationTower Γ d ctx) :=
  { next : ObservationTower Γ d ctx // ObservationTowerStep tower next }

private def nextResolution {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    (index : LocalTerm Γ d ctx (.base .nat)) (tail : ObservationTower (.nat :: Γ) d lifted)
    (extension : ctx.weakenNat = lifted) :
    Option (ObservationTowerReduct (.bindOf index tail extension)) :=
  match found : ordinaryIndex index with
  | none => none
  | some n =>
    some ⟨(tail.castContext extension.symm).headCut n,
      (ordinaryIndex_sound found).symm ▸ ObservationTowerStep.resolve n tail extension⟩

/-- Search for a checked contraction at a visible observation, in an
    observed term, in the tail, or in the final dependent term. -/
def nextObservationTowerStep : (tower : ObservationTower Γ d ctx) → Option (ObservationTowerReduct tower)
  | .return term =>
    (nextLocalContextStep term).map fun move => ⟨.return move.val, .returned move.property⟩
  | .bindOf index tail extension => (nextResolution index tail extension).orElse fun _ =>
    ((nextLocalContextStep index).map fun move =>
      ⟨.bindOf move.val tail extension, .index move.property tail extension⟩).orElse fun _ =>
        (nextObservationTowerStep tail).map fun move =>
          ⟨.bindOf index move.val extension, .tail index move.property extension⟩

private theorem hasFirst {α : Type u} {first : Option α} (next : Unit → Option α)
    (found : first.isSome = true) : (first.orElse next).isSome = true := by
  cases first <;> simp_all [Option.orElse]

private theorem hasFallback {α : Type u} (first : Option α) {next : Unit → Option α}
    (found : (next ()).isSome = true) : (first.orElse next).isSome = true := by
  cases first <;> simp_all [Option.orElse]

theorem nextObservationTowerStep_isSome {left right : ObservationTower Γ d ctx}
    (step : ObservationTowerStep left right) : (nextObservationTowerStep left).isSome = true := by
  induction step with
  | returned move =>
    simpa only [nextObservationTowerStep, Option.isSome_map] using nextLocalContextStep_isSome move
  | index move tail extension =>
    rw [nextObservationTowerStep]
    apply hasFallback
    apply hasFirst
    simpa only [Option.isSome_map] using nextLocalContextStep_isSome move
  | tail index move extension ih =>
    rw [nextObservationTowerStep]
    apply hasFallback
    apply hasFallback
    simpa only [Option.isSome_map] using ih
  | resolve index tail extension => rfl

theorem nextObservationTowerStep_none_iff (tower : ObservationTower Γ d ctx) :
    nextObservationTowerStep tower = none ↔ ∀ next, ¬ ObservationTowerStep tower next := by
  constructor
  · intro notFound next move
    simpa [notFound] using nextObservationTowerStep_isSome move
  · intro normal
    cases found : nextObservationTowerStep tower with
    | none => rfl
    | some move => exact (normal _ move.property).elim

structure ObservationTowerNormalization (tower : ObservationTower Γ d ctx) where
  result : ObservationTower Γ d ctx
  reached : ObservationTowerSteps tower result
  normal : ∀ next, ¬ ObservationTowerStep result next

/-- Compute a reachable normal tower and return the reduction certificate. -/
def normalizeObservationTower (tower : ObservationTower Γ d ctx) : ObservationTowerNormalization tower :=
  match found : nextObservationTowerStep tower with
  | none => ⟨tower, .refl tower, (nextObservationTowerStep_none_iff tower).mp found⟩
  | some move =>
    let rest := normalizeObservationTower move.val
    ⟨rest.result, .more move.property rest.reached, rest.normal⟩
termination_by tower.measure
decreasing_by exact move.property.measure_decreases

theorem ObservationTower.return_heq {ctx next : LocalContext Γ d} {family other : Family Γ d}
    {left : LocalTerm Γ d ctx family} {right : LocalTerm Γ d next other}
    (contexts : ctx = next) (families : family = other) (terms : HEq left right) :
    HEq (ObservationTower.return left) (ObservationTower.return right) := by
  cases contexts
  cases families
  cases terms
  rfl

theorem ObservationTower.bindOf_heq {ctx next : LocalContext Γ d} {a b : LocalContext (.nat :: Γ) d}
    {first : LocalTerm Γ d ctx (.base .nat)} {second : LocalTerm Γ d next (.base .nat)}
    {left : ObservationTower (.nat :: Γ) d a} {right : ObservationTower (.nat :: Γ) d b}
    {firstExtension : ctx.weakenNat = a} {secondExtension : next.weakenNat = b}
    (contexts : ctx = next) (lifted : a = b) (indices : HEq first second) (tails : HEq left right) :
    HEq (ObservationTower.bindOf first left firstExtension) (ObservationTower.bindOf second right secondExtension) := by
  cases contexts
  cases lifted
  cases indices
  cases tails
  rfl

private theorem towerLift_comp (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (fun {type} (name : Var (.nat :: Γ) type) => (first.lift name).subst next.lift) =
      (Environment.lift (fun {_} name => (first name).subst next) :
        Environment (.nat :: Γ) (.nat :: Θ) d) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (first old).subst_weaken next

theorem ObservationTower.substOrdinary_comp (tower : ObservationTower Γ d ctx)
    (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    HEq ((tower.substOrdinary first).substOrdinary next)
      (tower.substOrdinary (fun {_} name => (first name).subst next)) := by
  induction tower generalizing Δ Θ with
  | «return» term =>
    exact ObservationTower.return_heq (LocalContext.subst_comp _ first next) (Family.subst_comp _ first next)
      (term.substOrdinary_comp first next)
  | bindOf index tail extension ih =>
    simp only [ObservationTower.substOrdinary]
    apply ObservationTower.bindOf_heq (LocalContext.subst_comp _ first next)
    · rw [LocalContext.subst_comp, towerLift_comp]
    · exact index.substOrdinary_comp first next
    · rw [← towerLift_comp first next]
      exact ih first.lift next.lift

theorem ObservationTower.castContext_heq {ctx next : LocalContext Γ d}
    (tower : ObservationTower Γ d ctx) (same : ctx = next) : HEq (tower.castContext same) tower := by
  cases same
  rfl

theorem ObservationTower.substOrdinary_castContext {ctx next : LocalContext Γ d}
    (tower : ObservationTower Γ d ctx) (same : ctx = next) (env : Environment Γ Δ d) :
    (tower.castContext same).substOrdinary env =
      (tower.substOrdinary env).castContext (congrArg (fun c => c.subst env) same) := by
  cases same
  rfl

private theorem towerSingle_comp (index : NatIndex Γ d) (env : Environment Γ Δ d) :
    (fun {type} (name : Var (.nat :: Γ) type) => ((Environment.single index) name).subst env) =
      (fun {type} (name : Var (.nat :: Γ) type) =>
        (env.lift name).subst (Environment.single (index.subst env))) := by
  funext type name
  exact SimpleFunctions.beta_subst (.var name) index env

/-- Substitution through an observed index commutes with the dependent
    cut through every later member of the tower. -/
theorem ObservationTower.headCut_substOrdinary {ctx : LocalContext Γ d}
    (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat) (index : NatIndex Γ d)
    (env : Environment Γ Δ d) :
    (tail.headCut index).substOrdinary env =
      ((tail.substOrdinary env.lift).castContext (ctx.weakenNat_subst env)).headCut (index.subst env) := by
  apply eq_of_heq
  unfold ObservationTower.headCut
  erw [ObservationTower.substOrdinary_castContext, ObservationTower.substOrdinary_castContext]
  refine (ObservationTower.castContext_heq _ _).trans ?_
  refine (tail.substOrdinary_comp (Environment.single index) env).trans ?_
  rw [towerSingle_comp index env]
  refine (tail.substOrdinary_comp env.lift (Environment.single (index.subst env))).symm.trans ?_
  exact ((ObservationTower.castContext_heq _ _).trans (ObservationTower.castContext_heq _ _)).symm

theorem ObservationTowerStep.castContext {left right : ObservationTower Γ d ctx}
    (step : ObservationTowerStep left right) (same : ctx = next) :
    ObservationTowerStep (left.castContext same) (right.castContext same) := by
  cases same
  exact step

theorem ObservationTowerStep.substOrdinary {left right : ObservationTower Γ d ctx}
    (step : ObservationTowerStep left right) (env : Environment Γ Δ d) :
    ObservationTowerStep (left.substOrdinary env) (right.substOrdinary env) := by
  induction step generalizing Δ with
  | returned move => exact .returned (move.substOrdinary env)
  | index move tail extension => exact .index (move.substOrdinary env) _ _
  | tail index move extension ih => exact .tail _ (ih env.lift) _
  | resolve index tail extension =>
    cases extension
    change ObservationTowerStep _ ((tail.headCut index).substOrdinary env)
    rw [tail.headCut_substOrdinary index env]
    exact .resolve _ _ _

theorem ObservationTowerStep.headCut {ctx : LocalContext Γ d}
    {left right : ObservationTower (.nat :: Γ) d ctx.weakenNat}
    (step : ObservationTowerStep left right) (index : NatIndex Γ d) :
    ObservationTowerStep (left.headCut index) (right.headCut index) :=
  (step.substOrdinary (Environment.single index)).castContext (ctx.weakenNat_instantiate index)

abbrev ObservationTowerJoin {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} :=
  ReductionJoin (ObservationTowerStep : ObservationTower Γ d ctx → ObservationTower Γ d ctx → Prop)

private def TowerMoves : ObservationTower Γ d ctx → ObservationTower Γ d ctx → Prop
  | .return term, right => ∃ next, LocalContextStep term next ∧ right = .return next
  | .bindOf index tail extension, right =>
    (∃ next, LocalContextStep index next ∧ right = .bindOf next tail extension) ∨
      (∃ next, ObservationTowerStep tail next ∧ right = .bindOf index next extension) ∨
      (∃ observed, index = .inherited (.base observed) ∧
        right = (tail.castContext extension.symm).headCut observed)

private theorem ObservationTowerStep.view {left right : ObservationTower Γ d ctx}
    (step : ObservationTowerStep left right) : TowerMoves left right := by
  cases step with
  | returned move => exact ⟨_, move, rfl⟩
  | index move _ _ => exact .inl ⟨_, move, rfl⟩
  | tail _ move _ => exact .inr (.inl ⟨_, move, rfl⟩)
  | resolve index _ _ => exact .inr (.inr ⟨index, rfl, rfl⟩)

private theorem visibleIndex_normal (index : NatIndex Γ d)
    (next : LocalTerm Γ d ctx (.base .nat)) : ¬ LocalContextStep (.inherited (.base index)) next :=
  (nextLocalContextStep_none_iff _).mp rfl next

/-- Reduction in an unresolved tail joins resolution by transporting the
    tail step through the actual index cut. -/
theorem ObservationTowerStep.local_peak {source left right : ObservationTower Γ d ctx}
    (first : ObservationTowerStep source left) (second : ObservationTowerStep source right) :
    ObservationTowerJoin left right := by
  induction first with
  | returned first =>
    obtain ⟨_, other, rfl⟩ := second.view
    exact (localContextSteps_confluent (.single first) (.single other)).map
      ObservationTower.return ObservationTowerStep.returned
  | index first tail extension =>
    rcases second.view with ⟨_, other, rfl⟩ | ⟨_, other, rfl⟩ | ⟨observed, visible, rfl⟩
    · exact (localContextSteps_confluent (.single first) (.single other)).map
        (fun index => ObservationTower.bindOf index tail extension)
        (fun move => ObservationTowerStep.index move tail extension)
    · exact ⟨_, .single (.tail _ other extension), .single (.index first _ extension)⟩
    · exact (visibleIndex_normal observed _ (visible ▸ first)).elim
  | tail index first extension ih =>
    rcases second.view with ⟨_, other, rfl⟩ | ⟨_, other, rfl⟩ | ⟨observed, visible, rfl⟩
    · exact ⟨_, .single (.index other _ extension), .single (.tail _ first extension)⟩
    · exact (ih other).map (fun tail => ObservationTower.bindOf index tail extension)
        (fun move => ObservationTowerStep.tail index move extension)
    · cases visible
      exact ⟨_, .single (.resolve observed _ extension),
        .single ((first.castContext extension.symm).headCut observed)⟩
  | resolve index tail extension =>
    rcases second.view with ⟨_, other, rfl⟩ | ⟨_, other, rfl⟩ | ⟨observed, visible, rfl⟩
    · exact (visibleIndex_normal index _ other).elim
    · exact ⟨_, .single ((other.castContext extension.symm).headCut index), .single (.resolve index _ extension)⟩
    · have same : index = observed := Option.some.inj (congrArg ordinaryIndex visible)
      subst observed
      exact ReductionJoin.refl _ _

theorem observationTowerSteps_confluent {source left right : ObservationTower Γ d ctx}
    (first : ObservationTowerSteps source left) (second : ObservationTowerSteps source right) :
    ObservationTowerJoin left right :=
  ReductionPath.newman (observationTowerStep_wellFounded ctx) ObservationTowerStep.local_peak first second

theorem normalizeObservationTower_unique {source result : ObservationTower Γ d ctx}
    (reached : ObservationTowerSteps source result) (normal : ∀ next, ¬ ObservationTowerStep result next) :
    (normalizeObservationTower source).result = result := by
  let computed := normalizeObservationTower source
  obtain ⟨joined, fromComputed, fromResult⟩ := observationTowerSteps_confluent computed.reached reached
  exact (fromComputed.eq_of_normal computed.normal).trans (fromResult.eq_of_normal normal).symm

theorem observationTowerSteps_normalForms_eq {left right : ObservationTower Γ d ctx}
    (path : ObservationTowerSteps left right) :
    (normalizeObservationTower left).result = (normalizeObservationTower right).result :=
  normalizeObservationTower_unique (path.trans (normalizeObservationTower right).reached)
    (normalizeObservationTower right).normal

theorem observationTowerSteps_substOrdinary {left right : ObservationTower Γ d ctx}
    (path : ObservationTowerSteps left right) (env : Environment Γ Δ d) :
    ObservationTowerSteps (left.substOrdinary env) (right.substOrdinary env) :=
  path.lift (fun tower => tower.substOrdinary env) (fun move => .single (move.substOrdinary env))

theorem normalizeObservationTower_substOrdinary (tower : ObservationTower Γ d ctx)
    (env : Environment Γ Δ d) :
    (normalizeObservationTower (tower.substOrdinary env)).result =
      (normalizeObservationTower ((normalizeObservationTower tower).result.substOrdinary env)).result :=
  observationTowerSteps_normalForms_eq (observationTowerSteps_substOrdinary (normalizeObservationTower tower).reached env)

namespace Examples

private def twoIndices : ObservationTower [] 0 [] :=
  .bind (.inherited (.base natZero))
    (.bind (.inherited (.base (natSucc (.var .here))))
      (.return (.replicate (.var .here) (.inherited (.base (.var (.there .here)))))))

private def returnsSingleton : ObservationTower Γ d ctx → Bool
  | .return (.cons (.inherited (.base _)) (.inherited (.nilOf _ _))) => true
  | _ => false

#guard returnsSingleton (normalizeObservationTower twoIndices).result

private def openVectorContext : LocalContext [.nat] 0 :=
  [.vec (natSucc (.var .here))]

private def neutralThenVisible : ObservationTower [.nat] 0 openVectorContext :=
  .bind (.head (.var .here))
    (.bind (.inherited (.base (natSucc (.var .here))))
      (.return (.replicate (.var .here) (.inherited (.base natZero)))))

private def retainsOnlyOuterObservation : ObservationTower Γ d ctx → Bool
  | .bindOf (.head (.var _)) (.return (.cons _ _)) _ => true
  | _ => false

#guard retainsOnlyOuterObservation (normalizeObservationTower neutralThenVisible).result

end Examples

end NatCubical.DependentVectors
