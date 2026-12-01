import CubicalLocalConfluence

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment OpenNativeCode SymbolicValuation Ty)

/-- Each local variable receives an actual value in its interpreted family.
    The family can depend on the ordinary Nat variables of the telescope. -/
abbrev LocalValuation (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (ctx : LocalContext Γ d) :=
  ∀ {type : Family Γ d}, LocalVar ctx type → type.eval numbers ordinary

def LocalValuation.castContext {ctx next : LocalContext Γ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Γ} (values : LocalValuation numbers ordinary ctx) (same : ctx = next) :
    LocalValuation numbers ordinary next := same ▸ values

private theorem LocalValuation.castContext_roundtrip {ctx next : LocalContext Γ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Γ} (values : LocalValuation numbers ordinary ctx) (same : ctx = next) :
    (fun {type : Family Γ d} (name : LocalVar ctx type) =>
      LocalValuation.castContext (LocalValuation.castContext values same) same.symm name) = @values := by
  cases same
  rfl

theorem Family.eval_weakenNat (family : Family Γ d) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (argument : OpenNativeCode v d) :
    family.weakenNat.eval numbers (ordinary.extend (A := .nat) argument) = family.eval numbers ordinary := by
  unfold Family.weakenNat
  rw [Family.eval_subst]
  rfl

def LocalValuation.weaken {ctx : LocalContext Γ d} {numbers : Fin v → Nat} {ordinary : SymbolicValuation v d Γ}
    (values : LocalValuation numbers ordinary ctx) (argument : OpenNativeCode v d) :
    LocalValuation numbers (ordinary.extend (A := .nat) argument) ctx.weakenNat := fun {_} name =>
  let ⟨type, position, same⟩ := LocalVar.unmap Family.weakenNat ctx name
  cast ((type.eval_weakenNat numbers ordinary argument).symm.trans
    (congrArg (Family.eval numbers (ordinary.extend (A := .nat) argument)) same)) (values position)

theorem LocalValuation.weaken_map {ctx : LocalContext Γ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Γ} (values : LocalValuation numbers ordinary ctx)
    (argument : OpenNativeCode v d) (name : LocalVar ctx type) :
    HEq ((values.weaken argument) (name.map Family.weakenNat)) (values name) := by
  let interpret (data : Σ family : Family Γ d,
      { _position : LocalVar ctx family // family.weakenNat = type.weakenNat }) :=
    cast ((data.1.eval_weakenNat numbers ordinary argument).symm.trans
      (congrArg (Family.eval numbers (ordinary.extend (A := .nat) argument)) data.2.property)) (values data.2.val)
  have same := congrArg interpret (LocalVar.unmap_map Family.weakenNat name)
  exact (heq_of_eq same).trans (cast_heq _ _)

def LocalTerm.eval (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) : LocalTerm Γ d ctx type → type.eval numbers ordinary
  | .inherited value => value.eval numbers ordinary
  | .var name => locals name
  | .cons h t => Fin.cases (h.eval numbers ordinary locals) (t.eval numbers ordinary locals)
  | .head (length := length) value => value.eval numbers ordinary locals
      (Fin.cast (indexValue_succ numbers ordinary length).symm 0)
  | .tail value => fun i => value.eval numbers ordinary locals i.succ
  | .replicate _ value => fun _ => value.eval numbers ordinary locals
  | .lamOf body extension => fun argument =>
      body.eval numbers (ordinary.extend (A := .nat) argument)
        (LocalValuation.castContext (LocalValuation.weaken locals argument) extension)
  | .appOf (body := body) function index cut =>
      cast ((body.eval_instantiate index numbers ordinary).symm.trans
        (congrArg (Family.eval numbers ordinary) cut)) (function.eval numbers ordinary locals (index.evalSymbolic ordinary))

theorem LocalTerm.eval_castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d ctx type) (same : ctx = next) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    (term.castContext same).eval numbers ordinary (locals.castContext same) = term.eval numbers ordinary locals := by
  cases same
  rfl

theorem LocalTerm.eval_castFamily {ctx : LocalContext Γ d} {a b : Family Γ d}
    (term : LocalTerm Γ d ctx a) (same : a = b) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    HEq ((term.castFamily same).eval numbers ordinary locals) (term.eval numbers ordinary locals) := by
  cases same
  rfl

theorem LocalTerm.eval_app {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (function : LocalTerm Γ d ctx (.piNat body)) (index : NatIndex Γ d) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    HEq ((function.app index).eval numbers ordinary locals)
      (function.eval numbers ordinary locals (index.evalSymbolic ordinary)) := cast_heq _ _

private theorem unmap_position (f : Family Γ d → Family Δ e) (ctx : LocalContext Γ d)
    {type : Family Δ e} (name : LocalVar (ctx.map f) type) :
    (LocalVar.unmap f ctx name).2.val.position = name.position := by
  induction ctx with
  | nil => cases name
  | cons first rest ih =>
    cases name with
    | here => rfl
    | there old => exact congrArg Nat.succ (ih old)

theorem exists_mapped_var (f : Family Γ d → Family Δ e) (ctx : LocalContext Γ d)
    {type : Family Δ e} (name : LocalVar (ctx.map f) type) :
    ∃ oldType, ∃ old : LocalVar ctx oldType, f oldType = type ∧ HEq (old.map f) name := by
  let data := LocalVar.unmap f ctx name
  refine ⟨data.1, data.2.val, data.2.property, ?_⟩
  apply LocalVar.heq_of_position rfl data.2.property
  rw [LocalVar.map_position]
  exact unmap_position f ctx name

def LocalValuation.pullOrdinary (ctx : LocalContext Γ d) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    LocalValuation numbers (valueEnv env ordinary) ctx := fun {type} name =>
  cast (type.eval_subst env numbers ordinary) (locals (name.map (Family.subst env)))

private theorem pullOrdinary_at {ctx : LocalContext Γ d} {env : Environment Γ Δ d}
    {numbers : Fin v → Nat} {ordinary : SymbolicValuation v d Δ}
    (locals : LocalValuation numbers ordinary (ctx.subst env)) (name : LocalVar ctx type) :
    HEq ((LocalValuation.pullOrdinary ctx env numbers ordinary locals) name)
      (locals (name.map (Family.subst env))) := cast_heq _ _

theorem castContext_at {ctx next : LocalContext Γ d} {a b : Family Γ d}
    {numbers : Fin v → Nat} {ordinary : SymbolicValuation v d Γ} (values : LocalValuation numbers ordinary ctx)
    (same : ctx = next) (equal : a = b) {before : LocalVar ctx a} {after : LocalVar next b}
    (positions : HEq before after) : HEq ((LocalValuation.castContext values same) after) (values before) := by
  cases same
  cases equal
  cases positions
  rfl

private theorem valuations_heq {ctx : LocalContext Γ d} {numbers : Fin v → Nat}
    {a b : SymbolicValuation v d Γ} (same : @a = @b)
    {first : LocalValuation numbers a ctx} {next : LocalValuation numbers b ctx}
    (pointwise : ∀ {type} (name : LocalVar ctx type), HEq (first name) (next name)) : HEq @first @next := by
  cases same
  exact heq_of_eq (funext fun type => funext fun name => eq_of_heq (pointwise name))

theorem pullOrdinary_weaken (ctx : LocalContext Γ d) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) (argument : OpenNativeCode v d) :
    HEq (fun {type : Family (.nat :: Γ) d} (name : LocalVar ctx.weakenNat type) =>
        LocalValuation.pullOrdinary ctx.weakenNat env.lift numbers (ordinary.extend (A := .nat) argument)
          (LocalValuation.castContext (LocalValuation.weaken locals argument) (ctx.weakenNat_subst env).symm) name)
      (fun {type : Family (.nat :: Γ) d} (name : LocalVar ctx.weakenNat type) =>
        LocalValuation.weaken (LocalValuation.pullOrdinary ctx env numbers ordinary locals) argument name) := by
  apply valuations_heq (SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env argument)
  intro type name
  obtain ⟨olderType, old, typeEq, positionEq⟩ := exists_mapped_var Family.weakenNat ctx name
  subst type
  have known : old.map Family.weakenNat = name := eq_of_heq positionEq
  subst name
  let oldContext := (ctx.subst env).weakenNat
  let newContext := ctx.weakenNat.subst env.lift
  let contextEq : oldContext = newContext := (ctx.weakenNat_subst env).symm
  let typeEq : (olderType.subst env).weakenNat = olderType.weakenNat.subst env.lift := (olderType.weakenNat_subst env).symm
  let before := (old.map (Family.subst env)).map Family.weakenNat
  let after := (old.map Family.weakenNat).map (Family.subst env.lift)
  have positionsAgree := LocalVar.heq_of_position contextEq typeEq (left := before) (right := after) (by
    simp only [before, after, LocalVar.map_position])
  let under : LocalValuation numbers (ordinary.extend (A := .nat) argument) oldContext :=
    LocalValuation.weaken locals argument
  let reindexed : LocalValuation numbers (ordinary.extend (A := .nat) argument) newContext :=
    LocalValuation.castContext under contextEq
  exact (pullOrdinary_at (env := env.lift) reindexed (old.map Family.weakenNat)).trans
    ((castContext_at under contextEq typeEq positionsAgree).trans
      ((LocalValuation.weaken_map locals argument (old.map (Family.subst env))).trans
        ((pullOrdinary_at locals old).symm.trans
          (LocalValuation.weaken_map (LocalValuation.pullOrdinary ctx env numbers ordinary locals) argument old).symm)))

private theorem eval_with_locals_heq (term : LocalTerm Γ d ctx type) {numbers : Fin v → Nat}
    {a b : SymbolicValuation v d Γ} {left : LocalValuation numbers a ctx} {right : LocalValuation numbers b ctx}
    (sameBase : @a = @b) (sameLocals : HEq @left @right) :
    HEq (term.eval numbers a left) (term.eval numbers b right) := by
  cases sameBase
  cases sameLocals
  rfl

theorem LocalTerm.eval_substOrdinary (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    HEq ((term.substOrdinary env).eval numbers ordinary locals)
      (term.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals)) := by
  induction term generalizing Δ with
  | inherited term => exact term.eval_subst env numbers ordinary
  | var name => exact (pullOrdinary_at (env := env) locals name).symm
  | cons first rest firstIH restIH =>
    exact finCons_heq (indexValue_subst _ env numbers ordinary)
      (eq_of_heq (firstIH env ordinary locals)) (restIH env ordinary locals)
  | head value ih =>
    exact heq_of_eq (finHead_eq (indexValue_subst _ env numbers ordinary) (ih env ordinary locals))
  | tail value ih =>
    exact finTail_heq (indexValue_subst _ env numbers ordinary) (ih env ordinary locals)
  | replicate length value ih =>
    exact finConst_heq (indexValue_subst length env numbers ordinary) (eq_of_heq (ih env ordinary locals))
  | lamOf body extension ih =>
    rename_i context _ bodyType
    cases extension
    apply function_heq (evalLift_eq bodyType env numbers ordinary)
    intro argument
    let lifted : LocalValuation numbers (ordinary.extend (A := .nat) argument)
        (context.weakenNat.subst env.lift) :=
      LocalValuation.castContext (LocalValuation.weaken locals argument) (context.weakenNat_subst env).symm
    exact (ih env.lift (ordinary.extend (A := .nat) argument) lifted).trans
      (eval_with_locals_heq body
        (SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env argument)
        (pullOrdinary_weaken context env numbers ordinary locals argument))
  | appOf fn index cut ih =>
    rename_i _ _ _ bodyType result
    exact (cast_heq _ _).trans ((application_heq (evalLift_eq bodyType env numbers ordinary)
      (ih env ordinary locals) (index.evalSymbolic_subst env ordinary)).trans (cast_heq _ _).symm)

theorem pullOrdinary_single (ctx : LocalContext Γ d) (index : NatIndex Γ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    HEq (fun {type : Family (.nat :: Γ) d} (name : LocalVar ctx.weakenNat type) =>
        LocalValuation.pullOrdinary ctx.weakenNat (Environment.single index) numbers ordinary
          (LocalValuation.castContext locals (ctx.weakenNat_instantiate index).symm) name)
      (fun {type : Family (.nat :: Γ) d} (name : LocalVar ctx.weakenNat type) =>
        LocalValuation.weaken locals (index.evalSymbolic ordinary) name) := by
  apply valuations_heq (valueEnv_single index ordinary)
  intro type name
  obtain ⟨olderType, old, typeEq, positionEq⟩ := exists_mapped_var Family.weakenNat ctx name
  subst type
  have known : old.map Family.weakenNat = name := eq_of_heq positionEq
  subst name
  let movedContext := ctx.weakenNat.subst (Environment.single index)
  let contextEq : ctx = movedContext := (ctx.weakenNat_instantiate index).symm
  let typeEq' : olderType = olderType.weakenNat.subst (Environment.single index) :=
    (olderType.weakenNat_instantiate index).symm
  let after := (old.map Family.weakenNat).map (Family.subst (Environment.single index))
  have positionsAgree := LocalVar.heq_of_position contextEq typeEq' (left := old) (right := after) (by
    simp only [after, LocalVar.map_position])
  let adjusted : LocalValuation numbers ordinary movedContext := LocalValuation.castContext locals contextEq
  exact (pullOrdinary_at (env := Environment.single index) adjusted (old.map Family.weakenNat)).trans
    ((castContext_at locals contextEq typeEq' positionsAgree).trans
      (LocalValuation.weaken_map locals (index.evalSymbolic ordinary) old).symm)

theorem LocalTerm.eval_headCut {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (term : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    HEq ((term.headCut index).eval numbers ordinary locals)
      (term.eval numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary))
        (LocalValuation.weaken locals (index.evalSymbolic ordinary))) := by
  let moving : LocalValuation numbers ordinary (ctx.weakenNat.subst (Environment.single index)) :=
    LocalValuation.castContext locals (ctx.weakenNat_instantiate index).symm
  have evaluateMoved := (term.substOrdinary (Environment.single index)).eval_castContext
    (ctx.weakenNat_instantiate index) numbers ordinary moving
  have restore : (fun {type : Family Γ d} (name : LocalVar ctx type) =>
      (LocalValuation.castContext moving (ctx.weakenNat_instantiate index)) name) = @locals := by
    exact LocalValuation.castContext_roundtrip locals (ctx.weakenNat_instantiate index).symm
  rw [restore] at evaluateMoved
  exact (heq_of_eq evaluateMoved).trans ((term.eval_substOrdinary (Environment.single index) numbers ordinary moving).trans
    (eval_with_locals_heq term (valueEnv_single index ordinary) (pullOrdinary_single ctx index numbers ordinary locals)))

/-- Evaluation respects all the contextual reductions, including a head
    cut in a context with actual dependent hypotheses. -/
theorem LocalContextStep.eval_eq {ctx : LocalContext Γ d} {type : Family Γ d}
    {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    left.eval numbers ordinary locals = right.eval numbers ordinary locals := by
  induction step with
  | beta body extension index cut =>
    cases extension
    cases cut
    apply eq_of_heq
    exact (cast_heq _ _).trans ((body.eval_headCut index numbers ordinary locals).symm.trans
      (LocalTerm.eval_castFamily _ rfl numbers ordinary locals).symm)
  | replicateZero length guard value =>
    funext i
    have imposs : Fin 0 := Fin.cast
      ((congrArg (indexValue numbers ordinary) guard).symm.trans (indexValue_zero numbers ordinary)) i
    exact Fin.elim0 imposs
  | replicateSucc length value =>
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  | headCons first rest => rfl
  | tailCons first rest => rfl
  | inherited move => exact move.eval_eq numbers ordinary
  | lamOf extension _ ih =>
    funext argument
    exact ih (ordinary.extend (A := .nat) argument)
      (LocalValuation.castContext (LocalValuation.weaken locals argument) extension)
  | appOf argument cut _ ih => simp only [LocalTerm.eval, ih ordinary locals] <;> rfl
  | replicate length _ ih => simp only [LocalTerm.eval, ih ordinary locals]; rfl
  | consHead rest _ ih => simp only [LocalTerm.eval, ih ordinary locals]; rfl
  | consTail first _ ih => simp only [LocalTerm.eval, ih ordinary locals]; rfl
  | head _ ih => simp only [LocalTerm.eval, ih ordinary locals]; rfl
  | tail _ ih => simp only [LocalTerm.eval, ih ordinary locals]; rfl

theorem localContextSteps_eval_eq {ctx : LocalContext Γ d} {type : Family Γ d}
    {left right : LocalTerm Γ d ctx type} (path : LocalContextSteps left right)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    left.eval numbers ordinary locals = right.eval numbers ordinary locals := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (move.eval_eq numbers ordinary locals).trans ih

def LocalValuation.forAssignment {source target : LocalContext Γ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Γ} (replace : LocalAssignment source target)
    (locals : LocalValuation numbers ordinary target) : LocalValuation numbers ordinary source :=
  fun {_} name => (replace name).eval numbers ordinary locals

private theorem eval_weaken {ctx : LocalContext Γ d} {type : Family Γ d} (term : LocalTerm Γ d ctx type)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) (arg : OpenNativeCode v d) :
    HEq ((term.substOrdinary natWeakening).eval numbers (ordinary.extend (A := .nat) arg) (LocalValuation.weaken locals arg))
      (term.eval numbers ordinary locals) := by
  have roundtrip := valuations_heq (a := valueEnv natWeakening (ordinary.extend (A := .nat) arg)) (b := ordinary) (ctx := ctx)
    (first := LocalValuation.pullOrdinary ctx natWeakening numbers (ordinary.extend (A := .nat) arg)
      (LocalValuation.weaken locals arg)) (next := locals) rfl (fun name =>
        (pullOrdinary_at (env := natWeakening) (LocalValuation.weaken locals arg) name).trans
          (LocalValuation.weaken_map locals arg name))
  exact (term.eval_substOrdinary natWeakening numbers (ordinary.extend (A := .nat) arg)
    (LocalValuation.weaken locals arg)).trans (eval_with_locals_heq term rfl roundtrip)

theorem forAssignment_weaken {source target : LocalContext Γ d} {numbers : Fin v → Nat}
    {ordinary : SymbolicValuation v d Γ} (replace : LocalAssignment source target)
    (locals : LocalValuation numbers ordinary target) (arg : OpenNativeCode v d) :
    (fun {type : Family (.nat :: Γ) d} (name : LocalVar source.weakenNat type) =>
        LocalValuation.forAssignment (replace.lift rfl) (LocalValuation.weaken locals arg) name) =
      (fun {type : Family (.nat :: Γ) d} (name : LocalVar source.weakenNat type) =>
        LocalValuation.weaken (LocalValuation.forAssignment replace locals) arg name) := by
  funext type name
  obtain ⟨olderType, old, typeEq, positionEq⟩ := exists_mapped_var Family.weakenNat source name
  subst type
  have known : old.map Family.weakenNat = name := eq_of_heq positionEq
  subst name
  have lifted := congrArg (fun term : LocalTerm (.nat :: Γ) d target.weakenNat olderType.weakenNat =>
    term.eval numbers (ordinary.extend (A := .nat) arg) (LocalValuation.weaken locals arg))
    (LocalAssignment.lift_map replace old)
  apply eq_of_heq
  exact (heq_of_eq lifted).trans ((eval_weaken (replace old) numbers ordinary locals arg).trans
    (LocalValuation.weaken_map (LocalValuation.forAssignment replace locals) arg old).symm)

theorem LocalTerm.eval_substLocals {source target : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d source type) (replace : LocalAssignment source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary target) :
    (term.substLocals replace).eval numbers ordinary locals =
      term.eval numbers ordinary (LocalValuation.forAssignment replace locals) := by
  induction term with
  | inherited term => rfl
  | var name => rfl
  | cons first rest firstIH restIH => simp only [LocalTerm.substLocals, LocalTerm.eval, firstIH, restIH] <;> rfl
  | head value ih => simp only [LocalTerm.substLocals, LocalTerm.eval, ih] <;> rfl
  | tail value ih => simp only [LocalTerm.substLocals, LocalTerm.eval, ih] <;> rfl
  | replicate length value ih => simp only [LocalTerm.substLocals, LocalTerm.eval, ih] <;> rfl
  | appOf fn index cut ih => simp only [LocalTerm.substLocals, LocalTerm.eval, ih] <;> rfl
  | lamOf body extension ih =>
    cases extension
    funext argument
    simp only [LocalTerm.substLocals, LocalTerm.lam, LocalTerm.eval, LocalValuation.castContext]
    rw [ih (replace.lift rfl) (ordinary.extend (A := .nat) argument) (LocalValuation.weaken locals argument),
      forAssignment_weaken replace locals argument]

/-- A later family can use a Nat supplied by a local term, including a
    projection from a vector hypothesis. Keep the motive under its own
    Nat binder until that local term is evaluated. -/
structure ObservedFamily (Γ : List Ty) (d : Nat) (ctx : LocalContext Γ d) where
  index : LocalTerm Γ d ctx (.base .nat)
  motive : Family (.nat :: Γ) d

def ObservedFamily.eval (family : ObservedFamily Γ d ctx) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) : Type :=
  family.motive.eval numbers (ordinary.extend (A := .nat) (family.index.eval numbers ordinary locals))

def ObservedFamily.substLocals {source target : LocalContext Γ d} (family : ObservedFamily Γ d source)
    (replace : LocalAssignment source target) : ObservedFamily Γ d target :=
  ⟨family.index.substLocals replace, family.motive⟩

theorem ObservedFamily.eval_substLocals {source target : LocalContext Γ d} (family : ObservedFamily Γ d source)
    (replace : LocalAssignment source target) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary target) :
    (family.substLocals replace).eval numbers ordinary locals =
      family.eval numbers ordinary (LocalValuation.forAssignment replace locals) := by
  simp only [ObservedFamily.substLocals, ObservedFamily.eval, LocalTerm.eval_substLocals]

def ObservedFamily.substOrdinary (family : ObservedFamily Γ d ctx) (env : Environment Γ Δ d) :
    ObservedFamily Δ d (ctx.subst env) := ⟨family.index.substOrdinary env, family.motive.subst env.lift⟩

theorem ObservedFamily.eval_substOrdinary (family : ObservedFamily Γ d ctx) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    (family.substOrdinary env).eval numbers ordinary locals =
      family.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals) := by
  have same := eq_of_heq (family.index.eval_substOrdinary env numbers ordinary locals)
  change (family.motive.subst env.lift).eval numbers
    (ordinary.extend (A := .nat) ((family.index.substOrdinary env).eval numbers ordinary locals)) =
    family.motive.eval numbers (SymbolicValuation.extend (A := .nat) (valueEnv env ordinary)
      (family.index.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals)))
  erw [same, Family.eval_subst, SimpleFunctions.SymbolicValuation.subst_extend (A := .nat)]

theorem ObservedFamily.eval_index_steps {left right : LocalTerm Γ d ctx (.base .nat)}
    (steps : LocalContextSteps left right) (motive : Family (.nat :: Γ) d) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    (ObservedFamily.mk left motive).eval numbers ordinary locals =
      (ObservedFamily.mk right motive).eval numbers ordinary locals := by
  unfold ObservedFamily.eval
  rw [localContextSteps_eval_eq steps numbers ordinary locals]

structure ObservedTerm {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ d} (family : ObservedFamily Γ d ctx) where
  body : LocalTerm (.nat :: Γ) d ctx.weakenNat family.motive

def ObservedTerm.eval {family : ObservedFamily Γ d ctx} (term : ObservedTerm family) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    family.eval numbers ordinary locals :=
  let argument := family.index.eval numbers ordinary locals
  term.body.eval numbers (ordinary.extend (A := .nat) argument) (LocalValuation.weaken locals argument)

/-- When the observed value is already a checked ordinary Nat term, the
    suspended dependency is realized by the existing typed head cut. -/
theorem ObservedTerm.eval_resolve {ctx : LocalContext Γ d} {motive : Family (.nat :: Γ) d}
    (index : NatIndex Γ d)
    (term : ObservedTerm (ObservedFamily.mk (.inherited (.base index) : LocalTerm Γ d ctx (.base .nat)) motive))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    HEq (term.eval numbers ordinary locals) ((term.body.headCut index).eval numbers ordinary locals) :=
  (term.body.eval_headCut index numbers ordinary locals).symm

def ObservedTerm.substLocals {source target : LocalContext Γ d} {family : ObservedFamily Γ d source}
    (term : ObservedTerm family) (replace : LocalAssignment source target) : ObservedTerm (family.substLocals replace) :=
  ⟨term.body.substLocals (replace.lift rfl)⟩

theorem ObservedTerm.eval_substLocals {source target : LocalContext Γ d} {family : ObservedFamily Γ d source}
    (term : ObservedTerm family) (replace : LocalAssignment source target) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary target) :
    HEq ((term.substLocals replace).eval numbers ordinary locals)
      (term.eval numbers ordinary (LocalValuation.forAssignment replace locals)) := by
  let oldLocals : LocalValuation numbers ordinary source := LocalValuation.forAssignment replace locals
  let a : OpenNativeCode v d := (family.index.substLocals replace).eval numbers ordinary locals
  let b : OpenNativeCode v d := family.index.eval numbers ordinary oldLocals
  have indices : a = b := family.index.eval_substLocals replace numbers ordinary locals
  change HEq ((term.body.substLocals (replace.lift rfl)).eval numbers (ordinary.extend (A := .nat) a)
      (LocalValuation.weaken locals a))
    (term.body.eval numbers (ordinary.extend (A := .nat) b) (LocalValuation.weaken oldLocals b))
  rw [indices, LocalTerm.eval_substLocals]
  exact eval_with_locals_heq term.body rfl (heq_of_eq (forAssignment_weaken replace locals b))

def ObservedTerm.substOrdinary {family : ObservedFamily Γ d ctx} (term : ObservedTerm family)
    (env : Environment Γ Δ d) : ObservedTerm (family.substOrdinary env) :=
  ⟨(term.body.substOrdinary env.lift).castContext (ctx.weakenNat_subst env)⟩

theorem ObservedTerm.eval_substOrdinary {family : ObservedFamily Γ d ctx} (term : ObservedTerm family)
    (env : Environment Γ Δ d) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    HEq ((term.substOrdinary env).eval numbers ordinary locals)
      (term.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals)) := by
  let pulled : LocalValuation numbers (valueEnv env ordinary) ctx :=
    LocalValuation.pullOrdinary ctx env numbers ordinary locals
  let a : OpenNativeCode v d := (family.index.substOrdinary env).eval numbers ordinary locals
  let b : OpenNativeCode v d := family.index.eval numbers (valueEnv env ordinary) pulled
  have indices : a = b := eq_of_heq (family.index.eval_substOrdinary env numbers ordinary locals)
  change HEq (((term.body.substOrdinary env.lift).castContext (ctx.weakenNat_subst env)).eval numbers
      (ordinary.extend (A := .nat) a) (LocalValuation.weaken locals a))
    (term.body.eval numbers (SymbolicValuation.extend (A := .nat) (valueEnv env ordinary) b)
      (LocalValuation.weaken pulled b))
  rw [indices]
  let weakened : LocalValuation numbers (ordinary.extend (A := .nat) b) (ctx.subst env).weakenNat :=
    LocalValuation.weaken locals b
  let moved : LocalValuation numbers (ordinary.extend (A := .nat) b) (ctx.weakenNat.subst env.lift) :=
    LocalValuation.castContext weakened (ctx.weakenNat_subst env).symm
  have restore := LocalValuation.castContext_roundtrip weakened (ctx.weakenNat_subst env).symm
  have casts := (term.body.substOrdinary env.lift).eval_castContext (ctx.weakenNat_subst env)
    numbers (ordinary.extend (A := .nat) b) moved
  rw [restore] at casts
  exact (heq_of_eq casts).trans
    ((term.body.eval_substOrdinary env.lift numbers (ordinary.extend (A := .nat) b) moved).trans
      (eval_with_locals_heq term.body (SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env b)
        (pullOrdinary_weaken ctx env numbers ordinary locals b)))

section DependentExample

private def oneElement : Family [] 0 := .vec (natSucc natZero)

private def vectorHead : LocalTerm [] 0 [oneElement] (.base .nat) := .head (.var .here)

private def vectorAtHead : ObservedFamily [] 0 [oneElement] := ⟨vectorHead, .vec (.var .here)⟩

private def replicateHead : ObservedTerm vectorAtHead :=
  ⟨.replicate (.var .here) (.inherited (.base (.var .here)))⟩

private def emptyOrdinary : SymbolicValuation 0 0 [] := fun {_} name => nomatch name

private def singletonValue (entry : OpenNativeCode 0 0) : LocalValuation Fin.elim0 emptyOrdinary [oneElement] := by
  intro type name
  cases name with
  | here => exact fun _ => entry
  | there impossible => cases impossible

-- The same later family has different lengths at two values of the
-- same earlier vector type.
example : vectorAtHead.eval Fin.elim0 emptyOrdinary (singletonValue ⟨.zero, .zero⟩) = (Fin 0 → OpenNativeCode 0 0) := rfl

example : vectorAtHead.eval Fin.elim0 emptyOrdinary (singletonValue ⟨.succ .zero, .succ .zero⟩) =
    (Fin 1 → OpenNativeCode 0 0) := rfl

example : replicateHead.eval Fin.elim0 emptyOrdinary (singletonValue ⟨.succ .zero, .succ .zero⟩) (0 : Fin 1) =
    (⟨.succ .zero, .succ .zero⟩ : OpenNativeCode 0 0) := rfl

end DependentExample

end NatCubical.DependentVectors
