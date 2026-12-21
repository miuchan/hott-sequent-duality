import CubicalSignatureLargeFormations

namespace NatCubical.Glue.Sections.SignatureDeclarationTelescope

open SignatureIdentityCompiler SignatureLargeFormations

universe u v w

/-- A checked declaration has an actual displayed type. Its lexical
state lives over the extended context, with the new local available. -/
structure Step (Local : Context.{u} → Type v) (context : Context.{u}) where
  formation : Formed context
  locals : Local formation.total

structure Host (Syntax : Type w) (Local : Context.{u} → Type v) where
  read : ∀ context : Context.{u}, Local context → Syntax → Option (Step Local context)

/-- Each subsequent declaration is formed over the total of the previous
displayed type. The telescope keeps the chosen fibrant types. -/
inductive Telescope (Local : Context.{u} → Type v) : Context.{u} → Type (max (u + 2) v) where
  | empty {context : Context.{u}} : Telescope Local context
  | extend {context : Context.{u}} (step : Step Local context)
      (tail : Telescope Local step.formation.total) : Telescope Local context

namespace Telescope

variable {Local : Context.{u} → Type v} {context : Context.{u}}

def total : {context : Context.{u}} → Telescope Local context → Context.{u}
  | context, .empty => context
  | _, .extend _ tail => tail.total

def projection : {context : Context.{u}} → (checked : Telescope Local context) → Map checked.total context
  | context, .empty => Map.identityMap context
  | _, .extend step tail => tail.projection.thenMap step.formation.projection

def finalLocals : {context : Context.{u}} → (checked : Telescope Local context) → Local context → Local checked.total
  | _, .empty, locals => locals
  | _, .extend step tail, _ => tail.finalLocals step.locals

/-- Reading off the original parameter context is a sequence of typed
cuts along the actual declaration projections. -/
def projectionExpr : {context : Context.{u}} → (checked : Telescope Local context) → Expr checked.projection
  | _, .empty => .named _
  | _, .extend step tail => .substitute (.named step.formation.projection) tail.projectionExpr

theorem projectionExpr_executes (checked : Telescope Local context) :
    checked.projectionExpr.compile.code.execute = checked.projection :=
  checked.projectionExpr.compile.exactName

def append : {context : Context.{u}} → (initial : Telescope Local context) →
    Telescope Local initial.total → Telescope Local context
  | _, .empty, suffix => suffix
  | _, .extend step tail, suffix => .extend step (tail.append suffix)

theorem total_append (initial : Telescope Local context) (suffix : Telescope Local initial.total) :
    (initial.append suffix).total = suffix.total := by
  induction initial with
  | empty => rfl
  | extend _ _ ih => exact ih suffix

private theorem thenMap_heq {leftDomain rightDomain middle finish : Context.{u}}
    {left : Map leftDomain middle} {right : Map rightDomain middle}
    (domains : leftDomain = rightDomain) (maps : HEq left right) (last : Map middle finish) :
    HEq (left.thenMap last) (right.thenMap last) := by
  cases domains
  cases maps
  rfl

theorem projection_append (initial : Telescope Local context) (suffix : Telescope Local initial.total) :
    HEq (initial.append suffix).projection (suffix.projection.thenMap initial.projection) := by
  induction initial with
  | empty =>
    exact heq_of_eq (Map.equal_of_apply_eq fun _ => rfl)
  | extend step prior ih =>
    change HEq ((prior.append suffix).projection.thenMap step.formation.projection)
      (suffix.projection.thenMap (prior.projection.thenMap step.formation.projection))
    exact (thenMap_heq (prior.total_append suffix) (ih suffix) step.formation.projection).trans
      (heq_of_eq (Map.equal_of_apply_eq fun _ => rfl))

theorem finalLocals_append (initial : Telescope Local context) (suffix : Telescope Local initial.total)
    (locals : Local context) :
    HEq ((initial.append suffix).finalLocals locals) (suffix.finalLocals (initial.finalLocals locals)) := by
  induction initial with
  | empty => exact HEq.rfl
  | extend step _ ih => exact ih suffix step.locals

end Telescope

variable {Syntax : Type w} {Local : Context.{u} → Type v}

def elaborate (host : Host Syntax Local) : ∀ context : Context.{u}, Local context →
    List Syntax → Option (Telescope Local context)
  | _, _, [] => some .empty
  | context, locals, written :: remaining => do
    let step ← host.read context locals written
    let tail ← elaborate host step.formation.total step.locals remaining
    return .extend step tail

/-- A declaration rule can be given independently of its implementation.
The telescope checks each rule in the lexical state of the actual prefix. -/
abbrev LocalRule (Syntax : Type w) (Local : Context.{u} → Type v) :=
  ∀ context : Context.{u}, Local context → Syntax → Step Local context → Prop

inductive Derives (rule : LocalRule Syntax Local) : ∀ context : Context.{u},
    Local context → List Syntax → Telescope Local context → Prop where
  | empty (context : Context.{u}) (locals : Local context) : Derives rule context locals [] .empty
  | extend {context : Context.{u}} {locals : Local context} {written : Syntax} {remaining : List Syntax}
      {step : Step Local context} {tail : Telescope Local step.formation.total}
      (first : rule context locals written step)
      (rest : Derives rule step.formation.total step.locals remaining tail) :
      Derives rule context locals (written :: remaining) (.extend step tail)

/-- Exact checking of each local rule gives exact checking of an entire
dependent declaration telescope. -/
theorem elaborate_iff_rule (host : Host Syntax Local) (rule : LocalRule Syntax Local)
    (exactRead : ∀ context locals written step, host.read context locals written = some step ↔ rule context locals written step)
    {context : Context.{u}} {locals : Local context} {written : List Syntax} {checked : Telescope Local context} :
    elaborate host context locals written = some checked ↔ Derives rule context locals written checked := by
  constructor
  · induction written generalizing context with
    | nil =>
      intro accepted
      exact (Option.some.inj accepted) ▸ .empty context locals
    | cons written remaining ih =>
      intro accepted
      simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at accepted
      obtain ⟨step, found, tail, rest, same⟩ := accepted
      exact (Option.some.inj same) ▸ .extend ((exactRead _ _ _ _).mp found) (ih rest)
  · intro derivation
    induction derivation with
    | empty => rfl
    | extend first _ ih =>
      simp only [elaborate, (exactRead _ _ _ _).mpr first, ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

abbrev Reads (host : Host Syntax Local) :=
  Derives (fun context locals written step => host.read context locals written = some step)

theorem elaborate_iff (host : Host Syntax Local)
    {context : Context.{u}} {locals : Local context} {written : List Syntax} {checked : Telescope Local context} :
    elaborate host context locals written = some checked ↔ Reads host context locals written checked :=
  elaborate_iff_rule host _ (fun _ _ _ _ => Iff.rfl)

/-- Continuing a checked prefix uses its exact terminal lexical state. -/
theorem elaborate_append (host : Host Syntax Local)
    {context : Context.{u}} {locals : Local context} {first next : List Syntax}
    {initial : Telescope Local context} {suffix : Telescope Local initial.total}
    (checkedFirst : elaborate host context locals first = some initial)
    (checkedNext : elaborate host initial.total (initial.finalLocals locals) next = some suffix) :
    elaborate host context locals (first ++ next) = some (initial.append suffix) := by
  have reads := (elaborate_iff host).mp checkedFirst
  clear checkedFirst
  induction reads with
  | empty => exact checkedNext
  | extend found _ ih =>
    simp only [List.cons_append, elaborate, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Telescope.append]
    rw [ih checkedNext]
    rfl

section BaseChange

/-- Weakening adjusts lexical values along the actual cubical parameter map. -/
abbrev Weakening (Local : Context.{u} → Type v) :=
  ∀ {old new : Context.{u}}, Map new old → Local old → Local new

private def pullFormation {old new : Context.{u}} (change : Map new old) : Formed old → Formed new
  | .small family => .small (family.reindex change)
  | .large family => .large (family.reindex change)

private def pullFamily {old new : Context.{u}} (change : Map new old) : (formation : Formed old) →
    FamilyMap (pullFormation change formation).projection formation.projection change
  | .small family => family.family.reindexFamilyMap change
  | .large family => family.family.reindexFamilyMap change

private def pullLift {old new : Context.{u}} (change : Map new old) : (formation : Formed old) →
    (pullFamily change formation).Lift
  | .small family => family.family.reindexLift change
  | .large family => family.family.reindexLift change

namespace Step

variable {old new : Context.{u}} (step : Step Local old) (change : Map new old)

def reindex (weaken : Weakening Local) : Step Local new where
  formation := pullFormation change step.formation
  locals := weaken (pullFamily change step.formation).value step.locals

def reindexMap (weaken : Weakening Local) :
    FamilyMap (step.reindex change weaken).formation.projection step.formation.projection change :=
  pullFamily change step.formation

def reindexLift (weaken : Weakening Local) : (step.reindexMap change weaken).Lift :=
  pullLift change step.formation

end Step

private structure Cartesian {oldTotal newTotal old new : Context.{u}}
    (initial : Map newTotal new) (original : Map oldTotal old) (change : Map new old) where
  project : FamilyMap initial original change
  lift : project.Lift

private def Cartesian.overIdentity {old new : Context.{u}} (change : Map new old) :
    Cartesian (Map.identityMap new) (Map.identityMap old) change where
  project := ⟨change, fun _ => rfl⟩
  lift := {
    lift := fun parameter _ _ => parameter
    lift_parameter := fun _ _ _ => rfl
    lift_value := fun _ _ commutes => commutes.symm
    ext := fun same _ => same }

private def Cartesian.stack {old new oldMiddle newMiddle oldTotal newTotal : Context.{u}}
    {change : Map new old} {oldHead : Map oldMiddle old} {newHead : Map newMiddle new}
    {oldTail : Map oldTotal oldMiddle} {newTail : Map newTotal newMiddle}
    (head : Cartesian newHead oldHead change) (tail : Cartesian newTail oldTail head.project.value) :
    Cartesian (newTail.thenMap newHead) (oldTail.thenMap oldHead) change :=
  let project : FamilyMap (newTail.thenMap newHead) (oldTail.thenMap oldHead) change :=
    ⟨tail.project.value, fun member =>
      (congrArg oldHead.apply (tail.project.over member)).trans (head.project.over (newTail.apply member))⟩
  let middle {d} (parameter : new.At d) (value : oldTotal.At d)
      (commutes : oldHead.apply (oldTail.apply value) = change.apply parameter) : newMiddle.At d :=
    head.lift.lift parameter (oldTail.apply value) commutes
  let fits {d} (parameter : new.At d) (value : oldTotal.At d) (commutes) :
      oldTail.apply value = head.project.value.apply (middle parameter value commutes) :=
    (head.lift.lift_value parameter (oldTail.apply value) commutes).symm
  ⟨project, {
    lift := fun parameter value commutes => tail.lift.lift (middle parameter value commutes) value (fits parameter value commutes)
    lift_parameter := fun parameter value commutes =>
      (congrArg newHead.apply (tail.lift.lift_parameter _ _ _)).trans
        (head.lift.lift_parameter parameter (oldTail.apply value) commutes)
    lift_value := fun _ _ _ => tail.lift.lift_value _ _ _
    ext := fun {_d left right} atBase same =>
      let atMiddle := head.lift.ext atBase
        ((tail.project.over left).symm.trans ((congrArg oldTail.apply same).trans (tail.project.over right)))
      tail.lift.ext atMiddle same }⟩

namespace Telescope

structure Reindexed {old new : Context.{u}} (original : Telescope Local old) (change : Map new old) where
  telescope : Telescope Local new
  project : FamilyMap telescope.projection original.projection change
  lift : project.Lift

/-- Reindex the actual displayed types and all stored lexical states.
The composite terminal map has the pullback lifting property on every cube. -/
def reindex (weaken : Weakening Local) : ∀ {old new : Context.{u}} (original : Telescope Local old)
    (change : Map new old), Reindexed original change
  | _, _, .empty, change =>
    let square := Cartesian.overIdentity change
    ⟨.empty, square.project, square.lift⟩
  | _, _, .extend step tail, change =>
    let first : Cartesian (step.reindex change weaken).formation.projection step.formation.projection change :=
      ⟨step.reindexMap change weaken, step.reindexLift change weaken⟩
    let last := reindex weaken tail first.project.value
    let composed := first.stack (Cartesian.mk last.project last.lift)
    ⟨.extend (step.reindex change weaken) last.telescope, composed.project, composed.lift⟩

theorem reindex_finalLocals (weaken : Weakening Local) {old new : Context.{u}} (original : Telescope Local old)
    (change : Map new old) (locals : Local old) :
    (original.reindex weaken change).telescope.finalLocals (weaken change locals) =
      weaken (original.reindex weaken change).project.value (original.finalLocals locals) := by
  induction original generalizing new with
  | empty => rfl
  | extend step tail ih => exact ih (step.reindexMap change weaken).value step.locals

end Telescope

namespace Host

def Stable (host : Host Syntax Local) (weaken : Weakening Local) : Prop :=
  ∀ {old new : Context.{u}} (change : Map new old) {locals : Local old} {written : Syntax} {step : Step Local old},
    host.read old locals written = some step → host.read new (weaken change locals) written = some (step.reindex change weaken)

/-- When the local reader transports each accepted annotation,
the whole checker returns the corresponding cartesian telescope. -/
theorem elaborate_reindex (host : Host Syntax Local) (weaken : Weakening Local) (stable : host.Stable weaken)
    {old new : Context.{u}} (change : Map new old) {locals : Local old} {written : List Syntax}
    {original : Telescope Local old} (checked : elaborate host old locals written = some original) :
    elaborate host new (weaken change locals) written = some (original.reindex weaken change).telescope := by
  have reads := (elaborate_iff host).mp checked
  clear checked
  induction reads generalizing new with
  | empty => rfl
  | @extend context locals written remaining step tail found _ ih =>
    simp only [elaborate, stable change found, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Telescope.reindex]
    have checkedTail := ih (step.reindexMap change weaken).value
    change elaborate host _ (step.reindex change weaken).locals remaining = _ at checkedTail
    rw [checkedTail]
    rfl

end Host

end BaseChange

end NatCubical.Glue.Sections.SignatureDeclarationTelescope
