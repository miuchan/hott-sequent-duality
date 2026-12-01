import CubicalFormationPullReduction

namespace NatCubical.Glue.Sections.FormationCompiler

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

attribute [local instance] Classical.propDecidable

/-- A mixed map is literally the identity after identifying its two
contexts. This records an identity, rather than an invertible map. -/
structure UnitMap {old new : Presheaf.{0}} (change : Map new old) : Prop where
  context_eq : old = new
  map_eq : HEq change (Map.identityMap new)

namespace UnitMap

theorem identity (context : Presheaf.{0}) : UnitMap (Map.identityMap context) := ⟨rfl, HEq.rfl⟩

private theorem pullType {old new : Presheaf.{0}} {change : Map new old} (unit : UnitMap change)
    (type : Small old) : (unit.context_eq ▸ type : Small new) = type.reindex change := by
  cases unit with
  | mk same eq =>
    cases same
    have actual := eq_of_heq eq
    subst change
    exact type.reindex_identity.symm

/-- Removing an identity occurrence keeps the indexed type of the
original pull, using the strict reindexing identity. -/
def remove {old new : Presheaf.{0}} {change : Map new old} (unit : UnitMap change) {type : Small old}
    (body : Derivation old type) : Derivation new (type.reindex change) :=
  cast (congrArg (Derivation new) (unit.pullType type)) (unit.context_eq ▸ body)

end UnitMap

namespace Derivation

/-- Compose a pending mixed map with the entire leading pull spine.
The single composite is represented by no pull when it is the identity. -/
noncomputable def pushPull :
    {old : Presheaf.{0}} → {type : Small old} → Derivation old type →
      {new : Presheaf.{0}} → (change : Map new old) → Derivation new (type.reindex change)
  | _, _, .pull (type := original) body outer, new, inner =>
    cast (congrArg (Derivation new) (original.reindex_compose outer inner).symm)
      (pushPull body (inner.thenMap outer))
  | _, _, body, _, change =>
    if unit : UnitMap change then unit.remove body else .pull body change
termination_by structural _ _ body => body

private theorem withType_cast {context : Presheaf.{0}} {first next : Small context}
    (same : first = next) (body : Derivation context first) :
    withType (cast (congrArg (Derivation context) same) body) = withType body := by
  cases same
  rfl

private noncomputable def pushAt {old new : Presheaf.{0}} (change : Map new old) (form : FormationWithType old) :
    FormationWithType new := withType (form.2.pushPull change)

private theorem pushAt_pull {old middle new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (outer : Map middle old) (inner : Map new middle) :
    pushAt inner (withType (.pull body outer)) = pushAt (inner.thenMap outer) (withType body) := by
  change withType (pushPull (.pull body outer) inner) = _
  rw [pushPull, withType_cast (type.reindex_compose outer inner).symm]
  rfl

private theorem pushPull_nonpull {old new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (change : Map new old) (visible : body.rootIsPull = false) :
    body.pushPull change = if unit : UnitMap change then unit.remove body else .pull body change := by
  cases body <;> first | rfl | contradiction

private theorem withType_remove_identity {old : Presheaf.{0}} {type : Small old} (body : Derivation old type) :
    withType ((UnitMap.identity old).remove body) = withType body := by
  change withType (cast (congrArg (Derivation old) ((UnitMap.identity old).pullType type)) body) = _
  exact withType_cast type.reindex_identity.symm _

private theorem pushAt_compose_nonpull {old middle new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (visible : body.rootIsPull = false)
    (outer : Map middle old) (inner : Map new middle) :
    pushAt inner (pushAt outer (withType body)) = pushAt (inner.thenMap outer) (withType body) := by
  change pushAt inner (withType (body.pushPull outer)) = _
  rw [pushPull_nonpull body outer visible]
  split
  · rename_i unit
    cases unit with
    | mk same equal =>
      cases same
      have actual := eq_of_heq equal
      subst outer
      rw [withType_remove_identity]
      rfl
  · exact pushAt_pull body outer inner

private theorem pushAt_compose {old middle new : Presheaf.{0}}
    (body : FormationWithType old) (outer : Map middle old) (inner : Map new middle) :
    pushAt inner (pushAt outer body) = pushAt (inner.thenMap outer) body := by
  obtain ⟨type, body⟩ := body
  change pushAt inner (pushAt outer (withType body)) = pushAt (inner.thenMap outer) (withType body)
  induction body generalizing middle new with
  | pull base change ih =>
    rw [pushAt_pull base change outer, ih, pushAt_pull base change (inner.thenMap outer)]
    rfl
  | _ => exact pushAt_compose_nonpull _ rfl outer inner

private theorem pushAt_identity_nonpull {old : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    (visible : body.rootIsPull = false) : pushAt (Map.identityMap old) (withType body) = withType body := by
  change withType (body.pushPull (Map.identityMap old)) = _
  rw [pushPull_nonpull body _ visible, dite_eq_left (UnitMap.identity old), withType_remove_identity]

/-- Prepare every written formation premise using the unital laws
of the actual mixed maps. Chosen types and operations stay indexed
by their original records. -/
noncomputable def unital : {context : Presheaf.{0}} → {type : Small context} → Derivation context type →
    Derivation context type
  | _, _, .given value => .given value
  | _, _, .universeTerm value => .universeTerm value
  | _, _, .pi head tail => .pi head.unital tail.unital
  | _, _, .sigma head tail => .sigma head.unital tail.unital
  | _, _, .path family line => .path family.unital line
  | _, _, .glue base part extension => .glue base.unital part.unital extension
  | _, _, .pull body change => body.unital.pushPull change

private theorem unital_cast {context : Presheaf.{0}} {first next : Small context}
    (same : first = next) (body : Derivation context first) :
    (cast (congrArg (Derivation context) same) body).unital = cast (congrArg (Derivation context) same) body.unital := by
  cases same
  rfl

theorem unital_pull_compose {old middle new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    (outer : Map middle old) (inner : Map new middle) :
    (Derivation.pull (.pull body outer) inner).unital = (body.fusedPull outer inner).unital := by
  apply eq_of_heq
  apply (Sigma.mk.inj ?_).2
  change withType ((body.unital.pushPull outer).pushPull inner) = withType (body.fusedPull outer inner).unital
  rw [fusedPull, unital_cast (type.reindex_compose outer inner).symm,
    withType_cast (type.reindex_compose outer inner).symm]
  exact pushAt_compose (withType body.unital) outer inner

private theorem pushAt_identity_unital {old : Presheaf.{0}} {type : Small old} (body : Derivation old type) :
    pushAt (Map.identityMap old) (withType body.unital) = withType body.unital := by
  cases body with
  | pull inner change =>
    change pushAt (Map.identityMap _) (pushAt change (withType inner.unital)) = pushAt change (withType inner.unital)
    rw [pushAt_compose]
    rfl
  | _ => exact pushAt_identity_nonpull _ rfl

theorem unital_pull_unit {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    {change : Map new old} (unit : UnitMap change) : (Derivation.pull body change).unital = (unit.remove body).unital := by
  cases unit with
  | mk same equal =>
    cases same
    have actual := eq_of_heq equal
    subst change
    apply eq_of_heq
    apply (Sigma.mk.inj ?_).2
    change pushAt (Map.identityMap old) (withType body.unital) = withType ((UnitMap.identity old).remove body).unital
    change pushAt (Map.identityMap old) (withType body.unital) =
      withType (cast (congrArg (Derivation old) type.reindex_identity.symm) body).unital
    rw [unital_cast type.reindex_identity.symm, withType_cast type.reindex_identity.symm]
    exact pushAt_identity_unital body

end Derivation

/-- The unit and composition equations for mixed substitutions,
oriented under all formation constructors and type indexed at both ends. -/
inductive UnitalPullStep :
    {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Derivation context type → Prop
  | fuse {old middle new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
      (outer : Map middle old) (inner : Map new middle) :
      UnitalPullStep (.pull (.pull body outer) inner) (body.fusedPull outer inner)
  | unit {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type) {change : Map new old}
      (identity : UnitMap change) : UnitalPullStep (.pull body change) (identity.remove body)
  | underPull {old new : Presheaf.{0}} {type : Small old} {first next : Derivation old type}
      (change : Map new old) (step : UnitalPullStep first next) : UnitalPullStep (.pull first change) (.pull next change)
  | piDomain {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      {first next : Derivation context domain} (tail : Derivation domain.family.total codomain)
      (step : UnitalPullStep first next) : UnitalPullStep (.pi first tail) (.pi next tail)
  | piBody {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      (head : Derivation context domain) {first next : Derivation domain.family.total codomain}
      (step : UnitalPullStep first next) : UnitalPullStep (.pi head first) (.pi head next)
  | sigmaDomain {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      {first next : Derivation context domain} (tail : Derivation domain.family.total codomain)
      (step : UnitalPullStep first next) : UnitalPullStep (.sigma first tail) (.sigma next tail)
  | sigmaBody {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      (head : Derivation context domain) {first next : Derivation domain.family.total codomain}
      (step : UnitalPullStep first next) : UnitalPullStep (.sigma head first) (.sigma head next)
  | pathFamily {context base : Presheaf.{0}} {type : Small context}
      {first next : Derivation context type} (line : PathLine base type.family.projection)
      (step : UnitalPullStep first next) : UnitalPullStep (.path first line) (.path next line)
  | glueBase {context : Presheaf.{0}} {input : DisplayedGlueInput context}
      {first next : Derivation context input.base} (part : Derivation input.face.context input.part)
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
      (step : UnitalPullStep first next) : UnitalPullStep (.glue first part extension) (.glue next part extension)
  | gluePart {context : Presheaf.{0}} {input : DisplayedGlueInput context}
      (base : Derivation context input.base) {first next : Derivation input.face.context input.part}
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
      (step : UnitalPullStep first next) : UnitalPullStep (.glue base first extension) (.glue base next extension)

private theorem UnitMap.remove_size {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    {change : Map new old} (unit : UnitMap change) : (unit.remove body).size = body.size := by
  cases unit with
  | mk same equal =>
    cases same
    have actual := eq_of_heq equal
    subst change
    exact congrArg (fun tagged : Derivation.FormationWithType old => tagged.2.size) (Derivation.withType_remove_identity body)

namespace UnitalPullStep

variable {context : Presheaf.{0}} {type : Small context} {first next : Derivation context type}

theorem ofFusion (step : PullFusion first next) : UnitalPullStep first next := by
  induction step with
  | root body outer inner => exact .fuse body outer inner
  | underPull change _ ih => exact .underPull change ih
  | piDomain tail _ ih => exact .piDomain tail ih
  | piBody head _ ih => exact .piBody head ih
  | sigmaDomain tail _ ih => exact .sigmaDomain tail ih
  | sigmaBody head _ ih => exact .sigmaBody head ih
  | pathFamily line _ ih => exact .pathFamily line ih
  | glueBase part extension _ ih => exact .glueBase part extension ih
  | gluePart base extension _ ih => exact .gluePart base extension ih

theorem decreases (step : UnitalPullStep first next) : next.size < first.size := by
  induction step <;> simp only [Derivation.size, Derivation.fusedPull_size, UnitMap.remove_size] <;> omega

theorem stronglyNormalizing : WellFounded (fun next first : Derivation context type => UnitalPullStep first next) :=
  Subrelation.wf (fun move => decreases move) (measure Derivation.size).wf

theorem unital_eq (step : UnitalPullStep first next) : first.unital = next.unital := by
  induction step with
  | fuse body outer inner => exact body.unital_pull_compose outer inner
  | unit body identity => exact body.unital_pull_unit identity
  | _ => simp only [Derivation.unital, *]

private theorem transport {context : Presheaf.{0}} {before after : Small context} (same : before = after)
    {first next : Derivation context before} (path : ReductionPath UnitalPullStep first next) :
    ReductionPath UnitalPullStep (cast (congrArg (Derivation context) same) first)
      (cast (congrArg (Derivation context) same) next) := by
  cases same
  exact path

private theorem push_reaches_nonpull {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    (change : Map new old) (notPull : body.rootIsPull = false) :
    ReductionPath UnitalPullStep (.pull body change) (body.pushPull change) := by
  rw [Derivation.pushPull_nonpull body change notPull]
  split
  · exact .single (.unit _ ‹_›)
  · exact .refl _

private theorem push_reaches {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    (change : Map new old) : ReductionPath UnitalPullStep (.pull body change) (body.pushPull change) := by
  induction body generalizing new with
  | @pull origin old type inner outer ih =>
    rw [Derivation.pushPull]
    exact .more (.fuse inner outer change) (transport (type.reindex_compose outer change).symm (ih (change.thenMap outer)))
  | _ => exact push_reaches_nonpull _ change rfl

theorem reachesUnital (form : Derivation context type) : ReductionPath UnitalPullStep form form.unital := by
  induction form with
  | given _ | universeTerm _ => exact .refl _
  | pi head tail firstPath nextPath =>
    exact (firstPath.lift (fun domain => Derivation.pi domain tail) (fun move => .single (.piDomain tail move))).trans
      (nextPath.lift (Derivation.pi head.unital) (fun move => .single (.piBody head.unital move)))
  | sigma head tail firstPath nextPath =>
    exact (firstPath.lift (fun domain => Derivation.sigma domain tail) (fun move => .single (.sigmaDomain tail move))).trans
      (nextPath.lift (Derivation.sigma head.unital) (fun move => .single (.sigmaBody head.unital move)))
  | path family line path =>
    exact path.lift (fun form => Derivation.path form line) (fun move => .single (.pathFamily line move))
  | glue base part extension basePath partPath =>
    exact (basePath.lift (fun form => Derivation.glue form part extension)
      (fun move => .single (.glueBase part extension move))).trans
      (partPath.lift (fun form => Derivation.glue base.unital form extension)
        (fun move => .single (.gluePart base.unital extension move)))
  | pull body change path =>
    exact (path.lift (fun form => Derivation.pull form change) (fun move => .single (.underPull change move))).trans
      (push_reaches body.unital change)

theorem path_unital_eq (path : ReductionPath UnitalPullStep first next) : first.unital = next.unital := by
  induction path with
  | refl => rfl
  | more step _ after => exact step.unital_eq.trans after

theorem unital_idempotent (form : Derivation context type) : form.unital.unital = form.unital :=
  (path_unital_eq (reachesUnital form)).symm

theorem unital_terminal (form : Derivation context type) : ∀ next, ¬ UnitalPullStep form.unital next := by
  intro next move
  have path_size {first next : Derivation context type} (path : ReductionPath UnitalPullStep first next) :
      next.size ≤ first.size := by
    induction path with
    | refl => exact Nat.le_refl _
    | more step _ rest => exact Nat.le_trans rest (Nat.le_of_lt step.decreases)
  have bound := path_size (reachesUnital next)
  rw [← move.unital_eq, ← path_unital_eq (reachesUnital form)] at bound
  exact (Nat.not_lt_of_le bound) move.decreases

theorem join_iff_unital_eq : ReductionJoin UnitalPullStep first next ↔ first.unital = next.unital := by
  constructor
  · rintro ⟨_, left, right⟩
    exact (path_unital_eq left).trans (path_unital_eq right).symm
  · intro same
    exact ⟨first.unital, reachesUnital first, same.symm ▸ reachesUnital next⟩

theorem confluent {source : Derivation context type} (left : ReductionPath UnitalPullStep source first)
    (right : ReductionPath UnitalPullStep source next) : ReductionJoin UnitalPullStep first next :=
  join_iff_unital_eq.mpr ((path_unital_eq left).symm.trans (path_unital_eq right))

end UnitalPullStep

namespace Derivation

theorem unital_pull_unital {old new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
    (change : Map new old) : (.pull body.unital change : Derivation new (type.reindex change)).unital =
      (.pull body change : Derivation new (type.reindex change)).unital :=
  (UnitalPullStep.path_unital_eq ((UnitalPullStep.reachesUnital body).lift (fun form => Derivation.pull form change)
    (fun step => .single (.underPull change step)))).symm

theorem withType_unital_identity {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) :
    withType (Derivation.pull form (Map.identityMap context)).unital = withType form.unital := by
  exact pushAt_identity_unital form

theorem withType_unital_compose {old middle new : Presheaf.{0}} {type : Small old} (form : Derivation old type)
    (outer : Map middle old) (inner : Map new middle) :
    withType (Derivation.pull (.pull form outer) inner).unital = withType (Derivation.pull form (inner.thenMap outer)).unital :=
  pushAt_compose (withType form.unital) outer inner

end Derivation

end NatCubical.Glue.Sections.FormationCompiler
