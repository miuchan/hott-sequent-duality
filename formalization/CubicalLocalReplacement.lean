import CubicalLocalReindex

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment Var)

/-- Substitute the ordinary indices of every component of an assignment,
    preserving the position of its corresponding local hypothesis. -/
def LocalAssignment.substOrdinary {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (env : Environment Γ Δ d) : LocalAssignment (source.subst env) (target.subst env) :=
  fun {_} name =>
    let ⟨_, old, same⟩ := LocalVar.unmap (Family.subst env) source name
    ((values old).substOrdinary env).castFamily same

theorem LocalAssignment.substOrdinary_map {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (env : Environment Γ Δ d) (name : LocalVar source family) :
    values.substOrdinary env (name.map (Family.subst env)) = (values name).substOrdinary env := by
  let applyValue (data : Σ old : Family Γ d,
      { original : LocalVar source old // old.subst env = family.subst env }) :
      LocalTerm Δ d (target.subst env) (family.subst env) :=
    ((values data.2.val).substOrdinary env).castFamily data.2.property
  exact congrArg applyValue (LocalVar.unmap_map (Family.subst env) name)

private theorem weaken_as_subst (term : SimpleFunctions.Term Γ d A) :
    term.weaken (B := .nat) = term.subst natWeakening := by
  have law := term.subst_rename Var.there (Environment.identity (Γ := .nat :: Γ))
  rw [SimpleFunctions.Term.subst_identity] at law
  exact law

private theorem weaken_subst (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d) :
    HEq ((term.substOrdinary natWeakening).substOrdinary env.lift)
      ((term.substOrdinary env).substOrdinary natWeakening) := by
  have envs :
      (fun {type} (name : Var Γ type) => (natWeakening name).subst env.lift) =
      (fun {type} (name : Var Γ type) => (env name).subst natWeakening) := by
    funext type name
    exact weaken_as_subst (env name)
  have left := term.substOrdinary_comp natWeakening env.lift
  rw [envs] at left
  exact left.trans (term.substOrdinary_comp env natWeakening).symm

theorem LocalAssignment.substOrdinary_lift_cast {source target : LocalContext Γ d}
    {under : LocalContext (.nat :: Γ) d} (values : LocalAssignment source target)
    (extension : source.weakenNat = under) (env : Environment Γ Δ d) :
    (LocalAssignment.castTarget (LocalAssignment.substOrdinary (values.lift extension) env.lift)
      (target.weakenNat_subst env) : LocalAssignment (under.subst env.lift) (target.subst env).weakenNat) =
        @LocalAssignment.lift Δ d (source.subst env) (target.subst env) (under.subst env.lift)
          (values.substOrdinary env)
          ((source.weakenNat_subst env).symm.trans (congrArg (fun c => c.subst env.lift) extension)) := by
  cases extension
  funext family name
  obtain ⟨underFamily, underName, transportedFamily, mapsThroughSubst⟩ :=
    LocalVar.exists_mapped (Family.subst env.lift) source.weakenNat name
  subst family
  have found : underName.map (Family.subst env.lift) = name := eq_of_heq mapsThroughSubst
  subst name
  obtain ⟨oldFamily, old, weakenedType, mapsThroughBinder⟩ :=
    LocalVar.exists_mapped Family.weakenNat source underName
  subst underFamily
  have found : old.map Family.weakenNat = underName := eq_of_heq mapsThroughBinder
  subst underName
  let earlier := (old.map Family.weakenNat).map (Family.subst env.lift)
  let after := old.map (Family.subst env)
  let extension : (source.subst env).weakenNat = source.weakenNat.subst env.lift :=
    (source.weakenNat_subst env).symm
  let lifted := (after.map Family.weakenNat).castContext extension
  let assignment : LocalAssignment (source.weakenNat.subst env.lift) (target.subst env).weakenNat :=
    LocalAssignment.lift (values.substOrdinary env) extension
  have types := oldFamily.weakenNat_subst env
  have names : HEq earlier lifted := by
    apply LocalVar.heq_of_position rfl types
    dsimp only [earlier, lifted, after]
    erw [LocalVar.castContext_position]
    erw [LocalVar.map_position (Family.subst env.lift) (old.map Family.weakenNat),
      LocalVar.map_position Family.weakenNat old,
      LocalVar.map_position Family.weakenNat (old.map (Family.subst env)),
      LocalVar.map_position (Family.subst env) old]
  have computedLeft : LocalAssignment.substOrdinary (values.lift rfl) env.lift earlier =
      ((values old).substOrdinary natWeakening).substOrdinary env.lift := by
    unfold earlier
    erw [LocalAssignment.substOrdinary_map (values.lift rfl) env.lift (old.map Family.weakenNat),
      LocalAssignment.lift_map values old]
    rfl
  have computedRight : assignment lifted = ((values old).substOrdinary env).substOrdinary natWeakening := by
    unfold assignment lifted after
    erw [LocalAssignment.lift_at_mapped (values.substOrdinary env) extension after,
      LocalAssignment.substOrdinary_map values env old]
  apply eq_of_heq
  change HEq ((LocalAssignment.substOrdinary (values.lift rfl) env.lift earlier).castContext
    (target.weakenNat_subst env)) (assignment earlier)
  exact (LocalTerm.castContext_heq _ _).trans ((heq_of_eq computedLeft).trans
    ((weaken_subst (values old) env).trans ((heq_of_eq computedRight).symm.trans (assignment.at_heq types names).symm)))

private theorem lamOf_eq_castContext {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    {family : Family (.nat :: Γ) d} (body : LocalTerm (.nat :: Γ) d lifted family)
    (extension : ctx.weakenNat = lifted) :
    LocalTerm.lamOf body extension = LocalTerm.lam (body.castContext extension.symm) := by
  cases extension
  rfl

/-- Ordinary index substitution and simultaneous replacement of dependent
    hypotheses commute literally, including under a Nat binder. -/
theorem LocalTerm.substOrdinary_substLocals {source target : LocalContext Γ d}
    (term : LocalTerm Γ d source family) (values : LocalAssignment source target) (env : Environment Γ Δ d) :
    (term.substLocals values).substOrdinary env = (term.substOrdinary env).substLocals (values.substOrdinary env) := by
  induction term generalizing Δ with
  | inherited term => rfl
  | var name => exact (values.substOrdinary_map env name).symm
  | cons first rest ihFirst ihRest =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary]
    erw [ihFirst values env, ihRest values env]
    rfl
  | head value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary]
    erw [ih values env]
    rfl
  | tail value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary]
    erw [ih values env]
    rfl
  | replicate length value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary]
    erw [ih values env]
    rfl
  | appOf function index cut ih =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary]
    erw [ih values env]
    rfl
  | lamOf body extension ih =>
    simp only [LocalTerm.substLocals, LocalTerm.substOrdinary, LocalTerm.lam]
    rw [lamOf_eq_castContext]
    apply congrArg LocalTerm.lam
    rw [ih (values.lift extension) env.lift, ← LocalTerm.substLocals_castTarget,
      LocalAssignment.substOrdinary_lift_cast]

def LocalAssignment.castSource {source next target : LocalContext Γ d} (values : LocalAssignment source target)
    (same : source = next) : LocalAssignment next target :=
  fun {_} name => values (name.castContext same.symm)

theorem LocalTerm.substLocals_castSource {source next target : LocalContext Γ d}
    (term : LocalTerm Γ d source family) (same : source = next) (values : LocalAssignment next target) :
    (term.castContext same).substLocals values = term.substLocals (values.castSource same.symm) := by
  cases same
  rfl

private theorem weaken_single (term : LocalTerm Γ d ctx family) (index : NatIndex Γ d) :
    HEq ((term.substOrdinary natWeakening).substOrdinary (Environment.single index)) term :=
  (term.substOrdinary_comp natWeakening (Environment.single index)).trans term.substOrdinary_identity

/-- Specializing a lifted assignment at the observed Nat input recovers
    the original position and value in each telescope. -/
theorem LocalAssignment.lift_instantiate_cast {source target : LocalContext Γ d}
    (values : LocalAssignment source target) (index : NatIndex Γ d) :
    (LocalAssignment.castTarget (LocalAssignment.substOrdinary (values.lift rfl) (Environment.single index))
      (target.weakenNat_instantiate index) : LocalAssignment (source.weakenNat.subst (Environment.single index)) target) =
      @LocalAssignment.castSource Γ d source (source.weakenNat.subst (Environment.single index)) target
        values (source.weakenNat_instantiate index).symm := by
  funext family name
  obtain ⟨underFamily, underName, specializedType, mapsThroughCut⟩ :=
    LocalVar.exists_mapped (Family.subst (Environment.single index)) source.weakenNat name
  subst family
  have found : underName.map (Family.subst (Environment.single index)) = name := eq_of_heq mapsThroughCut
  subst name
  obtain ⟨oldFamily, old, weakenedType, mapsThroughBinder⟩ :=
    LocalVar.exists_mapped Family.weakenNat source underName
  subst underFamily
  have found : old.map Family.weakenNat = underName := eq_of_heq mapsThroughBinder
  subst underName
  let mapped := (old.map Family.weakenNat).map (Family.subst (Environment.single index))
  let recovered := mapped.castContext (source.weakenNat_instantiate index)
  have types : oldFamily.weakenNat.subst (Environment.single index) = oldFamily :=
    oldFamily.weakenNat_instantiate index
  have names : HEq recovered old := by
    apply LocalVar.heq_of_position rfl types
    dsimp only [recovered, mapped]
    erw [LocalVar.castContext_position,
      LocalVar.map_position (Family.subst (Environment.single index)) (old.map Family.weakenNat),
      LocalVar.map_position Family.weakenNat old]
  have computed : LocalAssignment.substOrdinary (values.lift rfl) (Environment.single index) mapped =
      ((values old).substOrdinary natWeakening).substOrdinary (Environment.single index) := by
    unfold mapped
    erw [LocalAssignment.substOrdinary_map (values.lift rfl) (Environment.single index) (old.map Family.weakenNat),
      LocalAssignment.lift_map values old]
    rfl
  apply eq_of_heq
  change HEq ((LocalAssignment.substOrdinary (values.lift rfl) (Environment.single index) mapped).castContext
    (target.weakenNat_instantiate index)) (values recovered)
  exact (LocalTerm.castContext_heq _ _).trans ((heq_of_eq computed).trans
    ((weaken_single (values old) index).trans (values.at_heq types names).symm))

theorem LocalTerm.headCut_substLocals {source target : LocalContext Γ d} {family : Family (.nat :: Γ) d}
    (body : LocalTerm (.nat :: Γ) d source.weakenNat family)
    (index : NatIndex Γ d) (values : LocalAssignment source target) :
    (body.headCut index).substLocals values = (body.substLocals (values.lift rfl)).headCut index := by
  unfold LocalTerm.headCut
  erw [LocalTerm.substLocals_castSource, LocalTerm.substOrdinary_substLocals,
    ← LocalTerm.substLocals_castTarget, LocalAssignment.lift_instantiate_cast]

theorem LocalTerm.lamOf_headCut_substLocals {source target : LocalContext Γ d}
    {lifted : LocalContext (.nat :: Γ) d} {body : Family (.nat :: Γ) d} {result : Family Γ d}
    (value : LocalTerm (.nat :: Γ) d lifted body) (extension : source.weakenNat = lifted)
    (index : NatIndex Γ d) (cut : body.instantiate index = result) (values : LocalAssignment source target) :
    (((value.castContext extension.symm).headCut index).castFamily cut).substLocals values =
      ((value.substLocals (values.lift extension)).headCut index).castFamily cut := by
  cases extension
  cases cut
  exact value.headCut_substLocals index values

/-- Every local contextual contraction survives arbitrary typed local
    substitution as a single contraction. -/
theorem LocalContextStep.substLocals {source target : LocalContext Γ d} {left right : LocalTerm Γ d source family}
    (step : LocalContextStep left right) (values : LocalAssignment source target) :
    LocalContextStep (left.substLocals values) (right.substLocals values) := by
  induction step with
  | beta body extension index cut =>
    rw [LocalTerm.lamOf_headCut_substLocals body extension index cut values]
    exact .beta (body.substLocals (values.lift extension)) rfl index cut
  | replicateZero length guard value => exact .replicateZero length guard (value.substLocals values)
  | replicateSucc length value => exact .replicateSucc length (value.substLocals values)
  | headCons first rest => exact .headCons (first.substLocals values) (rest.substLocals values)
  | tailCons first rest => exact .tailCons (first.substLocals values) (rest.substLocals values)
  | inherited step => exact .inherited step
  | lamOf extension step ih => exact .lamOf rfl (ih (values.lift extension))
  | appOf index cut step ih => exact .appOf index cut (ih values)
  | replicate length step ih => exact .replicate length (ih values)
  | consHead rest step ih => exact .consHead (rest.substLocals values) (ih values)
  | consTail first step ih => exact .consTail (first.substLocals values) (ih values)
  | head step ih => exact .head (ih values)
  | tail step ih => exact .tail (ih values)

theorem localContextSteps_substLocals {source target : LocalContext Γ d} {left right : LocalTerm Γ d source family}
    (path : LocalContextSteps left right) (values : LocalAssignment source target) :
    LocalContextSteps (left.substLocals values) (right.substLocals values) :=
  path.lift (fun term => term.substLocals values) (fun move => .single (move.substLocals values))

theorem normalizeLocalContext_substLocals {source target : LocalContext Γ d}
    (term : LocalTerm Γ d source family) (values : LocalAssignment source target) :
    (normalizeLocalContext (term.substLocals values)).result =
      (normalizeLocalContext ((normalizeLocalContext term).result.substLocals values)).result :=
  localContextSteps_normalForms_eq (localContextSteps_substLocals (normalizeLocalContext term).reached values)

theorem normalizeLocalContext_substLocals_noRerun_iff {source target : LocalContext Γ d}
    (term : LocalTerm Γ d source family) (values : LocalAssignment source target) :
    (normalizeLocalContext (term.substLocals values)).result = (normalizeLocalContext term).result.substLocals values ↔
      nextLocalContextStep ((normalizeLocalContext term).result.substLocals values) = none := by
  constructor
  · intro same
    apply (nextLocalContextStep_none_iff _).mpr
    rw [← same]
    exact (normalizeLocalContext (term.substLocals values)).normal
  · intro noStep
    rw [normalizeLocalContext_substLocals]
    exact normalizeLocalContext_eq_of_normal _ ((nextLocalContextStep_none_iff _).mp noStep)

namespace Examples

private def constantNatFamily : Family [] 0 := .piNat (.base .nat)

private def neutralApplication : LocalTerm [] 0 [constantNatFamily] (.base .nat) :=
  (LocalTerm.var .here).app natZero

private def normalIdentity : LocalTerm [] 0 [] constantNatFamily :=
  .lam (.inherited (.base (.var .here)))

example : nextLocalContextStep neutralApplication = none := rfl
example : nextLocalContextStep normalIdentity = none := rfl

-- A normal dependent function replaces a neutral head and exposes a cut.
#guard (nextLocalContextStep (neutralApplication.substLocals (LocalAssignment.single normalIdentity))).isSome

end Examples

end NatCubical.DependentVectors
