import CubicalLocalConfluence

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment)

theorem LocalTerm.reindex_castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d ctx type) (same : ctx = next) (sub : CubeSub d e) :
    (term.castContext same).reindex sub =
      (term.reindex sub).castContext (congrArg (fun c => c.reindex sub) same) := by
  cases same
  rfl

theorem LocalTerm.reindex_castFamily {ctx : LocalContext Γ d} {first next : Family Γ d}
    (term : LocalTerm Γ d ctx first) (same : first = next) (sub : CubeSub d e) :
    (term.castFamily same).reindex sub =
      (term.reindex sub).castFamily (congrArg (Family.reindex sub) same) := by
  cases same
  rfl

private theorem reindexSingle (sub : CubeSub d e) (index : NatIndex Γ d) :
    (reindexEnv sub (Environment.single index) : Environment (.nat :: Γ) Γ e) =
      @Environment.single Γ e .nat (index.reindex sub) := by
  funext type name
  cases name <;> rfl

/-- Closing a bound index commutes with De Morgan substitution after
    identifying the weakened telescope and instantiated family. -/
theorem LocalTerm.headCut_reindex {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d) (sub : CubeSub d e) :
    HEq ((value.headCut index).reindex sub)
      (((value.reindex sub).castContext (ctx.weakenNat_reindex sub)).headCut (index.reindex sub)) := by
  unfold LocalTerm.headCut
  erw [LocalTerm.reindex_castContext, LocalTerm.substOrdinary_castContext]
  refine (LocalTerm.castContext_heq _ _).trans ?_
  have middle := value.reindex_substOrdinary (Environment.single index) sub
  rw [reindexSingle sub index] at middle
  exact middle.trans (((LocalTerm.castContext_heq _ _).trans (LocalTerm.castContext_heq _ _)).symm)

theorem LocalTerm.headCut_reindex_cast {ctx : LocalContext Γ d} {body : Family (.nat :: Γ) d}
    (value : LocalTerm (.nat :: Γ) d ctx.weakenNat body) (index : NatIndex Γ d) (sub : CubeSub d e) :
    ((value.headCut index).reindex sub).castFamily (body.instantiate_reindex index sub) =
      ((value.reindex sub).castContext (ctx.weakenNat_reindex sub)).headCut (index.reindex sub) :=
  eq_of_heq ((LocalTerm.castFamily_heq _ _).trans (value.headCut_reindex index sub))

theorem LocalTerm.lamOf_headCut_reindex {ctx : LocalContext Γ d}
    {lifted : LocalContext (.nat :: Γ) d} {body : Family (.nat :: Γ) d} {result : Family Γ d}
    (value : LocalTerm (.nat :: Γ) d lifted body) (extension : ctx.weakenNat = lifted)
    (index : NatIndex Γ d) (cut : body.instantiate index = result) (sub : CubeSub d e) :
    (((value.castContext extension.symm).headCut index).castFamily cut).reindex sub =
      (((value.reindex sub).castContext
          (((ctx.weakenNat_reindex sub).symm.trans
            (congrArg (fun sourceContext => sourceContext.reindex sub) extension)).symm)).headCut
        (index.reindex sub)).castFamily
          ((body.instantiate_reindex index sub).symm.trans (congrArg (Family.reindex sub) cut)) := by
  cases extension
  cases cut
  exact eq_of_heq ((value.headCut_reindex index sub).trans (LocalTerm.castFamily_heq _ _).symm)

/-- Every local reduction transports through arbitrary De Morgan substitution. -/
theorem LocalContextStep.reindex {left right : LocalTerm Γ d ctx type} (step : LocalContextStep left right)
    (sub : CubeSub d e) :
    LocalContextStep (left.reindex sub) (right.reindex sub) := by
  induction step with
  | beta value extension index cut =>
    rw [LocalTerm.lamOf_headCut_reindex value extension index cut sub]
    exact .beta (value.reindex sub) _ (index.reindex sub) _
  | replicateZero length guard value =>
    exact .replicateZero (length.reindex sub)
      ((natZero_reindex sub).symm.trans (congrArg (fun term => term.reindex sub) guard)) (value.reindex sub)
  | replicateSucc length value => exact .replicateSucc (length.reindex sub) (value.reindex sub)
  | headCons first rest => exact .headCons (first.reindex sub) (rest.reindex sub)
  | tailCons first rest => exact .tailCons (first.reindex sub) (rest.reindex sub)
  | inherited step => exact .inherited (step.reindex sub)
  | lamOf extension step ih => exact .lamOf _ (ih sub)
  | appOf index cut step ih => exact .appOf _ _ (ih sub)
  | replicate length step ih => exact .replicate _ (ih sub)
  | consHead rest step ih => exact .consHead _ (ih sub)
  | consTail first step ih => exact .consTail _ (ih sub)
  | head step ih => exact .head (ih sub)
  | tail step ih => exact .tail (ih sub)

theorem localContextSteps_reindex {left right : LocalTerm Γ d ctx type} (path : LocalContextSteps left right)
    (sub : CubeSub d e) : LocalContextSteps (left.reindex sub) (right.reindex sub) := by
  induction path with
  | refl term => exact .refl (term.reindex sub)
  | more step _ ih => exact .more (step.reindex sub) ih

theorem normalizeLocalContext_reindex (term : LocalTerm Γ d ctx type) (sub : CubeSub d e) :
    (normalizeLocalContext (term.reindex sub)).result =
      (normalizeLocalContext ((normalizeLocalContext term).result.reindex sub)).result :=
  localContextSteps_normalForms_eq (localContextSteps_reindex (normalizeLocalContext term).reached sub)

theorem LocalTerm.reindex_substOrdinary_cast (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d)
    (sub : CubeSub d e) :
    LocalTerm.castFamily (Family.reindex_subst type env sub)
      (((term.substOrdinary env).reindex sub).castContext (LocalContext.reindex_subst ctx env sub)) =
        (term.reindex sub).substOrdinary (reindexEnv sub env) :=
  eq_of_heq ((LocalTerm.castFamily_heq _ _).trans
    ((LocalTerm.castContext_heq _ _).trans (term.reindex_substOrdinary env sub)))

theorem normalizeLocalContext_castContext {ctx next : LocalContext Γ d} {type : Family Γ d}
    (term : LocalTerm Γ d ctx type) (same : ctx = next) :
    (normalizeLocalContext (term.castContext same)).result = (normalizeLocalContext term).result.castContext same := by
  cases same
  rfl

theorem normalizeLocalContext_castFamily {ctx : LocalContext Γ d} {first next : Family Γ d}
    (term : LocalTerm Γ d ctx first) (same : first = next) :
    (normalizeLocalContext (term.castFamily same)).result = (normalizeLocalContext term).result.castFamily same := by
  cases same
  rfl

/-- Reindexing and ordinary substitution have the same normal form after
    the exact telescope and family transports. -/
theorem normalizeLocalContext_reindex_substOrdinary (term : LocalTerm Γ d ctx type) (env : Environment Γ Δ d)
    (sub : CubeSub d e) :
    LocalTerm.castFamily (Family.reindex_subst type env sub)
      ((normalizeLocalContext ((term.substOrdinary env).reindex sub)).result.castContext
        (LocalContext.reindex_subst ctx env sub)) =
        (normalizeLocalContext
          ((normalizeLocalContext (term.reindex sub)).result.substOrdinary (reindexEnv sub env))).result := by
  rw [← normalizeLocalContext_castContext, ← normalizeLocalContext_castFamily,
    term.reindex_substOrdinary_cast env sub, normalizeLocalContext_substOrdinary]

/-- Reindex a dependent assignment at each original hypothesis position. -/
def LocalAssignment.reindex {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (sub : CubeSub d e) : LocalAssignment (source.reindex sub) (target.reindex sub) :=
  fun {_} name =>
    let ⟨_, old, same⟩ := LocalVar.unmap (Family.reindex sub) source name
    ((values old).reindex sub).castFamily same

theorem LocalAssignment.reindex_map {source target : LocalContext Γ d} (values : LocalAssignment source target)
    (sub : CubeSub d e) (name : LocalVar source family) :
    values.reindex sub (name.map (Family.reindex sub)) = (values name).reindex sub := by
  let applyValue (data : Σ old : Family Γ d,
      { original : LocalVar source old // old.reindex sub = family.reindex sub }) :
      LocalTerm Γ e (target.reindex sub) (family.reindex sub) :=
    ((values data.2.val).reindex sub).castFamily data.2.property
  exact congrArg applyValue (LocalVar.unmap_map (Family.reindex sub) name)

def LocalAssignment.castTarget {source target next : LocalContext Γ d} (values : LocalAssignment source target)
    (same : target = next) : LocalAssignment source next :=
  fun {_} name => (values name).castContext same

theorem LocalTerm.substLocals_castTarget {source target next : LocalContext Γ d}
    (term : LocalTerm Γ d source family) (values : LocalAssignment source target) (same : target = next) :
    term.substLocals (values.castTarget same) = (term.substLocals values).castContext same := by
  cases same
  rfl

theorem LocalVar.castContext_position {first next : LocalContext Γ d}
    (name : LocalVar first family) (same : first = next) :
    (name.castContext same).position = name.position := by
  cases same
  rfl

private theorem LocalVar.unmap_position (mapFamily : Family Γ d → Family Δ e) (ctx : LocalContext Γ d)
    {family : Family Δ e} (name : LocalVar (ctx.map mapFamily) family) :
    (LocalVar.unmap mapFamily ctx name).2.val.position = name.position := by
  induction ctx with
  | nil => cases name
  | cons first rest ih =>
    cases name with
    | here => rfl
    | there old => exact congrArg Nat.succ (ih old)

theorem LocalVar.exists_mapped (mapFamily : Family Γ d → Family Δ e) (ctx : LocalContext Γ d)
    {family : Family Δ e} (name : LocalVar (ctx.map mapFamily) family) :
    ∃ oldFamily, ∃ old : LocalVar ctx oldFamily, mapFamily oldFamily = family ∧ HEq (old.map mapFamily) name := by
  let data := LocalVar.unmap mapFamily ctx name
  refine ⟨data.1, data.2.val, data.2.property, ?_⟩
  apply LocalVar.heq_of_position rfl data.2.property
  rw [LocalVar.map_position]
  exact LocalVar.unmap_position mapFamily ctx name

theorem LocalAssignment.lift_at_mapped {source target : LocalContext Γ d}
    {under : LocalContext (.nat :: Γ) d} (values : LocalAssignment source target)
    (extension : source.weakenNat = under) (name : LocalVar source family) :
    values.lift extension ((name.map Family.weakenNat).castContext extension) =
      (values name).substOrdinary natWeakening := by
  cases extension
  exact values.lift_map name

theorem LocalAssignment.at_heq {source target : LocalContext Γ d} (values : LocalAssignment source target)
    {a b : Family Γ d} (types : a = b) {first : LocalVar source a} {next : LocalVar source b}
    (names : HEq first next) : HEq (values first) (values next) := by
  cases types
  cases names
  rfl

theorem LocalAssignment.reindex_lift_cast {source target : LocalContext Γ d}
    {under : LocalContext (.nat :: Γ) d} (values : LocalAssignment source target)
    (extension : source.weakenNat = under) (sub : CubeSub d e) :
    (LocalAssignment.castTarget (LocalAssignment.reindex (values.lift extension) sub) (target.weakenNat_reindex sub) :
      LocalAssignment (under.reindex sub) (target.reindex sub).weakenNat) =
        @LocalAssignment.lift Γ e (source.reindex sub) (target.reindex sub) (under.reindex sub)
          (values.reindex sub)
          (((source.weakenNat_reindex sub).symm.trans
            (congrArg (fun sourceContext => sourceContext.reindex sub) extension))) := by
  cases extension
  funext family name
  obtain ⟨underFamily, underName, reindexedType, mapsThroughCube⟩ :=
    LocalVar.exists_mapped (Family.reindex sub) source.weakenNat name
  subst family
  have found : underName.map (Family.reindex sub) = name := eq_of_heq mapsThroughCube
  subst name
  obtain ⟨oldFamily, old, weakenedType, mapsThroughBinder⟩ :=
    LocalVar.exists_mapped Family.weakenNat source underName
  subst underFamily
  have found : old.map Family.weakenNat = underName := eq_of_heq mapsThroughBinder
  subst underName
  let earlier := (old.map Family.weakenNat).map (Family.reindex sub)
  let after := old.map (Family.reindex sub)
  let extension : (source.reindex sub).weakenNat = source.weakenNat.reindex sub :=
    (source.weakenNat_reindex sub).symm
  let lifted := (after.map Family.weakenNat).castContext extension
  let assignment : LocalAssignment (source.weakenNat.reindex sub) (target.reindex sub).weakenNat :=
    LocalAssignment.lift (values.reindex sub) extension
  have types := oldFamily.weakenNat_reindex sub
  have names : HEq earlier lifted := by
    apply LocalVar.heq_of_position rfl types
    dsimp only [earlier, lifted, after]
    erw [LocalVar.castContext_position]
    erw [LocalVar.map_position (Family.reindex sub) (old.map Family.weakenNat),
      LocalVar.map_position Family.weakenNat old,
      LocalVar.map_position Family.weakenNat (old.map (Family.reindex sub)),
      LocalVar.map_position (Family.reindex sub) old]
  have computedLeft : (LocalAssignment.reindex (values.lift rfl) sub) earlier =
      ((values old).substOrdinary natWeakening).reindex sub := by
    unfold earlier
    erw [LocalAssignment.reindex_map (values.lift rfl) sub (old.map Family.weakenNat),
      LocalAssignment.lift_map values old]
    rfl
  have computedRight : assignment lifted = ((values old).reindex sub).substOrdinary natWeakening := by
    unfold assignment lifted after
    erw [LocalAssignment.lift_at_mapped (values.reindex sub) extension after,
      LocalAssignment.reindex_map values sub old]
  have acrossActions : HEq ((values old).substOrdinary natWeakening |>.reindex sub)
      (((values old).reindex sub).substOrdinary natWeakening) :=
    (values old).reindex_substOrdinary natWeakening sub
  apply eq_of_heq
  change HEq (((LocalAssignment.reindex (values.lift rfl) sub) earlier).castContext (target.weakenNat_reindex sub))
    (assignment earlier)
  exact (LocalTerm.castContext_heq _ _).trans ((heq_of_eq computedLeft).trans
    (acrossActions.trans ((heq_of_eq computedRight).symm.trans (assignment.at_heq types names).symm)))

private theorem lamOf_eq_castContext {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    {family : Family (.nat :: Γ) d} (body : LocalTerm (.nat :: Γ) d lifted family)
    (extension : ctx.weakenNat = lifted) :
    LocalTerm.lamOf body extension = LocalTerm.lam (body.castContext extension.symm) := by
  cases extension
  rfl

/-- Cube substitution commutes literally with replacing arbitrary local
    vector and dependent function hypotheses by a typed assignment. -/
theorem LocalTerm.reindex_substLocals {source target : LocalContext Γ d} (term : LocalTerm Γ d source family)
    (values : LocalAssignment source target) (sub : CubeSub d e) :
    (term.substLocals values).reindex sub = (term.reindex sub).substLocals (values.reindex sub) := by
  induction term with
  | inherited term => rfl
  | var name => exact (values.reindex_map sub name).symm
  | cons first rest ihFirst ihRest =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex]
    erw [ihFirst values sub, ihRest values sub]
    rfl
  | head value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex]
    erw [ih values sub]
    rfl
  | tail value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex]
    erw [ih values sub]
    rfl
  | replicate length value ih =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex]
    erw [ih values sub]
    rfl
  | appOf function index cut ih =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex]
    erw [ih values sub]
    rfl
  | lamOf body extension ih =>
    simp only [LocalTerm.substLocals, LocalTerm.reindex, LocalTerm.lam]
    rw [lamOf_eq_castContext]
    apply congrArg LocalTerm.lam
    rw [ih (values.lift extension) sub, ← LocalTerm.substLocals_castTarget,
      LocalAssignment.reindex_lift_cast]

theorem LocalAssignment.reindex_single {ctx : LocalContext Γ d} {head : Family Γ d}
    (argument : LocalTerm Γ d ctx head) (sub : CubeSub d e) :
    (LocalAssignment.reindex (LocalAssignment.single argument) sub :
      LocalAssignment (head.reindex sub :: ctx.reindex sub) (ctx.reindex sub)) =
        @LocalAssignment.single Γ e (ctx.reindex sub) (head.reindex sub) (argument.reindex sub) := by
  funext family name
  obtain ⟨oldFamily, origin, types, mapped⟩ := LocalVar.exists_mapped (Family.reindex sub) (head :: ctx) name
  subst family
  have same := eq_of_heq mapped
  subst name
  erw [LocalAssignment.reindex_map (LocalAssignment.single argument) sub origin]
  cases origin <;> rfl

theorem LocalTerm.cutLocal_reindex {ctx : LocalContext Γ d} {head family : Family Γ d}
    (body : LocalTerm Γ d (head :: ctx) family) (argument : LocalTerm Γ d ctx head) (sub : CubeSub d e) :
    (body.cutLocal argument).reindex sub = (body.reindex sub).cutLocal (argument.reindex sub) := by
  unfold LocalTerm.cutLocal
  erw [LocalTerm.reindex_substLocals, LocalAssignment.reindex_single]
  rfl

end NatCubical.DependentVectors
