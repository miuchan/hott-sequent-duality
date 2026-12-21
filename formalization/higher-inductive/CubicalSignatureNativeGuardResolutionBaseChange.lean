import CubicalSignatureNativeGuardResolutionAdjunction
import CubicalSignatureNativeResolutionLocalization

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixArityLimits (pullback left right square lift)
open SignatureNativeResolutionLocalization (reindex)
open SignatureNativeGuardResolutionExtension (extend evaluateGuard fullParameter guarded)
open SignatureNativeGuardResolutionAdjunction
  (guardAlong lower LocalLift transpose untranspose untranspose_transpose transpose_untranspose
    localPrecompose globalPrecompose untranspose_precompose transpose_precompose)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- A strict morphism over the specified original argument. -/
abbrev Lift {S W : Shape P} (resolution : Resolution S) (over : Morphism W S) :=
  {value : Morphism W resolution.arity // value.thenMap resolution.toArgument = over}

namespace Lift

variable {S T W R : Shape P} (resolution : Resolution S)

def id : Lift resolution resolution.toArgument := ⟨Morphism.id _, rfl⟩

def precompose {over : Morphism W S} (chosen : Lift resolution over) (before : Morphism R W) :
    Lift resolution (before.thenMap over) :=
  ⟨before.thenMap chosen.val, congrArg before.thenMap chosen.property⟩

variable (change : Morphism T S) (over : Morphism W T)

/-- The literal resolution pullback pairs the old lift and its new argument. -/
def pull (chosen : Lift resolution (over.thenMap change)) : Lift (reindex resolution change) over :=
  ⟨lift change resolution.toArgument over chosen.val
    (fun X => (congrArg (fun arrow => arrow.map X) chosen.property).symm), rfl⟩

def drop (chosen : Lift (reindex resolution change) over) : Lift resolution (over.thenMap change) :=
  ⟨chosen.val.thenMap (right change resolution.toArgument), by
    apply Morphism.ext
    funext X
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => arrow.apply ((chosen.val.map X).apply point))
      (square change resolution.toArgument X).symm).trans
      (congrArg (change.map X).apply (congrArg (fun arrow => (arrow.map X).apply point) chosen.property))⟩

theorem drop_pull (chosen : Lift resolution (over.thenMap change)) :
    drop resolution change over (pull resolution change over chosen) = chosen :=
  Subtype.ext rfl

theorem pull_drop (chosen : Lift (reindex resolution change) over) :
    pull resolution change over (drop resolution change over chosen) = chosen := by
  apply Subtype.ext
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (congrArg (fun arrow => (arrow.map X).apply point) chosen.property).symm rfl)

theorem pull_precompose (chosen : Lift resolution (over.thenMap change)) (before : Morphism R W) :
    pull resolution change (before.thenMap over) (precompose resolution chosen before) =
      precompose (reindex resolution change) (pull resolution change over chosen) before :=
  Subtype.ext rfl

theorem drop_precompose (chosen : Lift (reindex resolution change) over) (before : Morphism R W) :
    drop resolution change (before.thenMap over) (precompose (reindex resolution change) chosen before) =
      precompose resolution (drop resolution change over chosen) before :=
  Subtype.ext rfl

end Lift

variable {S T : Shape P} (parameter : Morphism S (external P K))
  (face : CofibrantParameterFace Cofibrations.original K)
  (localResolution : Resolution (guardShape S parameter face)) (change : Morphism T S)

abbrev changedLocal := reindex localResolution (lower parameter face change)

abbrev fresh := extend (change.thenMap parameter) face (changedLocal parameter face localResolution change)

abbrev pulled := reindex (extend parameter face localResolution) change

private theorem guard_chain {W : Shape P} (over : Morphism W T) :
    (lower (change.thenMap parameter) face over).thenMap (lower parameter face change) =
      lower parameter face (over.thenMap change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

section LocalComparison

variable {W : Shape P} (over : Morphism W T)

private def dropLocal (chosen : LocalLift (change.thenMap parameter) face over
    (changedLocal parameter face localResolution change)) :
    LocalLift parameter face (over.thenMap change) localResolution :=
  let original := Lift.drop localResolution (lower parameter face change) (lower (change.thenMap parameter) face over) chosen
  ⟨original.val, original.property.trans (guard_chain parameter face change over)⟩

private def pullLocal (chosen : LocalLift parameter face (over.thenMap change) localResolution) :
    LocalLift (change.thenMap parameter) face over (changedLocal parameter face localResolution change) :=
  Lift.pull localResolution (lower parameter face change) (lower (change.thenMap parameter) face over)
    ⟨chosen.val, chosen.property.trans (guard_chain parameter face change over).symm⟩

private theorem drop_pull_local (chosen : LocalLift parameter face (over.thenMap change) localResolution) :
    dropLocal parameter face localResolution change over (pullLocal parameter face localResolution change over chosen) =
      chosen :=
  Subtype.ext rfl

private theorem pull_drop_local (chosen : LocalLift (change.thenMap parameter) face over
    (changedLocal parameter face localResolution change)) :
    pullLocal parameter face localResolution change over (dropLocal parameter face localResolution change over chosen) =
      chosen :=
  Lift.pull_drop _ _ _ chosen

variable {R : Shape P} (before : Morphism R W)

private theorem dropLocal_precompose (chosen : LocalLift (change.thenMap parameter) face over
    (changedLocal parameter face localResolution change)) :
    dropLocal parameter face localResolution change (before.thenMap over)
      (localPrecompose (change.thenMap parameter) face over (changedLocal parameter face localResolution change) before chosen) =
    localPrecompose parameter face (over.thenMap change) localResolution before
      (dropLocal parameter face localResolution change over chosen) :=
  Subtype.ext rfl

private theorem pullLocal_precompose (chosen : LocalLift parameter face (over.thenMap change) localResolution) :
    pullLocal parameter face localResolution change (before.thenMap over)
      (localPrecompose parameter face (over.thenMap change) localResolution before chosen) =
    localPrecompose (change.thenMap parameter) face over (changedLocal parameter face localResolution change) before
      (pullLocal parameter face localResolution change over chosen) :=
  Subtype.ext rfl

end LocalComparison

section FullComparison

variable {W : Shape P} (over : Morphism W T)

/-- Read a lift into the freshly extended arity as a lift into the
    pullback of the original extension. -/
def toPullback (chosen : Lift (fresh parameter face localResolution change) over) :
    Lift (pulled parameter face localResolution change) over :=
  Lift.pull (extend parameter face localResolution) change over
    (transpose parameter face (over.thenMap change) localResolution
      (dropLocal parameter face localResolution change over
        (untranspose (change.thenMap parameter) face over (changedLocal parameter face localResolution change) chosen)))

/-- Recover the fresh guarded table by transposing the old guarded read
    together with the literal new local pullback coordinate. -/
def fromPullback (chosen : Lift (pulled parameter face localResolution change) over) :
    Lift (fresh parameter face localResolution change) over :=
  transpose (change.thenMap parameter) face over (changedLocal parameter face localResolution change)
    (pullLocal parameter face localResolution change over
      (untranspose parameter face (over.thenMap change) localResolution
        (Lift.drop (extend parameter face localResolution) change over chosen)))

theorem from_to (chosen : Lift (fresh parameter face localResolution change) over) :
    fromPullback parameter face localResolution change over (toPullback parameter face localResolution change over chosen) =
      chosen := by
  let old := extend parameter face localResolution
  let localNew := changedLocal parameter face localResolution change
  let actual := untranspose (change.thenMap parameter) face over localNew chosen
  let restricted := dropLocal parameter face localResolution change over actual
  let rebuilt := transpose parameter face (over.thenMap change) localResolution restricted
  let pullGuard := pullLocal parameter face localResolution change over
  let nameNew := transpose (change.thenMap parameter) face over localNew
  let evaluateOld := untranspose parameter face (over.thenMap change) localResolution
  have first := congrArg (fun choice : Lift old (over.thenMap change) => nameNew (pullGuard (evaluateOld choice)))
    (Lift.drop_pull old change over rebuilt)
  have second := congrArg (fun choice => nameNew (pullGuard choice))
    (untranspose_transpose parameter face (over.thenMap change) localResolution restricted)
  have third := congrArg nameNew (pull_drop_local parameter face localResolution change over actual)
  exact first.trans (second.trans (third.trans
    (transpose_untranspose (change.thenMap parameter) face over localNew chosen)))

theorem to_from (chosen : Lift (pulled parameter face localResolution change) over) :
    toPullback parameter face localResolution change over (fromPullback parameter face localResolution change over chosen) =
      chosen := by
  let old := extend parameter face localResolution
  let localNew := changedLocal parameter face localResolution change
  let actual := Lift.drop old change over chosen
  let guarded := untranspose parameter face (over.thenMap change) localResolution actual
  let restricted := pullLocal parameter face localResolution change over guarded
  let dropGuard := dropLocal parameter face localResolution change over
  let nameOld := transpose parameter face (over.thenMap change) localResolution
  let pair := Lift.pull old change over
  have first := congrArg (fun choice => pair (nameOld (dropGuard choice)))
    (untranspose_transpose (change.thenMap parameter) face over localNew restricted)
  have second := congrArg (fun choice => pair (nameOld choice))
    (drop_pull_local parameter face localResolution change over guarded)
  have third := congrArg pair (transpose_untranspose parameter face (over.thenMap change) localResolution actual)
  exact first.trans (second.trans (third.trans (Lift.pull_drop old change over chosen)))

variable {R : Shape P} (before : Morphism R W)

theorem toPullback_precompose (chosen : Lift (fresh parameter face localResolution change) over) :
    toPullback parameter face localResolution change (before.thenMap over) (Lift.precompose _ chosen before) =
      Lift.precompose _ (toPullback parameter face localResolution change over chosen) before := by
  let old := extend parameter face localResolution
  let localNew := changedLocal parameter face localResolution change
  let actual := untranspose (change.thenMap parameter) face over localNew chosen
  let named := dropLocal parameter face localResolution change over actual
  let restrictGuard := dropLocal parameter face localResolution change (before.thenMap over)
  let nameOld := transpose parameter face ((before.thenMap over).thenMap change) localResolution
  let pair := Lift.pull old change (before.thenMap over)
  have first := congrArg restrictGuard
    (untranspose_precompose (change.thenMap parameter) face over localNew before chosen)
  have second := dropLocal_precompose parameter face localResolution change over before actual
  have third := transpose_precompose parameter face (over.thenMap change) localResolution before named
  have ready := (congrArg nameOld (first.trans second)).trans third
  exact (congrArg pair ready).trans (Lift.pull_precompose old change over
    (transpose parameter face (over.thenMap change) localResolution named) before)

theorem fromPullback_precompose (chosen : Lift (pulled parameter face localResolution change) over) :
    fromPullback parameter face localResolution change (before.thenMap over) (Lift.precompose _ chosen before) =
      Lift.precompose _ (fromPullback parameter face localResolution change over chosen) before := by
  let old := extend parameter face localResolution
  let localNew := changedLocal parameter face localResolution change
  let actual := Lift.drop old change over chosen
  let guarded := untranspose parameter face (over.thenMap change) localResolution actual
  let restrictGuard := pullLocal parameter face localResolution change (before.thenMap over)
  let nameNew := transpose (change.thenMap parameter) face (before.thenMap over) localNew
  let evaluateOld := untranspose parameter face ((before.thenMap over).thenMap change) localResolution
  have first := congrArg evaluateOld (Lift.drop_precompose old change over chosen before)
  have second := untranspose_precompose parameter face (over.thenMap change) localResolution before actual
  have third := pullLocal_precompose parameter face localResolution change over before guarded
  have ready := (congrArg restrictGuard (first.trans second)).trans third
  exact (congrArg nameNew ready).trans (transpose_precompose (change.thenMap parameter) face over localNew before
    (pullLocal parameter face localResolution change over guarded))

end FullComparison

/-- Beck–Chevalley forward map, as a strict evaluated morphism over the
    changed original argument. -/
def forward : Morphism (fresh parameter face localResolution change).arity (pulled parameter face localResolution change).arity :=
  (toPullback parameter face localResolution change _ (Lift.id (fresh parameter face localResolution change))).val

/-- Beck–Chevalley reverse map, retaining the same guarded choices. -/
def backward : Morphism (pulled parameter face localResolution change).arity (fresh parameter face localResolution change).arity :=
  (fromPullback parameter face localResolution change _ (Lift.id (pulled parameter face localResolution change))).val

theorem forward_over :
    (forward parameter face localResolution change).thenMap (pulled parameter face localResolution change).toArgument =
      (fresh parameter face localResolution change).toArgument :=
  (toPullback parameter face localResolution change _ (Lift.id (fresh parameter face localResolution change))).property

theorem backward_over :
    (backward parameter face localResolution change).thenMap (fresh parameter face localResolution change).toArgument =
      (pulled parameter face localResolution change).toArgument :=
  (fromPullback parameter face localResolution change _ (Lift.id (pulled parameter face localResolution change))).property

section Represent

variable {W : Shape P} (over : Morphism W T)

private theorem reads_forward (chosen : Lift (fresh parameter face localResolution change) over) :
    (toPullback parameter face localResolution change over chosen).val =
      chosen.val.thenMap (forward parameter face localResolution change) := by
  rcases chosen with ⟨map, fits⟩
  subst over
  exact congrArg Subtype.val (toPullback_precompose parameter face localResolution change _ map
    (Lift.id (fresh parameter face localResolution change)))

private theorem reads_backward (chosen : Lift (pulled parameter face localResolution change) over) :
    (fromPullback parameter face localResolution change over chosen).val =
      chosen.val.thenMap (backward parameter face localResolution change) := by
  rcases chosen with ⟨map, fits⟩
  subst over
  exact congrArg Subtype.val (fromPullback_precompose parameter face localResolution change _ map
    (Lift.id (pulled parameter face localResolution change)))

end Represent

theorem forward_backward :
    (forward parameter face localResolution change).thenMap (backward parameter face localResolution change) =
      Morphism.id (fresh parameter face localResolution change).arity :=
  (reads_backward parameter face localResolution change _
    (toPullback parameter face localResolution change _ (Lift.id (fresh parameter face localResolution change)))).symm.trans
      (congrArg Subtype.val (from_to parameter face localResolution change _
        (Lift.id (fresh parameter face localResolution change))))

theorem backward_forward :
    (backward parameter face localResolution change).thenMap (forward parameter face localResolution change) =
      Morphism.id (pulled parameter face localResolution change).arity :=
  (reads_forward parameter face localResolution change _
    (fromPullback parameter face localResolution change _ (Lift.id (pulled parameter face localResolution change)))).symm.trans
      (congrArg Subtype.val (to_from parameter face localResolution change _
        (Lift.id (pulled parameter face localResolution change))))

section GuardedRead

private abbrev freshIdentity := Lift.id (fresh parameter face localResolution change)

private abbrev oldLift :=
  Lift.drop (extend parameter face localResolution) change (fresh parameter face localResolution change).toArgument
    (toPullback parameter face localResolution change _ (freshIdentity parameter face localResolution change))

/-- The forward comparison followed by the old full projection. -/
abbrev oldProjection : Morphism (fresh parameter face localResolution change).arity (extend parameter face localResolution).arity :=
  (forward parameter face localResolution change).thenMap
    (right change (extend parameter face localResolution).toArgument)

theorem oldProjection_over :
    (oldProjection parameter face localResolution change).thenMap (extend parameter face localResolution).toArgument =
      (fresh parameter face localResolution change).toArgument.thenMap change :=
  (oldLift parameter face localResolution change).property

/-- The strict forward comparison on the actual original guard. -/
def forwardGuard : Morphism (guarded (change.thenMap parameter) face (changedLocal parameter face localResolution change))
    (guarded parameter face localResolution) :=
  guardAlong (fullParameter parameter face localResolution)
    (fullParameter (change.thenMap parameter) face (changedLocal parameter face localResolution change)) face
    (oldProjection parameter face localResolution change)
    (congrArg (fun arrow => arrow.thenMap parameter) (oldProjection_over parameter face localResolution change))

/-- The changed guard's fresh local choice projects to exactly the original
    guarded read. Both sides are evaluated maps preserving the whole motion. -/
theorem forward_guarded_read :
    (forwardGuard parameter face localResolution change).thenMap (evaluateGuard parameter face localResolution) =
      (evaluateGuard (change.thenMap parameter) face (changedLocal parameter face localResolution change)).thenMap
        (right (lower parameter face change) localResolution.toArgument) := by
  let localNew := changedLocal parameter face localResolution change
  let original := extend parameter face localResolution
  let over := (fresh parameter face localResolution change).toArgument
  let actual := untranspose (change.thenMap parameter) face over localNew
    (freshIdentity parameter face localResolution change)
  let expected := dropLocal parameter face localResolution change over actual
  let named := transpose parameter face (over.thenMap change) localResolution expected
  let observe := untranspose parameter face (over.thenMap change) localResolution
  have unchanged := congrArg observe (Lift.drop_pull original change over named)
  have evaluated := unchanged.trans (untranspose_transpose parameter face (over.thenMap change) localResolution expected)
  exact congrArg Subtype.val evaluated

end GuardedRead

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionBaseChange
