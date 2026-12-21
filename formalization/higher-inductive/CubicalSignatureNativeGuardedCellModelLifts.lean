import CubicalSignatureNativeGuardedCellModels
import CubicalSignatureNativeDependentCellLifts

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModelLifts

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativeDependentCellLifts (CellLift CellMotion liftCell liftMotion)
open SignatureNativeDependentSorts (matchingMap)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor)
open BrownMappingPaths (paths constant endpoint)

universe u v x y

noncomputable section

/-- The actual stationary line at a natural constructor value. -/
def stationary {S : Presheaf.{v}} {T : Presheaf.{u}} (value : Map S T) : NamedLine S T where
  value point := T.restrict (value.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift T (value.apply point) sub).trans
    (congrArg (fun input => T.restrict input CubeSub.weaken) (value.natural point sub))
  endpoint _ := value
  end_at point side := restrict_weaken_close T (value.apply point) side

private theorem line_ext {S : Presheaf.{v}} {T : Presheaf.{u}} {one two : NamedLine S T}
    (whole : ∀ {d} (point : S.At d), one.value point = two.value point) : one = two := by
  have names : @one.value = @two.value := funext fun _ => funext whole
  have ends : one.endpoint = two.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (one.end_at point side).symm.trans
      ((congrArg (fun value => T.restrict value (CubeSub.close side)) (whole point)).trans (two.end_at point side))
  cases one
  cases two
  cases names
  cases ends
  rfl

theorem stationary_map {S : Presheaf.{v}} {T Z : Presheaf.{u}} (value : Map S T) (change : Map T Z) :
    (stationary value).map change = stationary (value.thenMap change) :=
  line_ext fun point => (change.natural (value.apply point) CubeSub.weaken).symm

section StationaryWall

variable {S : Presheaf.{v}} {T : Presheaf.{u}} (face : CofibrantParameterFace Cofibrations.original S)
  (boundary : Map (faceContext face) T)

private def stationaryWall : Map (faceContext face) (paths T) := boundary.thenMap (constant T)

private theorem stationaryWall_endpoint (side : Bool) :
    (stationaryWall face boundary).thenMap (endpoint T side) = boundary :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close T (boundary.apply point) side

private theorem stationaryWall_mapped {Z : Presheaf.{u}} (along : Map T Z) {d : Nat}
    (point : (faceContext face).At d) :
    along.apply ((stationaryWall face boundary).apply point) =
      Z.restrict ((boundary.thenMap along).apply point) CubeSub.weaken :=
  (along.natural (boundary.apply point) CubeSub.weaken).symm

private theorem line_stationary_boundary (line : NamedLine S T)
    (recovers : ∀ {d e} (point : S.At d) (sub : CubeSub d e) (active : (face.extent point).holds sub),
      T.restrict (line.value point) sub.lift =
        (stationaryWall face boundary).apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩)
    : line.substitute (inclusion face) = stationary boundary := by
  apply line_ext
  intro d point
  have named := recovers point.val CubeSub.identity point.property
  have active := (face.restriction_holds point.val CubeSub.identity).mpr point.property
  let restricted : (faceContext face).At d := ⟨S.restrict point.val CubeSub.identity, active⟩
  have same : restricted = point := Subtype.ext (S.identity point.val)
  have identity : T.restrict (line.value point.val) (CubeSub.identity : CubeSub d d).lift = line.value point.val :=
    (congrArg (T.restrict (line.value point.val)) (cube_lift_identity d)).trans (T.identity _)
  exact identity.symm.trans (named.trans (congrArg (stationaryWall face boundary).apply same))

end StationaryWall

section Models

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (rule : Rule carrier)
  {X : C.Obj} (target : Model rule) (move : C.Hom X target.old)

abbrev pulledValue : Map (rule.arity.space X) (carrier.obj target.old).total.family.total :=
  (rule.arity.change move).thenMap target.value

theorem pulled_index :
    (rule.index X).thenMap (carrier.map move).index.value =
      (pulledValue rule target move).thenMap (carrier.obj target.old).projection.value :=
  (rule.index_natural move).trans (congrArg (rule.arity.change move).thenMap target.over.symm)

theorem pulled_guard :
    (rule.boundary X).thenMap (carrier.map move).total.value =
      (inclusion (rule.arity.face X)).thenMap (pulledValue rule target move) :=
  (rule.boundary_natural move).trans
    ((congrArg (rule.arity.guardMap move).thenMap target.onBoundary.symm).trans
      (congrArg (fun chart => chart.thenMap target.value) (rule.arity.guardMap_inclusion move)))

variable (uniform : UniformFillers (over := matchingMap (carrier.map move)) Cofibrations.original)

/-- The marked relative matching lift fixes the native computed index,
the actual pulled target value and the entire prescribed guard. -/
def modelLift :
    CellLift (carrier.map move) (rule.index X) (pulledValue rule target move)
      (rule.arity.face X) (rule.boundary X) :=
  liftCell (carrier.map move) (rule.index X) (pulledValue rule target move)
    (rule.arity.face X) (rule.boundary X) (rule.boundary_over X)
    (pulled_guard rule target move) (pulled_index rule target move) uniform

def liftModel : Model rule :=
  let selected := modelLift rule target move uniform
  ⟨X, selected.value, selected.atIndex, selected.atBoundary⟩

def liftArrow : Arrow (liftModel rule target move uniform) target :=
  ⟨move, (modelLift rule target move uniform).atResult⟩

theorem liftArrow_old : (liftArrow rule target move uniform).old = move := rfl

def liftMarkedModel (marked : SignatureNativeDependentSorts.Marked (carrier.map move)) : Model rule :=
  liftModel rule target move (Classical.choice marked.2)

def liftMarkedArrow (marked : SignatureNativeDependentSorts.Marked (carrier.map move)) :
    Arrow (liftMarkedModel rule target move marked) target :=
  liftArrow rule target move (Classical.choice marked.2)

end Models

section FixedPreservation

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {rule : Rule carrier}

/-- A complete preservation line relative to the fixed computed index
and the actual transported constructor boundary. -/
structure PreservationLine (source target : Model rule) (move : C.Hom source.old target.old) where
  line : NamedLine (rule.arity.space source.old) (carrier.obj target.old).total.family.total
  lower : line.endpoint false = source.value.thenMap (carrier.map move).total.value
  upper : line.endpoint true = pulledValue rule target move
  atIndex : line.map (carrier.obj target.old).projection.value =
    stationary ((rule.arity.change move).thenMap (rule.index target.old))
  atBoundary : line.substitute (inclusion (rule.arity.face source.old)) =
    stationary ((rule.arity.guardMap move).thenMap (rule.boundary target.old))

variable {source target : Model rule} {move : C.Hom source.old target.old}
  (preservation : PreservationLine source target move)

private theorem motion_index :
    (stationary (rule.index source.old)).map (carrier.map move).index.value =
      preservation.line.map (carrier.obj target.old).projection.value :=
  (stationary_map (rule.index source.old) (carrier.map move).index.value).trans
    ((congrArg stationary (rule.index_natural move)).trans preservation.atIndex.symm)

private theorem motion_wall_index {d : Nat} (point : (faceContext (rule.arity.face source.old)).At d) :
    (carrier.obj source.old).projection.value.apply
        ((stationaryWall (rule.arity.face source.old) (rule.boundary source.old)).apply point) =
      (stationary (rule.index source.old)).value point.val :=
  (stationaryWall_mapped (rule.arity.face source.old) (rule.boundary source.old)
    (carrier.obj source.old).projection.value point).trans
      (congrArg (fun value => (carrier.obj source.old).index.family.total.restrict (value.apply point) CubeSub.weaken)
        (rule.boundary_over source.old))

private theorem motion_wall_result {d : Nat} (point : (faceContext (rule.arity.face source.old)).At d) :
    (carrier.map move).total.value.apply
        ((stationaryWall (rule.arity.face source.old) (rule.boundary source.old)).apply point) =
      preservation.line.value point.val :=
  (stationaryWall_mapped (rule.arity.face source.old) (rule.boundary source.old) (carrier.map move).total.value point).trans
    ((congrArg (fun value => (carrier.obj target.old).total.family.total.restrict (value.apply point) CubeSub.weaken)
      (rule.boundary_natural move)).trans
      (congrArg (fun line => line.value point) preservation.atBoundary).symm)

private theorem motion_wall_cap :
    (stationaryWall (rule.arity.face source.old) (rule.boundary source.old)).thenMap
        (endpoint (carrier.obj source.old).total.family.total false) =
      (inclusion (rule.arity.face source.old)).thenMap source.value :=
  (stationaryWall_endpoint (rule.arity.face source.old) (rule.boundary source.old) false).trans source.onBoundary.symm

variable (chosen : Kan Cofibrations.original (matchingMap (carrier.map move)))

/-- Keep the original cap and the entire relative preservation line
while filling the original stationary guard. -/
def modelMotion :
    CellMotion (carrier.map move) (stationary (rule.index source.old)) preservation.line
      (rule.arity.face source.old) source.value (stationaryWall (rule.arity.face source.old) (rule.boundary source.old)) :=
  liftMotion (carrier.map move) (stationary (rule.index source.old)) preservation.line (motion_index preservation)
    (rule.arity.face source.old) source.value (stationaryWall (rule.arity.face source.old) (rule.boundary source.old))
    source.over preservation.lower.symm motion_wall_index (motion_wall_result preservation) motion_wall_cap chosen

theorem modelMotion_boundary :
    (modelMotion preservation chosen).whole.substitute (inclusion (rule.arity.face source.old)) =
      stationary (rule.boundary source.old) :=
  line_stationary_boundary (rule.arity.face source.old) (rule.boundary source.old)
    (modelMotion preservation chosen).whole (modelMotion preservation chosen).atBoundary

/-- Replace only the source constructor by the upper endpoint of the
chosen native lift, over exactly the original prefix. -/
def rectifyModel : Model rule :=
  let motion := modelMotion preservation chosen
  ⟨source.old, motion.whole.endpoint true,
    congrArg (fun line => line.endpoint true) motion.atIndex,
    congrArg (fun line => line.endpoint true) (modelMotion_boundary preservation chosen)⟩

def rectifyArrow : Arrow (rectifyModel preservation chosen) target :=
  ⟨move, (congrArg (fun line => line.endpoint true) (modelMotion preservation chosen).atResult).trans preservation.upper⟩

theorem rectifyArrow_old : (rectifyArrow preservation chosen).old = move := rfl

end FixedPreservation

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModelLifts
