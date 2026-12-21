import CubicalSignatureNativePrefixCodeLinePairPath
import CubicalSignatureNativePrefixCodeLinePathLegs

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointPaths

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (Prescribed installed PathReady)
open SignatureNativePrefixCodeLinePairPath
  (apex_at_signed endpointArrow endpointProjection includeEnd_eq signed_left signed_trajectory)
open SignatureNativePrefixUniversePaths (apex left right graph trajectory)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths endpoint constant)

universe u x y

noncomputable section

/-- Read the same payload after identifying the two chosen fibrant families. -/
def readSame {A : Context.{u}} {canonical chosen : Fibrant.{u+1,u} A}
    (same : canonical = chosen) : Map chosen.family.total canonical.family.total := by
  cases same
  exact Map.identityMap _

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}

abbrev interpretedArrow (E : Endpoint S) {X Y : C.Obj} (f : C.Hom X Y) :
    SignatureNativePrefixUniverseModels.Arrow (E.asModel X) (E.asModel Y) := ⟨f, E.change f⟩

/-- Exact evaluation of a chosen endpoint on earlier mapping paths.
    A family equality identifies the payload and its chosen composition.
    The three readings concern the earlier prefix maps only. -/
structure ExactPaths (E : Endpoint S) where
  family : ∀ {X Y} (f : C.Hom X Y), (apex (interpretedArrow E f)).family = E.family (P f).apex
  lower : ∀ {X Y} (f : C.Hom X Y),
    (readSame (family f)).thenMap (left (interpretedArrow E f)).value.value = (E.change (P f).left).value
  upper : ∀ {X Y} (f : C.Hom X Y),
    (readSame (family f)).thenMap (right (interpretedArrow E f)).value.value = (E.change (P f).right).value
  graph : ∀ {X Y} (f : C.Hom X Y),
    (E.change (P f).graph).value.thenMap (readSame (family f)) = (graph (interpretedArrow E f)).value.value

variable {ends : Bool → Endpoint S} {X Y : Model ends} (f : Arrow X Y)
  (data : ∀ side, ExactPaths (ends side))

include data in
/-- Both signed restrictions of the literal cylinder mapping path have
    exactly the evaluated endpoint family, including its chosen operations. -/
theorem prescribed : Prescribed ends (apex f.native) :=
  fun side => (apex_at_signed f side).trans ((data side).family f.native.old)

private theorem renameProjection (side : Bool)
    {chosen : Fibrant.{u+1,u} (S.space (P f.native.old).apex)}
    (same : (apex (endpointArrow f side)).family = chosen) :
    ((apex f.native).family.family.realizedMap
      ((SignatureNativePrefixCylinders.signed S side).map (P f.native.old).apex)
      (congrArg Fibrant.family ((apex_at_signed f side).trans same))).value =
    (readSame same).thenMap (endpointProjection f side).value := by
  cases same
  rfl

include data in
private theorem installed_signed (side : Bool) :
    ((installed (prescribed f data)).includeEnd side).value =
      (readSame ((data side).family f.native.old)).thenMap (endpointProjection f side).value :=
  (congrArg FamilyMap.value (includeEnd_eq (installed (prescribed f data)) side)).trans
    (renameProjection f side ((data side).family f.native.old))

include data in
/-- The compatible endpoint readings install the actual chosen whole path. -/
theorem ready : PathReady f := by
  let boundary := prescribed f data
  apply SignatureNativePrefixCodeLinePathLegs.ready f boundary
  refine
    { lower := ?_
      line := fun side => (readSame ((data side).family f.native.old)).thenMap (trajectory (endpointArrow f side))
      whole := ?_
      endsAt := ?_
      constantOnGraph := ?_ }
  · intro side
    exact (congrArg (fun move => move.thenMap (left f.native).value.value) (installed_signed f data side)).trans
      ((congrArg (readSame ((data side).family f.native.old)).thenMap (signed_left f side)).trans
        (congrArg (fun move => move.thenMap (X.includeEnd side).value) ((data side).lower f.native.old)))
  · intro side
    exact (congrArg (fun move => move.thenMap (trajectory f.native)) (installed_signed f data side)).trans
      (congrArg (readSame ((data side).family f.native.old)).thenMap (signed_trajectory f side))
  · intro side
    change (readSame ((data side).family f.native.old)).thenMap
      ((trajectory (endpointArrow f side)).thenMap (endpoint _ true)) = _
    rw [SignatureNativePrefixUniversePaths.trajectory_upper]
    exact (data side).upper f.native.old
  · intro side
    change (((ends side).change (P f.native.old).graph).value.thenMap
      (readSame ((data side).family f.native.old))).thenMap (trajectory (endpointArrow f side)) = _
    rw [(data side).graph f.native.old]
    exact SignatureNativePrefixUniversePaths.trajectory_graph (endpointArrow f side)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointPaths
