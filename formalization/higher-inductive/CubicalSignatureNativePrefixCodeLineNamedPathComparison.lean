import CubicalSignatureNativePrefixEndpointNamedPathComparison
import CubicalSignatureNativeSignedKanRealignment

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineNamedPathComparison

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixUniversePaths (apex left trajectory)
open SignatureNativePrefixCodeLinePairPath (endpointArrow apex_at_signed endpointProjection signed_left signed_trajectory)
open SignatureNativePrefixCylinders (signed)
open SignatureNativeSignedDisplayRealignment (EndpointIso prescribedInclude prescribedInclude_exact wholeIso)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y : Model ends}
  (f : Arrow X Y) (motion : ∀ side, Motions (ends side)) (named : ∀ side, Naming (ends side) (motion side))

abbrev whole := (apex f.native).family
abbrev prescribed (side : Bool) := (ends side).family (P f.native.old).apex
private abbrev signedApex (side : Bool) := (apex (endpointArrow f side)).family

private theorem read_over {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap F.family.projection = G.family.projection := by
  cases same
  rfl

private theorem cancel {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat}
    (point : G.family.total.At d) : (readSame same.symm).apply ((readSame same).apply point) = point := by
  cases same
  rfl

private abbrev sidePath (side : Bool) := SignatureNativePrefixEndpointNamedPathComparison.comparison
  (ends side) (motion side) (named side) f.native.old

/-- Compare the literal signed face of the whole mapping path to the
    previously interpreted endpoint, using its exact whole-path names. -/
def comparison (side : Bool) : EndpointIso (whole f).family (fun side => (prescribed f side).family) side where
  iso := {
    forward := (readSame (apex_at_signed f side).symm).thenMap (sidePath f motion named side).backward
    backward := (sidePath f motion named side).forward.thenMap (readSame (apex_at_signed f side))
    backward_forward point :=
      (congrArg (readSame (apex_at_signed f side)).apply ((sidePath f motion named side).forward_backward _)).trans
        (cancel (apex_at_signed f side).symm point)
    forward_backward point :=
      (congrArg (sidePath f motion named side).backward.apply (cancel (apex_at_signed f side) _)).trans
        ((sidePath f motion named side).backward_forward point) }
  over :=
    (congrArg (readSame (apex_at_signed f side).symm).thenMap
      ((named side).atBase f.native.old _)).trans (read_over (apex_at_signed f side).symm)

/-- Use the original whole path carrier with the prescribed original
    signed displays and both of their chosen Kan operations. -/
def realigned : Model ends where
  native := ⟨(P f.native.old).apex, SignatureNativePrefixCodeLineKanRealignment.fibrant
    (whole f) (prescribed f) (comparison f motion named)⟩
  atEnd side := SignatureNativePrefixCodeLineKanRealignment.atEnd (whole f) (prescribed f) (comparison f motion named) side

abbrev displayIso : Iso (apex f.native).total (realigned f motion named).native.total :=
  wholeIso (whole f).family (fun side => (prescribed f side).family) (comparison f motion named)

private theorem realized_reads {A D : Context.{u}} (ambient : Fibrant.{u+1,u} D)
    (clock : Map A D) {selected : Fibrant.{u+1,u} A} (exact : ambient.reindex clock = selected) :
    (readSame exact).thenMap (ambient.family.reindexFamilyMap clock).value =
      (ambient.family.realizedMap clock (congrArg Fibrant.family exact)).value := by
  cases exact
  rfl

private theorem include_is_named (side : Bool) :
    (realigned f motion named).includeEnd side =
      prescribedInclude (whole f).family (fun tag => (prescribed f tag).family) (comparison f motion named) side :=
  (prescribedInclude_exact (whole f).family (fun tag => (prescribed f tag).family) (comparison f motion named) side).symm

/-- Reading back the new signed inclusion goes through the actual chosen
    endpoint path and then the original signed inclusion into the whole. -/
theorem include_back (side : Bool) :
    ((realigned f motion named).includeEnd side).value.thenMap (displayIso f motion named).backward =
      (sidePath f motion named side).forward.thenMap (endpointProjection f side).value := by
  rw [include_is_named f motion named side]
  apply Map.equal_of_apply_eq
  intro d point
  let into := (whole f).family.reindexFamilyMap ((signed S side).map (P f.native.old).apex)
  let old := into.value.apply ((comparison f motion named side).iso.backward.apply point)
  exact ((displayIso f motion named).backward_forward old).trans
    (congrArg (fun map => map.apply ((sidePath f motion named side).forward.apply point))
      (realized_reads (whole f) ((signed S side).map (P f.native.old).apex) (apex_at_signed f side)))

/-- The actual lower path restriction reads the original endpoint arrow. -/
theorem include_lower (side : Bool) :
    (((realigned f motion named).includeEnd side).value.thenMap (displayIso f motion named).backward).thenMap
      (left f.native).value.value = ((ends side).change (P f.native.old).left).value.thenMap (X.includeEnd side).value :=
  (congrArg (fun map => map.thenMap (left f.native).value.value) (include_back f motion named side)).trans
    ((congrArg (sidePath f motion named side).forward.thenMap (signed_left f side)).trans
      (congrArg (fun map => map.thenMap (X.includeEnd side).value)
        (SignatureNativePrefixEndpointNamedPathComparison.to_left (ends side) (motion side) f.native.old)))

/-- Both hit endpoints see the exact full target trajectory of the
    interpreted endpoint code on the corresponding clock face. -/
theorem include_trajectory (side : Bool) :
    (((realigned f motion named).includeEnd side).value.thenMap (displayIso f motion named).backward).thenMap
      (trajectory f.native) = (motion side |>.value f.native.old).thenMap (applyPaths (Y.includeEnd side).value) :=
  (congrArg (fun map => map.thenMap (trajectory f.native)) (include_back f motion named side)).trans
    ((congrArg (sidePath f motion named side).forward.thenMap (signed_trajectory f side)).trans
      (congrArg (fun map => map.thenMap (applyPaths (Y.includeEnd side).value))
        (SignatureNativePrefixEndpointNamedPathComparison.to_whole (ends side) (motion side) f.native.old)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineNamedPathComparison
