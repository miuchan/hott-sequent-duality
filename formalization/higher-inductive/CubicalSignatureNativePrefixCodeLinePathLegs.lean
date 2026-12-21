import CubicalSignatureNativePrefixCodeLineLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {X Y : Model S} (f : Arrow X Y)

private abbrev nest := (sourceFamily f).family.sigmaNested (lifted f).family

/-- The original arity, source member and entire target trajectory jointly
    determine a whole universe mapping-path value. -/
theorem apex_ext {d : Nat} {one next : (apex f).total.At d}
    (parameter : (apex f).projection.apply one = (apex f).projection.apply next)
    (lower : (left f).value.value.apply one = (left f).value.value.apply next)
    (full : (trajectory f).apply one = (trajectory f).apply next) : one = next := by
  let chosen := X.family.family.reindexLift (S.change (P f.old).left)
  have source : ((nest f).value.apply one).1 = ((nest f).value.apply next).1 :=
    chosen.ext parameter lower
  have paired : (nest f).value.apply one = (nest f).value.apply next :=
    SignatureNativeMovingLowerPaths.ext (line f) Y.family (lowerCap f) source full
  exact congrArg (fun value : (lifted f).family.total.At d =>
    (⟨value.1.1, ⟨value.1.2, value.2⟩⟩ : (apex f).total.At d)) paired

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathLegs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (Prescribed installed SignedArrow PathReady)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y : Model ends} (f : Arrow X Y)

open SignatureNativePrefixUniversePaths in
abbrev prescribedType := Prescribed ends (apex f.native)

variable (boundary : prescribedType f)
open SignatureNativePrefixUniversePaths

/-- For each signed clock compare the inherited lower read and the complete
    target trajectory. The upper read and the graph then follow. -/
structure Readings where
  lower : SignedArrow (installed boundary) X (left f.native)
  line : ∀ side, Map ((ends side).family (apex f.native).old).family.total
    (paths ((ends side).family Y.old).family.total)
  whole : ∀ side, (((installed boundary).includeEnd side).value).thenMap (trajectory f.native) =
    (line side).thenMap (applyPaths (Y.includeEnd side).value)
  endsAt : ∀ side, (line side).thenMap (endpoint ((ends side).family Y.old).family.total true) =
    ((ends side).change (right f.native).old).value
  constantOnGraph : ∀ side, ((ends side).change (graph f.native).old).value.thenMap (line side) =
    ((ends side).change f.native.old).value.thenMap (constant ((ends side).family Y.old).family.total)

variable (data : Readings f boundary)

private theorem mapped_end {U D : Context.{u}} (a : Map U D) (side : Bool) :
    (applyPaths a).thenMap (endpoint D side) = (endpoint U side).thenMap a :=
  Map.equal_of_apply_eq fun point => a.natural point (CubeSub.close side)

private theorem mapped_constant {U D : Context.{u}} (a : Map U D) :
    (constant U).thenMap (applyPaths a) = a.thenMap (constant D) :=
  Map.equal_of_apply_eq fun point => (a.natural point CubeSub.weaken).symm

include data

theorem right_signed : SignedArrow (installed boundary) Y (right f.native) := by
  intro side
  have atUpper := trajectory_upper f.native
  calc
    _ = ((installed boundary).includeEnd side).value.thenMap
        ((trajectory f.native).thenMap (endpoint Y.native.total true)) :=
      congrArg ((installed boundary).includeEnd side).value.thenMap atUpper.symm
    _ = (data.line side).thenMap ((applyPaths (Y.includeEnd side).value).thenMap (endpoint Y.native.total true)) :=
      congrArg (fun arrow => arrow.thenMap (endpoint Y.native.total true)) (data.whole side)
    _ = ((data.line side).thenMap (endpoint _ true)).thenMap (Y.includeEnd side).value :=
      congrArg (data.line side).thenMap (mapped_end (Y.includeEnd side).value true)
    _ = _ := congrArg (fun arrow => arrow.thenMap (Y.includeEnd side).value) (data.endsAt side)

private theorem graph_lower (side : Bool) :
    (((X.includeEnd side).value.thenMap (graph f.native).value.value).thenMap (left f.native).value.value) =
    ((((ends side).change (graph f.native).old).value.thenMap ((installed boundary).includeEnd side).value).thenMap
      (left f.native).value.value) := by
  calc
    _ = (X.includeEnd side).value :=
      congrArg (fun arrow => (X.includeEnd side).value.thenMap arrow.value.value) (graph_left f.native)
    _ = (Map.identityMap _).thenMap (X.includeEnd side).value := rfl
    _ = ((ends side).change (C.id X.old)).value.thenMap (X.includeEnd side).value :=
      congrArg (fun arrow => arrow.thenMap (X.includeEnd side).value) ((ends side).map_id X.old).symm
    _ = ((ends side).change (C.thenDo (graph f.native).old (left f.native).old)).value.thenMap (X.includeEnd side).value :=
      congrArg (fun move : C.Hom X.old X.old => ((ends side).change move).value.thenMap (X.includeEnd side).value)
        (congrArg SignatureNativePrefixUniverseModels.Arrow.old (graph_left f.native)).symm
    _ = (((ends side).change (graph f.native).old).value.thenMap ((ends side).change (left f.native).old).value).thenMap
        (X.includeEnd side).value :=
      congrArg (fun arrow => arrow.thenMap (X.includeEnd side).value)
        ((ends side).map_comp (graph f.native).old (left f.native).old)
    _ = _ := (congrArg ((ends side).change (graph f.native).old).value.thenMap (data.lower side)).symm

private theorem graph_trajectory (side : Bool) :
    (((X.includeEnd side).value.thenMap (graph f.native).value.value).thenMap (trajectory f.native)) =
    ((((ends side).change (graph f.native).old).value.thenMap ((installed boundary).includeEnd side).value).thenMap
      (trajectory f.native)) := by
  calc
    _ = (((X.includeEnd side).value.thenMap f.native.value.value).thenMap (constant Y.native.total)) :=
      congrArg ((X.includeEnd side).value).thenMap (trajectory_graph f.native)
    _ = (((ends side).change f.native.old).value.thenMap (Y.includeEnd side).value).thenMap (constant Y.native.total) :=
      congrArg (fun arrow => arrow.thenMap (constant Y.native.total)) (f.atEnd side)
    _ = (((ends side).change f.native.old).value.thenMap (constant _)).thenMap (applyPaths (Y.includeEnd side).value) :=
      (congrArg ((ends side).change f.native.old).value.thenMap (mapped_constant (Y.includeEnd side).value)).symm
    _ = (((ends side).change (graph f.native).old).value.thenMap (data.line side)).thenMap (applyPaths (Y.includeEnd side).value) :=
      (congrArg (fun arrow => arrow.thenMap (applyPaths (Y.includeEnd side).value)) (data.constantOnGraph side)).symm
    _ = _ := (congrArg ((ends side).change (graph f.native).old).value.thenMap (data.whole side)).symm

theorem graph_signed : SignedArrow X (installed boundary) (graph f.native) := by
  intro side
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativePrefixUniversePaths.apex_ext f.native
  · let prior := ((ends side).family X.old).family.projection.apply point
    let g := (graph f.native).old
    have face := congrArg (fun map => map.apply prior) ((signed S side).natural g)
    exact (((graph f.native).value.over ((X.includeEnd side).value.apply point)).trans
      (congrArg ((cylinder S).change g).apply ((X.includeEnd side).over point))).trans
      (face.trans ((((installed boundary).includeEnd side).over (((ends side).change g).value.apply point)).trans
        (congrArg ((signed S side).map (apex f.native).old).apply (((ends side).change g).over point))).symm)
  · exact congrArg (fun arrow => arrow.apply point) (graph_lower f boundary data side)
  · exact congrArg (fun arrow => arrow.apply point) (graph_trajectory f boundary data side)

theorem ready : PathReady f :=
  ⟨boundary, data.lower, right_signed f boundary data, graph_signed f boundary data⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathLegs
