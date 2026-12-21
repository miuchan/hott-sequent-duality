import CubicalSignatureNativePrefixCodeLineNamedPathComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineNamedPaths

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Diagram)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixUniversePaths (apex apex_ext left right trajectory trajectory_upper trajectory_graph)
open SignatureNativePrefixCodeLineLimits (extendedCarrier)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCylinders (signed cylinder)
open SignatureNativePrefixCodeLineNamedPathComparison
  (realigned displayIso include_lower include_trajectory)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths endpoint constant)
open BrownDenominators (UniformFillers)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y : Model ends}
  (f : Arrow X Y) (motion : ∀ side, Motions (ends side)) (named : ∀ side, Naming (ends side) (motion side))

private abbrev atPath := realigned f motion named
private abbrev iso := displayIso f motion named
private abbrev graphNative := SignatureNativePrefixUniversePaths.graph f.native

private def outLeg {T : Model ends} (move : SignatureNativePrefixUniverseModels.Arrow (apex f.native) T.native) :
    SignatureNativePrefixUniverseModels.Arrow (atPath f motion named).native T.native :=
  ⟨move.old, ⟨(iso f motion named).backward.thenMap move.value.value, fun point =>
    move.value.over ((iso f motion named).backward.apply point)⟩⟩

def lower : Arrow (atPath f motion named) X :=
  ⟨outLeg f motion named (left f.native), include_lower f motion named⟩

private theorem mapped_end {U D : Context.{u}} (a : Map U D) :
    (applyPaths a).thenMap (endpoint D true) = (endpoint U true).thenMap a :=
  Map.equal_of_apply_eq fun point => a.natural point (CubeSub.close true)

private theorem mapped_constant {U D : Context.{u}} (a : Map U D) :
    (constant U).thenMap (applyPaths a) = a.thenMap (constant D) :=
  Map.equal_of_apply_eq fun point => (a.natural point CubeSub.weaken).symm

private theorem include_upper (side : Bool) :
    (((atPath f motion named).includeEnd side).value.thenMap (iso f motion named).backward).thenMap
      (right f.native).value.value = ((ends side).change (P f.native.old).right).value.thenMap (Y.includeEnd side).value := by
  let inclusion := ((atPath f motion named).includeEnd side).value.thenMap (iso f motion named).backward
  have readWhole : (inclusion.thenMap (trajectory f.native)).thenMap (endpoint Y.native.total true) =
      (((motion side).value f.native.old).thenMap (applyPaths (Y.includeEnd side).value)).thenMap (endpoint Y.native.total true) :=
    congrArg (fun arrow => arrow.thenMap (endpoint Y.native.total true)) (include_trajectory f motion named side)
  exact (congrArg inclusion.thenMap (trajectory_upper f.native).symm).trans
    (readWhole.trans ((congrArg ((motion side).value f.native.old).thenMap (mapped_end (Y.includeEnd side).value)).trans
      (congrArg (fun arrow => arrow.thenMap (Y.includeEnd side).value) ((motion side).upper f.native.old))))

def upper : Arrow (atPath f motion named) Y :=
  ⟨outLeg f motion named (right f.native), include_upper f motion named⟩

private abbrev afterSign (side : Bool) := ((ends side).change (graphNative f).old).value.thenMap
  (((atPath f motion named).includeEnd side).value.thenMap (iso f motion named).backward)

private theorem graph_source (side : Bool) :
    (((X.includeEnd side).value.thenMap (graphNative f).value.value).thenMap (left f.native).value.value) =
      ((afterSign f motion named side).thenMap (left f.native).value.value) := by
  calc
    _ = (X.includeEnd side).value :=
      congrArg (fun arrow => (X.includeEnd side).value.thenMap arrow.value.value)
        (SignatureNativePrefixUniversePaths.graph_left f.native)
    _ = (Map.identityMap _).thenMap (X.includeEnd side).value := rfl
    _ = ((ends side).change (C.id X.old)).value.thenMap (X.includeEnd side).value :=
      congrArg (fun arrow => arrow.thenMap (X.includeEnd side).value) ((ends side).map_id X.old).symm
    _ = ((ends side).change (C.thenDo (graphNative f).old (left f.native).old)).value.thenMap (X.includeEnd side).value :=
      congrArg (fun move : C.Hom X.old X.old => ((ends side).change move).value.thenMap (X.includeEnd side).value)
        (congrArg SignatureNativePrefixUniverseModels.Arrow.old (SignatureNativePrefixUniversePaths.graph_left f.native)).symm
    _ = (((ends side).change (graphNative f).old).value.thenMap ((ends side).change (left f.native).old).value).thenMap
        (X.includeEnd side).value :=
      congrArg (fun map => map.thenMap (X.includeEnd side).value)
        ((ends side).map_comp (graphNative f).old (left f.native).old)
    _ = _ := (congrArg ((ends side).change (graphNative f).old).value.thenMap (include_lower f motion named side)).symm

private theorem graph_line (side : Bool) :
    (((X.includeEnd side).value.thenMap (graphNative f).value.value).thenMap (trajectory f.native)) =
      ((afterSign f motion named side).thenMap (trajectory f.native)) := by
  calc
    _ = (((X.includeEnd side).value.thenMap f.native.value.value).thenMap (constant Y.native.total)) :=
      congrArg ((X.includeEnd side).value).thenMap (trajectory_graph f.native)
    _ = (((ends side).change f.native.old).value.thenMap (Y.includeEnd side).value).thenMap (constant Y.native.total) :=
      congrArg (fun arrow => arrow.thenMap (constant Y.native.total)) (f.atEnd side)
    _ = (((ends side).change f.native.old).value.thenMap (constant _)).thenMap (applyPaths (Y.includeEnd side).value) :=
      (congrArg ((ends side).change f.native.old).value.thenMap (mapped_constant (Y.includeEnd side).value)).symm
    _ = (((ends side).change (graphNative f).old).value.thenMap ((motion side).value f.native.old)).thenMap
        (applyPaths (Y.includeEnd side).value) :=
      (congrArg (fun arrow => arrow.thenMap (applyPaths (Y.includeEnd side).value)) ((motion side).graph f.native.old)).symm
    _ = _ := (congrArg ((ends side).change (graphNative f).old).value.thenMap (include_trajectory f motion named side)).symm

private theorem original_graph (side : Bool) :
    (X.includeEnd side).value.thenMap (graphNative f).value.value = afterSign f motion named side := by
  apply Map.equal_of_apply_eq
  intro d point
  apply apex_ext f.native
  · let prior := ((ends side).family X.old).family.projection.apply point
    let g := (graphNative f).old
    have face := congrArg (fun map => map.apply prior) ((signed S side).natural g)
    exact (((graphNative f).value.over ((X.includeEnd side).value.apply point)).trans
      (congrArg ((cylinder S).change g).apply ((X.includeEnd side).over point))).trans
      (face.trans ((((atPath f motion named).includeEnd side).over (((ends side).change g).value.apply point)).trans
        (congrArg ((signed S side).map (apex f.native).old).apply (((ends side).change g).over point))).symm)
  · exact congrArg (fun arrow => arrow.apply point) (graph_source f motion named side)
  · exact congrArg (fun arrow => arrow.apply point) (graph_line f motion named side)

def graph : Arrow X (atPath f motion named) where
  native := ⟨(graphNative f).old, ⟨(graphNative f).value.value.thenMap (iso f motion named).forward, (graphNative f).value.over⟩⟩
  atEnd side := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => (iso f motion named).forward.apply (arrow.apply point))
        (original_graph f motion named side)).trans
      ((iso f motion named).forward_backward
        (((atPath f motion named).includeEnd side).value.apply (((ends side).change (graphNative f).old).value.apply point)))

theorem graph_lower : (graph f motion named).thenMap (lower f motion named) = Arrow.id X := by
  apply Arrow.ext
  have original := SignatureNativePrefixUniversePaths.graph_left f.native
  refine SignatureNativePrefixUniverseModels.Arrow.ext (first := ((graph f motion named).thenMap (lower f motion named)).native)
    (next := (Arrow.id X).native) (congrArg (fun arrow => arrow.old) original) ?_
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (left f.native).value.value.apply ((iso f motion named).backward_forward ((graphNative f).value.value.apply point))).trans
    (congrArg (fun arrow => arrow.value.value.apply point) original)

theorem graph_upper : (graph f motion named).thenMap (upper f motion named) = f := by
  apply Arrow.ext
  have original := SignatureNativePrefixUniversePaths.graph_right f.native
  refine SignatureNativePrefixUniverseModels.Arrow.ext (first := ((graph f motion named).thenMap (upper f motion named)).native)
    (next := f.native) (congrArg (fun arrow => arrow.old) original) ?_
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (right f.native).value.value.apply ((iso f motion named).backward_forward ((graphNative f).value.value.apply point))).trans
    (congrArg (fun arrow => arrow.value.value.apply point) original)

private abbrev prior := P f.native.old

/-- The selected native path retains both actual code-line endpoints and
    the strict graph and legs before any localization. -/
def diagram : Diagram (extendedCarrier ends) f where
  apex := atPath f motion named
  left := lower f motion named
  right := upper f motion named
  graph := graph f motion named
  graph_left := graph_lower f motion named
  graph_right := graph_upper f motion named
  marked := (prior f).marked
  jointKan := (prior f).jointKan
  indexLine := (prior f).indexLine
  totalLine := (prior f).totalLine
  index_lower := (prior f).index_lower
  index_upper := (prior f).index_upper
  index_graph := (prior f).index_graph
  total_lower := (prior f).total_lower
  total_upper := (prior f).total_upper
  total_graph := (prior f).total_graph
  projects := (prior f).projects
  read := (prior f).read
  read_index := (prior f).read_index
  read_left := (prior f).read_left
  read_line := (prior f).read_line
  ext := (prior f).ext

def rightKan : Kan Cofibrations.original (matchingMap (upper f motion named).native) := by
  let original := matchingMap (right f.native)
  let adjusted := matchingMap (upper f motion named).native
  let chart := iso f motion named
  have reads : chart.symm.over adjusted = original :=
    Map.equal_of_apply_eq fun point => congrArg original.apply (chart.backward_forward point)
  exact chart.symm.readKan adjusted (reads.symm ▸ SignatureNativePrefixUniversePaths.rightKan f.native)

def leftUniform : UniformFillers (over := matchingMap (lower f motion named).native) Cofibrations.original :=
  let chart := iso f motion named
  let original := matchingMap (left f.native)
  UniformFillers.retract (larger := original) {
    intoDomain := chart.backward
    backDomain := chart.forward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg original.apply (chart.backward_forward point)
    domainCancel := chart.forward_backward
    baseCancel _ := rfl }
    (SignatureNativePrefixUniversePaths.leftUniform f.native)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineNamedPaths
