import CubicalSignatureNativeGuardedRefinementMatching
import CubicalSignatureNativeGuardedChoiceProjection

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryMatchingRetract

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeGuardedChoiceProjection (stationaryFunctor compareStationary)
open SignatureNativeGuardedRefinementChoices (matching)
open SignatureNativeGuardedRefinementMatching (endpointComparison chart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownDenominators.UniformFillers (ArrowRetract)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} (entry : Endpoint D)

abbrev endpointMap {X Y : old.models.Obj} (f : old.models.Hom X Y) := matchingMap (interpretedArrow entry f)

variable {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V}
  (source : old.models.Hom X U) (target : old.models.Hom Y V)
  (square : old.models.thenDo f target = old.models.thenDo source g)

include square in
private theorem index_square : (D.change source).thenMap (D.change g) = (D.change f).thenMap (D.change target) :=
  (D.change_comp source g).symm.trans ((congrArg (fun arrow => D.change arrow) square.symm).trans (D.change_comp f target))

include square in
private theorem value_square : (entry.change source).value.thenMap (entry.change g).value =
    (entry.change f).value.thenMap (entry.change target).value :=
  (entry.map_comp source g).symm.trans ((congrArg (fun arrow => (entry.change arrow).value) square.symm).trans (entry.map_comp f target))

/-- A square in the original prefix acts on the actual endpoint matching
    probes, including the specified source index. -/
def baseMap : Map (matchingTarget (interpretedArrow entry f)) (matchingTarget (interpretedArrow entry g)) where
  apply point := ⟨((entry.change target).value.apply point.val.1, (D.change source).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (index_square source target square)).trans
      ((congrArg (D.change target).apply point.property).trans ((entry.change target).over point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((entry.change target).value.natural point.val.1 sub) ((D.change source).natural point.val.2 sub))

private theorem matching_natural {d : Nat} (point : (entry.family X).family.total.At d) :
    (endpointMap entry g).apply ((entry.change source).value.apply point) =
      (baseMap entry source target square).apply ((endpointMap entry f).apply point) :=
  Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) (value_square entry source target square))
    ((entry.change source).over point))

section Retract

variable (sourceBack : old.models.Hom U X) (targetBack : old.models.Hom V Y)
  (backSquare : old.models.thenDo g targetBack = old.models.thenDo sourceBack f)
  (sourceCancel : old.models.thenDo source sourceBack = old.models.id X)
  (targetCancel : old.models.thenDo target targetBack = old.models.id Y)

private theorem cancel_total {W Z : old.models.Obj} (into : old.models.Hom W Z) (back : old.models.Hom Z W)
    (round : old.models.thenDo into back = old.models.id W) :
    (entry.change into).value.thenMap (entry.change back).value = Map.identityMap _ :=
  (entry.map_comp into back).symm.trans ((congrArg (fun arrow => (entry.change arrow).value) round).trans (entry.map_id W))

include sourceCancel in
private theorem cancel_index : (D.change source).thenMap (D.change sourceBack) = Map.identityMap _ :=
  (D.change_comp source sourceBack).symm.trans ((congrArg (fun arrow => D.change arrow) sourceCancel).trans (D.change_id X))

/-- The literal endpoint matching map respects retracts of arrows of
    the original earlier category. -/
def retract : ArrowRetract (endpointMap entry f) (endpointMap entry g) where
  intoDomain := (entry.change source).value
  backDomain := (entry.change sourceBack).value
  intoBase := baseMap entry source target square
  backBase := baseMap entry sourceBack targetBack backSquare
  intoSquare := matching_natural entry source target square
  backSquare := matching_natural entry sourceBack targetBack backSquare
  domainCancel point := congrArg (fun map => map.apply point) (cancel_total entry source sourceBack sourceCancel)
  baseCancel point := Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point.val.1) (cancel_total entry target targetBack targetCancel))
    (congrArg (fun map => map.apply point.val.2) (cancel_index source sourceBack sourceCancel)))

end Retract

section Stationary

variable {entry}
variable {motion : Motions entry} {rule : Rule entry motion} (source target : Model rule)

private abbrev stationary := stationaryFunctor source target
private abbrev path := old.paths (old.models.id target.old)
private abbrev covered := old.leftMarked (old.models.id target.old)

private abbrev cone (roof : EarlierRoof source target) :=
  SignatureMarkedRoofTargetChange.pullback old.Marked old.hypercovers (path target).left (covered target) roof

private abbrev graph (roof : EarlierRoof source target) := ((compareStationary source target).component roof).value

private theorem graph_split (roof : EarlierRoof source target) :
    old.models.thenDo (graph source target roof) (cone source target roof).left = old.models.id roof.apex :=
  SignatureMarkedRoofPathCompletion.graph_left old.Marked old.hypercovers (path target).left (covered target)
    source.old (path target).graph (path target).graph_left roof

variable {first next : EarlierRoof source target} (edge : Cocycle.Refinement old.Marked first next)

/-- The original endpoint matching map is a literal retract of the
    endpoint matching map of the stationary completed refinement. -/
def stationaryRetract : ArrowRetract (endpointMap entry edge.value)
    (endpointMap entry ((stationary source target).map edge).value) :=
  retract entry (graph source target first) (graph source target next)
    (congrArg Cocycle.Refinement.value ((compareStationary source target).natural edge))
    (cone source target first).left (cone source target next).left
    (SignatureMarkedRoofTargetChange.pull_left old.Marked old.hypercovers (path target).left (covered target) edge)
    (graph_split source target first) (graph_split source target next)

/-- Stationary right-path completion cannot add the missing endpoint
    matching fills of an earlier refinement. -/
def reflectUniform
    (completed : UniformFillers (over := endpointMap entry ((stationary source target).map edge).value) Cofibrations.original) :
    UniformFillers (over := endpointMap entry edge.value) Cofibrations.original :=
  UniformFillers.retract (stationaryRetract source target edge) completed

private theorem chart_reads (move : Cocycle.Refinement old.Marked first next)
    {d : Nat} (point : (entry.family first.apex).family.total.At d) :
    (chart move).forward.apply ((matching move).apply point) = (endpointMap entry move.value).apply point :=
  Subtype.ext rfl

/-- The exact joint matching chart reflects its fillers back to the
    endpoint. Both fixed outer legs remain in the joint request. -/
def fromJoint (chosen : UniformFillers (over := matching edge) Cofibrations.original) :
    UniformFillers (over := endpointMap entry edge.value) Cofibrations.original :=
  UniformFillers.retract (larger := matching edge) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (chart edge).backward
    backBase := (chart edge).forward
    intoSquare point := ((chart edge).backward_forward ((matching edge).apply point)).symm.trans
      (congrArg (chart edge).backward.apply (chart_reads source target edge point))
    backSquare point := (chart_reads source target edge point).symm
    domainCancel _ := rfl
    baseCancel := (chart edge).forward_backward } chosen

/-- Even the full joint relative filler on a completed adjacency
    would force the original endpoint matching operation. -/
def reflectJoint
    (completed : UniformFillers (over := matching ((stationary source target).map edge)) Cofibrations.original) :
    UniformFillers (over := endpointMap entry edge.value) Cofibrations.original :=
  reflectUniform source target edge (fromJoint source target ((stationary source target).map edge) completed)

end Stationary

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryMatchingRetract
