import CubicalSignatureBrownBoundaryAnchor
import CubicalSignatureBrownDiagramMatching
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownAnchoredBoundaryTarget

open PrincipalMatching (SortCategory Diagram DiagramMap)
open BrownBoundaryAnchor (Cone atNode at_anchor at_edge read_at read_profile)
open BrownDiagramMatching (limit coordinate boundaryLimit boundaryMap boundaryRestrict)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {J : SortCategory.{u,u}} (shape : BrownDiagramMatching.Shape J)
  (X Y : Diagram.{u,u,u} J) (f : DiagramMap X Y) (cut : Nat)
  {P : Presheaf.{u}} (root : Map P (limit shape Y)) (cone : Cone shape cut)

/-- The original source profile with every actual fixed carrier
    coordinate projecting to its assigned original profile coordinate. -/
abbrev Target := (boundaryMap shape f cut).pullback (root.thenMap (boundaryRestrict shape Y cut))

/-- The source profile paired with the sole actual carrier coordinate
    at the reached boundary anchor. -/
abbrev Single := (f.component (shape.sort cone.anchor)).pullback
  (root.thenMap (coordinate shape Y cone.anchor))

private def forward : Map (Target shape X Y f cut root) (Single shape X Y f cut root cone) where
  apply {d} point := ⟨(point.val.1, point.val.2.val cone.anchor cone.present),
    congrArg (fun data : (boundaryLimit shape Y cut).At d => data.val cone.anchor cone.present) point.property⟩
  natural _ _ := Subtype.ext rfl

private def boundaryAt {d : Nat} (value : (X.carrier (shape.sort cone.anchor)).At d) :
    (boundaryLimit shape X cut).At d :=
  ⟨fun i here => atNode cone X value i here,
    fun edge first next => at_edge cone X edge first next value⟩

private theorem boundary_at_natural {d e : Nat} (value : (X.carrier (shape.sort cone.anchor)).At d)
    (sub : BoundSides.CubeSub d e) :
    (boundaryLimit shape X cut).restrict (boundaryAt shape X cut cone value) sub =
      boundaryAt shape X cut cone ((X.carrier (shape.sort cone.anchor)).restrict value sub) :=
  Subtype.ext (funext fun i => funext fun here => (X.arrow (cone.route i here).arrow).natural value sub)

private def backward : Map (Single shape X Y f cut root cone) (Target shape X Y f cut root) where
  apply point := ⟨(point.val.1, boundaryAt shape X cut cone point.val.2),
    Subtype.ext (funext fun i => funext fun here =>
      read_profile cone X Y f (fun j _ => (root.apply point.val.1).val j)
        (fun edge _ _ => (root.apply point.val.1).property edge) point.val.2 point.property i here)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (boundary_at_natural shape X cut cone point.val.2 sub))

/-- The entire compatible boundary table is equivalent to its single
    anchor value, over the unchanged original root profile. -/
def anchored : Iso (Target shape X Y f cut root) (Single shape X Y f cut root cone) where
  forward := forward shape X Y f cut root cone
  backward := backward shape X Y f cut root cone
  backward_forward point := Subtype.ext (Prod.ext rfl
    (Subtype.ext (funext fun i => funext fun here =>
      read_at cone X point.val.2.val (@point.val.2.property) i here)))
  forward_backward point := Subtype.ext (Prod.ext rfl (at_anchor cone X point.val.2))

/-- Under the chart, the first coordinate is literally the source profile. -/
theorem reads_profile : (anchored shape X Y f cut root cone).forward.thenMap
    ((f.component (shape.sort cone.anchor)).pullbackProjection (root.thenMap (coordinate shape Y cone.anchor))) =
  (boundaryMap shape f cut).pullbackProjection (root.thenMap (boundaryRestrict shape Y cut)) := rfl

/-- Under the chart, the other coordinate is literally the actual anchor. -/
theorem reads_anchor {d : Nat} (point : (Target shape X Y f cut root).At d) :
    ((anchored shape X Y f cut root cone).forward.apply point).val.2 = point.val.2.val cone.anchor cone.present := rfl

private def isomorphism_fills : UniformFillers (over := (anchored shape X Y f cut root cone).forward) Cofibrations.original :=
  let chart := anchored shape X Y f cut root cone
  UniformFillers.retract (larger := Map.identityMap (Single shape X Y f cut root cone)) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := chart.forward_backward
    domainCancel := chart.backward_forward
    baseCancel _ := rfl }
    (UniformFillers.identity (Single shape X Y f cut root cone) Cofibrations.original)

/-- A Kan map to the true fixed boundary target is Kan over the
    profile and its single retained anchor. -/
def extractKan {E : Presheaf.{u}} (over : Map E (Target shape X Y f cut root))
    (kan : Kan Cofibrations.original over) :
    Kan Cofibrations.original (over.thenMap (anchored shape X Y f cut root cone).forward) :=
  DependentSum.composedKan (isomorphism_fills shape X Y f cut root cone).kan kan

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownAnchoredBoundaryTarget
