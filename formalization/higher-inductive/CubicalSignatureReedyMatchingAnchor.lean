import CubicalSignatureNativeCheckedTorusSingleBranchMatching

namespace NatCubical.Glue.Sections.SignatureReedyMatchingAnchor

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching matchingMap matchingCone relativeMatching)
open CubicalMaps (Iso)
open SignatureNativeCheckedTorusSingleBranchMatching (OutgoingInitial Through)

universe u

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (i : shape.Node)
  {carrier base : Diagram.{u+1,u+1,u+1} J} (project : DiagramMap carrier base)
  (anchor : OutgoingInitial shape i)

abbrev Root := (matchingMap shape project i).pullback (matchingCone shape base i)

abbrev AtAnchor := (project.component (shape.sort anchor.next)).pullback (base.arrow (shape.arrow anchor.edge))

private def recover : Map (carrier.carrier (shape.sort anchor.next)) (matching shape carrier i) where
  apply point := ⟨fun edge => (carrier.arrow ((anchor.factor edge).arrow shape anchor.edge)).apply point,
    fun edge further =>
      (carrier.compose ((anchor.factor edge).arrow shape anchor.edge) (shape.arrow further) point).trans
        (congrArg (fun move => (carrier.arrow move).apply point) (anchor.composition edge further))⟩
  natural point sub := Subtype.ext (funext fun _ => funext fun edge =>
    (carrier.arrow ((anchor.factor edge).arrow shape anchor.edge)).natural point sub)

private theorem recover_head {d : Nat} (point : (carrier.carrier (shape.sort anchor.next)).At d) :
    ((recover shape i anchor).apply point).val anchor.edge = point :=
  (congrArg (fun move => (carrier.arrow move).apply point) anchor.identity).trans (carrier.identity point)

private theorem recover_at {j k : shape.Node} (first : shape.Edge i j) {edge : shape.Edge i k}
    (through : Through shape first edge) {d : Nat} (value : (matching shape carrier i).At d) :
    (carrier.arrow (through.arrow shape first)).apply (value.val first) = value.val edge := by
  cases through with
  | head => exact carrier.identity _
  | tail next => exact value.property first next

private theorem index_at {j : shape.Node} (edge : shape.Edge i j) {d : Nat}
    (point : (AtAnchor shape i project anchor).At d) :
    (project.component (shape.sort j)).apply (((recover shape i anchor).apply point.val.2).val edge) =
      (base.arrow (shape.arrow edge)).apply point.val.1 :=
  ((project.commutes ((anchor.factor edge).arrow shape anchor.edge) point.val.2).symm.trans
    (congrArg (base.arrow ((anchor.factor edge).arrow shape anchor.edge)).apply point.property)).trans
    ((base.compose (shape.arrow anchor.edge) ((anchor.factor edge).arrow shape anchor.edge) point.val.1).trans
      (congrArg (fun move => (base.arrow move).apply point.val.1) ((anchor.factor edge).factorization shape anchor.edge).symm))

/-- When every proper outgoing edge factors through one boundary anchor,
    the full relative matching object is its literal anchored pullback. -/
def chart : Iso (Root shape i project) (AtAnchor shape i project anchor) where
  forward := ⟨fun point => ⟨(point.val.1, point.val.2.val anchor.edge),
    congrArg (fun values => values.val anchor.edge) point.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.1, (recover shape i anchor).apply point.val.2),
    Subtype.ext (funext fun _ => funext fun edge => index_at shape i project anchor edge point)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((recover shape i anchor).natural point.val.2 sub))⟩
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    recover_at shape i anchor.edge (anchor.factor edge) point.val.2)))
  forward_backward point := Subtype.ext (Prod.ext rfl (recover_head shape i anchor point.val.2))

theorem chart_matching : (relativeMatching shape project i).thenMap (chart shape i project anchor).forward =
    ⟨fun point => ⟨((project.component (shape.sort i)).apply point, (carrier.arrow (shape.arrow anchor.edge)).apply point),
      (project.commutes (shape.arrow anchor.edge) point).symm⟩,
      fun point sub => Subtype.ext (Prod.ext ((project.component (shape.sort i)).natural point sub)
        ((carrier.arrow (shape.arrow anchor.edge)).natural point sub))⟩ := rfl

end NatCubical.Glue.Sections.SignatureReedyMatchingAnchor
