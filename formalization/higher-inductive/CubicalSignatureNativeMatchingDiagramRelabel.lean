import CubicalSignatureBrownDiagramMatching
import CubicalSignatureNativeJointMatchingRelabel

namespace NatCubical.Glue.Sections.SignatureNativeMatchingDiagramRelabel

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching matchingMap matchingCone relativeMatching)
open CubicalMaps (Iso)
open SignatureNativeJointMatchingRelabel (transferKan)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {X Y : Diagram.{u+1,u+1,u+1} J}

/-- Literal vertex charts compatible with all original diagram edges. -/
structure Charts where
  chart : ∀ i, Iso (X.carrier i) (Y.carrier i)
  natural : ∀ {i j : J.Obj} (edge : J.Hom i j) {d : Nat} (point : (X.carrier i).At d),
    (Y.arrow edge).apply ((chart i).forward.apply point) = (chart j).forward.apply ((X.arrow edge).apply point)

variable (charts : Charts (X := X) (Y := Y))

def forward : DiagramMap X Y where
  component i := (charts.chart i).forward
  commutes edge point := charts.natural edge point

private theorem backward_natural {i j : J.Obj} (edge : J.Hom i j) {d : Nat} (point : (Y.carrier i).At d) :
    (X.arrow edge).apply ((charts.chart i).backward.apply point) = (charts.chart j).backward.apply ((Y.arrow edge).apply point) :=
  ((charts.chart j).backward_forward ((X.arrow edge).apply ((charts.chart i).backward.apply point))).symm.trans
    (congrArg (charts.chart j).backward.apply
      ((charts.natural edge ((charts.chart i).backward.apply point)).symm.trans
        (congrArg (Y.arrow edge).apply ((charts.chart i).forward_backward point))))

variable (shape : Shape J) (node : shape.Node)

private def matchingForward : Map (matching shape X node) (matching shape Y node) where
  apply point := ⟨fun {j} edge => (charts.chart (shape.sort j)).forward.apply (point.val edge),
    fun {_ k} edge further => (charts.natural (shape.arrow further) (point.val edge)).trans
      (congrArg (charts.chart (shape.sort k)).forward.apply (point.property edge further))⟩
  natural point sub := Subtype.ext (funext fun j => funext fun edge =>
    (charts.chart (shape.sort j)).forward.natural (point.val edge) sub)

private def matchingBackward : Map (matching shape Y node) (matching shape X node) where
  apply point := ⟨fun {j} edge => (charts.chart (shape.sort j)).backward.apply (point.val edge),
    fun {_ k} edge further => (backward_natural charts (shape.arrow further) (point.val edge)).trans
      (congrArg (charts.chart (shape.sort k)).backward.apply (point.property edge further))⟩
  natural point sub := Subtype.ext (funext fun j => funext fun edge =>
    (charts.chart (shape.sort j)).backward.natural (point.val edge) sub)

variable {B : Diagram.{u+1,u+1,u+1} J} (project : DiagramMap Y B)

def transported : DiagramMap X B where
  component i := (charts.chart i).forward.thenMap (project.component i)
  commutes edge point := (project.commutes edge ((charts.chart _).forward.apply point)).trans
    (congrArg (project.component _).apply (charts.natural edge point))

private abbrev sourceTarget :=
  (matchingMap shape (transported charts project) node).pullback (matchingCone shape B node)
private abbrev targetTarget :=
  (matchingMap shape project node).pullback (matchingCone shape B node)

private def profileForward : Map (sourceTarget charts shape node project) (targetTarget shape node project) where
  apply point := ⟨(point.val.1, (matchingForward charts shape node).apply point.val.2),
    Subtype.ext (congrArg Subtype.val point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((matchingForward charts shape node).natural point.val.2 sub))

private def profileBackward : Map (targetTarget shape node project) (sourceTarget charts shape node project) where
  apply point := ⟨(point.val.1, (matchingBackward charts shape node).apply point.val.2),
    Subtype.ext (funext fun j => funext fun edge =>
      (congrArg (project.component (shape.sort j)).apply ((charts.chart (shape.sort j)).forward_backward (point.val.2.val edge))).trans
      (congrArg (fun value => value.val edge) point.property))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((matchingBackward charts shape node).natural point.val.2 sub))

def profileIso : Iso (sourceTarget charts shape node project) (targetTarget shape node project) where
  forward := profileForward charts shape node project
  backward := profileBackward charts shape node project
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (charts.chart (shape.sort j)).backward_forward (point.val.2.val edge))))
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (charts.chart (shape.sort j)).forward_backward (point.val.2.val edge))))

theorem relative_chart :
    (relativeMatching shape (transported charts project) node).thenMap (profileIso charts shape node project).forward =
      (charts.chart (shape.sort node)).forward.thenMap (relativeMatching shape project node) :=
  Map.equal_of_apply_eq fun value => Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    (charts.natural (shape.arrow edge) value).symm)))

/-- Relabel every vertex of the entire relative matching problem by
    the strict geometric charts. The profile is unchanged. -/
def readKan (kan : Kan Cofibrations.original (relativeMatching shape project node)) :
    Kan Cofibrations.original (relativeMatching shape (transported charts project) node) :=
  transferKan (charts.chart (shape.sort node)).symm (profileIso charts shape node project).symm
    (Map.equal_of_apply_eq fun value =>
      (((profileIso charts shape node project).backward_forward
        ((relativeMatching shape (transported charts project) node).apply ((charts.chart (shape.sort node)).backward.apply value))).symm.trans
          (congrArg (profileIso charts shape node project).backward.apply
            ((congrArg (fun map => map.apply ((charts.chart (shape.sort node)).backward.apply value))
              (relative_chart charts shape node project)).trans
                (congrArg (relativeMatching shape project node).apply
                  ((charts.chart (shape.sort node)).forward_backward value))))).symm)
    kan

end
end NatCubical.Glue.Sections.SignatureNativeMatchingDiagramRelabel
