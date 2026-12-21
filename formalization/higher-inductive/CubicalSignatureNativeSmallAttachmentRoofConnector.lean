import CubicalSignatureNativeJointRefinementConnector
import CubicalSignatureOperationalHypercovers
import CubicalSignatureNativeSmallAttachmentProducts

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofConnector

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeJointMappingPathFactorization
open SignatureNativeJointPathRefinements
open SignatureNativeJointRefinementConnector
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u})

abbrev Models := category (attachment arity cell)
abbrev Marks {X Y : (Models arity cell).Obj} (f : (Models arity cell).Hom X Y) := Marked (attachment arity cell) f
abbrev Roof {X Y : (Models arity cell).Obj} := Cocycle (@Marks B P arity cell) X Y

variable {X Y : Model (attachment arity cell)} (first next : Roof arity cell (X := X) (Y := Y))
  (edge : Cocycle.Refinement (@Marks B P arity cell) first next)

private def swap {A D : Context.{u}} : Map (Product A D) (Product D A) := ⟨Prod.swap, fun _ _ => rfl⟩

abbrev rawName (source : Model (attachment arity cell)) : Map (Product cell (arity.space source.old)) source.total :=
  swap.thenMap source.name.value

abbrev namedBase : Map (Product cell (arity.space first.apex.old)) (Product cell (arity.space next.apex.old)) :=
  tensor (Map.identityMap cell) (arity.change edge.value.old)

private theorem change_left : (arity.change edge.value.old).thenMap (arity.change next.left.old) = arity.change first.left.old :=
  (arity.change_comp edge.value.old next.left.old).symm.trans
    (congrArg (fun arrow => arity.change arrow.old) edge.left)

private theorem change_right : (arity.change edge.value.old).thenMap (arity.change next.right.old) = arity.change first.right.old :=
  (arity.change_comp edge.value.old next.right.old).symm.trans
    (congrArg (fun arrow => arity.change arrow.old) edge.right)

private theorem edge_left : edge.value.value.thenMap next.left.value = first.left.value :=
  congrArg Arrow.value edge.left

private theorem edge_right : edge.value.value.thenMap next.right.value = first.right.value :=
  congrArg Arrow.value edge.right

abbrev physical (roof : Roof arity cell (X := X) (Y := Y)) := Apex roof.right.display.value
abbrev paired (roof : Roof arity cell (X := X) (Y := Y)) := joint roof.left.display.value roof.right.display.value
abbrev geometricName (roof : Roof arity cell (X := X) (Y := Y)) :=
  (rawName arity cell roof.apex).thenMap (graph roof.right.display.value)

def pairChange := changePair (leftOver := X.project) (rightOver := Y.project)
  (change_left arity cell first next edge) (change_right arity cell first next edge)

def refine : FamilyMap (paired arity cell first) (paired arity cell next) (pairChange arity cell first next edge).value :=
  refinedMap (change_left arity cell first next edge) (change_right arity cell first next edge) first.left.display.value
    first.right.display.value next.left.display.value next.right.display.value edge.value.display.value
    (edge_left arity cell first next edge) (edge_right arity cell first next edge)

theorem graph_name_commutes :
    (geometricName arity cell first).thenMap (refine arity cell first next edge).value =
      (namedBase arity cell first next edge).thenMap (geometricName arity cell next) :=
  (congrArg (rawName arity cell first.apex).thenMap (pathChange_graph
    (change_right arity cell first next edge) first.right.display.value next.right.display.value
    edge.value.display.value (edge_right arity cell first next edge))).trans
      (congrArg (fun name => (swap.thenMap name).thenMap (graph next.right.display.value)) edge.value.reads)

theorem pairChange_preserves :
    (pairChange arity cell first next edge).Preserves
      (pairKan (leftBase := arity.change first.left.old) (rightBase := arity.change first.right.old) X.family.kan Y.family.kan)
      (pairKan (leftBase := arity.change next.left.old) (rightBase := arity.change next.right.old) X.family.kan Y.family.kan) :=
  changePair_preserves (change_left arity cell first next edge) (change_right arity cell first next edge) X.family.kan Y.family.kan

abbrev normalKan (roof : Roof arity cell (X := X) (Y := Y)) :=
  jointKan roof.left.display.value roof.right.display.value (Classical.choice roof.cover.2) Y.family.kan

abbrev normalProject (roof : Roof arity cell (X := X) (Y := Y)) :=
  (forget roof.right.display.value).thenMap roof.apex.project

abbrev physicalKan (roof : Roof arity cell (X := X) (Y := Y)) :=
  simultaneousKan roof.left.display.value roof.right.display.value X.family.kan Y.family.kan (Classical.choice roof.cover.2)

abbrev towardLeft (roof : Roof arity cell (X := X) (Y := Y)) :=
  refinedLeft roof.left.display.value roof.right.display.value

abbrev towardRight (roof : Roof arity cell (X := X) (Y := Y)) :=
  refinedRight roof.right.display.value

abbrev connectorProjection :=
  (forget (refine arity cell first next edge)).thenMap (normalProject arity cell first)

def toFirst :
    FamilyMap (connectorProjection arity cell first next edge) (normalProject arity cell first) (Map.identityMap _) :=
  leftTotal (pairChange arity cell first next edge) (refine arity cell first next edge)

def toNext :
    FamilyMap (connectorProjection arity cell first next edge) (normalProject arity cell next) (arity.change edge.value.old) :=
  rightTotal (pairChange arity cell first next edge) (refine arity cell first next edge)

/-- Canonical operation on the common connector preserves the precise
    operations installed on both normalized endpoint apices. -/
def chosen : Kan Cofibrations.original (connectorProjection arity cell first next edge) :=
  totalKan (pairChange arity cell first next edge) (refine arity cell first next edge)
    (normalKan arity cell first) (normalKan arity cell next) (pairKan X.family.kan Y.family.kan)

theorem toFirst_preserves : (toFirst arity cell first next edge).Preserves (chosen arity cell first next edge)
    (physicalKan arity cell first) :=
  leftTotal_preserves (pairChange arity cell first next edge) (refine arity cell first next edge)
    (normalKan arity cell first) (normalKan arity cell next) (pairKan X.family.kan Y.family.kan)

theorem toNext_preserves : (toNext arity cell first next edge).Preserves (chosen arity cell first next edge)
    (physicalKan arity cell next) :=
  rightTotal_preserves (pairChange arity cell first next edge) (refine arity cell first next edge)
    (normalKan arity cell first) (normalKan arity cell next) (pairKan X.family.kan Y.family.kan)
    (pairKan X.family.kan Y.family.kan) (pairChange_preserves arity cell first next edge)

def toFirst_uniform :
    UniformFillers (over := (toFirst arity cell first next edge).value) Cofibrations.original :=
  left_uniform (refine arity cell first next edge) (normalKan arity cell next)

def jointLift : Kan Cofibrations.original
    (originalJoint (left (refine arity cell first next edge)) (right (refine arity cell first next edge))) :=
  restrictedJointKan (refine arity cell first next edge) (normalKan arity cell next)

theorem to_fixed_left :
    (toFirst arity cell first next edge).value.thenMap (towardLeft arity cell first).value =
      (toNext arity cell first next edge).value.thenMap (towardLeft arity cell next).value :=
  Map.equal_of_apply_eq (fun point =>
    congrArg (fun item => item.val.2.val.1) ((right (refine arity cell first next edge)).over point).symm)

theorem to_fixed_right :
    (toFirst arity cell first next edge).value.thenMap (towardRight arity cell first).value =
      (toNext arity cell first next edge).value.thenMap (towardRight arity cell next).value :=
  Map.equal_of_apply_eq (fun point =>
    congrArg (fun item => item.val.1.val.1) ((right (refine arity cell first next edge)).over point).symm)

abbrev Normalization (roof : Roof arity cell (X := X) (Y := Y)) :=
  RelativeMapHomotopy ((geometricName arity cell roof).thenMap (paired arity cell roof)) (paired arity cell roof)

variable (motion₀ : Normalization arity cell first) (motion₁ : Normalization arity cell next)
  (starts₀ : (motion₀.atEnd false).value = geometricName arity cell first)
  (starts₁ : (motion₁.atEnd false).value = geometricName arity cell next)

/-- The strict named connector for a single refinement of ambient
    globular roofs, over the original two fixed endpoints. -/
abbrev selectedName :=
  normalizedName (refine arity cell first next edge) (namedBase arity cell first next edge)
    (geometricName arity cell first) (geometricName arity cell next) (graph_name_commutes arity cell first next edge)
    motion₀ motion₁ starts₀ starts₁ (normalKan arity cell next)

theorem selectedName_left :
    (selectedName arity cell first next edge motion₀ motion₁ starts₀ starts₁).thenMap
      (left (refine arity cell first next edge)).value = (motion₀.atEnd true).value := rfl

theorem selectedName_right :
    (selectedName arity cell first next edge motion₀ motion₁ starts₀ starts₁).thenMap
      (right (refine arity cell first next edge)).value =
      (namedBase arity cell first next edge).thenMap (motion₁.atEnd true).value :=
  normalizedName_right (refine arity cell first next edge) (namedBase arity cell first next edge)
    (geometricName arity cell first) (geometricName arity cell next) (graph_name_commutes arity cell first next edge)
    motion₀ motion₁ starts₀ starts₁ (normalKan arity cell next)

/-- The connector name has exactly the original source arity. -/
def selectedTerm : FamilyMap (snd cell (arity.space first.apex.old))
    (connectorProjection arity cell first next edge) (Map.identityMap _) where
  value := selectedName arity cell first next edge motion₀ motion₁ starts₀ starts₁
  over point := by
    change (normalProject arity cell first).apply ((motion₀.atEnd true).value.apply point) = point.2
    exact (congrArg (fun pair => pair.val.2.val.2) ((motion₀.atEnd true).over point)).trans
      (first.apex.name.over point.swap)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofConnector
