import CubicalSignatureNativeSmallAttachmentRoofConnector
import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofConnectorModels

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeJointMappingPathFactorization (Apex forget matchLeft)
open SignatureNativeJointRefinementConnector (connector_small)
open SignatureNativeSmallAttachmentRoofConnector
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_marked nameArrow_preserves rawMatch)
open SignatureNativeSmallKanDisplay (encode decode encode_decode decode_preserves iso model)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

private theorem encode_preserves {E Q : Context.{u}} (over : Map E Q) (small : Small.{u} E)
    (kan : Kan Cofibrations.original over) : (encode over small).Preserves kan (model over small kan).kan := by
  intro d box allowed
  have injective : Function.Injective (@(decode over small).value.apply d) := by
    intro first next reads
    exact ((iso over small).backward_forward first).symm.trans
      ((congrArg (encode over small).value.apply reads).trans ((iso over small).backward_forward next))
  apply injective
  have inverse (point : E.At d) :
      (decode over small).value.apply ((encode over small).value.apply point) = point :=
    (iso over small).forward_backward point
  have back : (decode over small).mapBox ((encode over small).mapBox box) = box :=
    Box.ext_components rfl rfl (inverse box.cap) (fun _ _ _ => (iso over small).forward_backward _)
  exact (inverse (kan.compose box allowed)).trans
    ((kan.compose_equal back allowed allowed).symm.trans ((decode_preserves over small kan) ((encode over small).mapBox box) allowed).symm)

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} (first next : Roof arity cell (X := X) (Y := Y))
  (edge : Cocycle.Refinement (@Marks B P arity cell) first next)

private abbrev nameTerm {roof : Roof arity cell (X := X) (Y := Y)}
    (motion : Normalization arity cell roof) :
    FamilyMap (snd cell (arity.space roof.apex.old)) (normalProject arity cell roof) (Map.identityMap _) where
  value := (motion.atEnd true).value
  over point := (congrArg (fun pair => pair.val.2.val.2) ((motion.atEnd true).over point)).trans
    (roof.apex.name.over point.swap)

/-- A geometric roof after joining its old name to the chosen checked
    name, using the exact physical Kan operation on its path apex. -/
def normalModel {roof : Roof arity cell (X := X) (Y := Y)}
    (motion : Normalization arity cell roof) (small : Small.{u} (physical arity cell roof)) : Model (attachment arity cell) :=
  nameModel arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion)

section NormalLegs

private def swap {A D : Context.{u}} : Map (Product A D) (Product D A) := ⟨Prod.swap, fun _ _ => rfl⟩

variable {roof : Roof arity cell (X := X) (Y := Y)}
  (motion : Normalization arity cell roof) (small : Small.{u} (physical arity cell roof))

private theorem normalLeft_reads :
    (nameTerm arity cell motion).value.thenMap (towardLeft arity cell roof).value =
      (tensor (Map.identityMap cell) (arity.change roof.left.old)).thenMap (rawName arity cell X) :=
  (Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.2.val.1) ((motion.atEnd true).over point)).trans
    ((congrArg (rawName arity cell roof.apex).thenMap
      (SignatureNativeJointMappingPathFactorization.graph_left roof.left.display.value roof.right.display.value)).trans
      (congrArg (swap.thenMap) roof.left.reads))

private theorem normalRight_reads :
    (nameTerm arity cell motion).value.thenMap (towardRight arity cell roof).value =
      (tensor (Map.identityMap cell) (arity.change roof.right.old)).thenMap (rawName arity cell Y) :=
  (Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.1.val.1) ((motion.atEnd true).over point)).trans
    ((congrArg (rawName arity cell roof.apex).thenMap
      (SignatureNativeJointMappingPathFactorization.graph_right roof.right.display.value)).trans
      (congrArg (swap.thenMap) roof.right.reads))

def normalLeft : Arrow (normalModel arity cell motion small) X :=
  nameArrow arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion) roof.left.old (towardLeft arity cell roof) (normalLeft_reads arity cell motion)

def normalRight : Arrow (normalModel arity cell motion small) Y :=
  nameArrow arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion) roof.right.old (towardRight arity cell roof) (normalRight_reads arity cell motion)

theorem normalLeft_preserves :
    (normalLeft arity cell motion small).display.value.Preserves
      (normalModel arity cell motion small).family.kan X.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion) roof.left.old (towardLeft arity cell roof) (normalLeft_reads arity cell motion)
    (SignatureNativeJointMappingPathFactorization.simultaneous_left roof.left.display.value roof.right.display.value
      X.family.kan Y.family.kan (Classical.choice roof.cover.2))

theorem normalRight_preserves :
    (normalRight arity cell motion small).display.value.Preserves
      (normalModel arity cell motion small).family.kan Y.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion) roof.right.old (towardRight arity cell roof) (normalRight_reads arity cell motion)
    (SignatureNativeJointMappingPathFactorization.simultaneous_right roof.left.display.value roof.right.display.value
      X.family.kan Y.family.kan (Classical.choice roof.cover.2))

theorem normalLeft_marked : Marked (attachment arity cell) (normalLeft arity cell motion small) :=
  nameArrow_marked arity cell roof.apex.old (normalProject arity cell roof) small (physicalKan arity cell roof)
    (nameTerm arity cell motion) roof.left.old (towardLeft arity cell roof) (normalLeft_reads arity cell motion)
    roof.cover.1 (SignatureNativeJointMappingPathFactorization.refinedLeftUniform roof.left.display.value
      roof.right.display.value (Classical.choice roof.cover.2) Y.family.kan)

def normalRoof : Roof arity cell (X := X) (Y := Y) where
  apex := normalModel arity cell motion small
  left := normalLeft arity cell motion small
  right := normalRight arity cell motion small
  cover := normalLeft_marked arity cell motion small

end NormalLegs

variable (motion₀ : Normalization arity cell first) (motion₁ : Normalization arity cell next)
  (starts₀ : (motion₀.atEnd false).value = geometricName arity cell first)
  (starts₁ : (motion₁.atEnd false).value = geometricName arity cell next)
  (small₀ : Small.{u} (physical arity cell first)) (small₁ : Small.{u} (physical arity cell next))

private abbrev rawTerm := selectedTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁
private abbrev rawSmall := connector_small (refine arity cell first next edge) small₀ small₁
private abbrev rawBase := connectorProjection arity cell first next edge
private abbrev rawKan := chosen arity cell first next edge

def apex : Model (attachment arity cell) :=
  nameModel arity cell first.apex.old (rawBase arity cell first next edge)
    (rawSmall arity cell first next edge small₀ small₁) (rawKan arity cell first next edge)
    (rawTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁)

private abbrev lhs := normalModel arity cell motion₀ small₀
private abbrev rhs := normalModel arity cell motion₁ small₁

private abbrev firstLeg := (toFirst arity cell first next edge).thenFamily (encode (normalProject arity cell first) small₀)
private abbrev nextLeg := (toNext arity cell first next edge).thenFamily (encode (normalProject arity cell next) small₁)

private def firstMove : FamilyMap (rawBase arity cell first next edge)
    (normalModel arity cell motion₀ small₀).project (arity.change (P.models.id first.apex.old)) where
  value := (firstLeg arity cell first next edge small₀).value
  over point := ((firstLeg arity cell first next edge small₀).over point).trans
    (congrArg (fun map => map.apply ((rawBase arity cell first next edge).apply point)) (arity.change_id first.apex.old)).symm

private theorem left_reads :
    (rawTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁).value.thenMap
      (firstMove arity cell first next edge motion₀ small₀).value =
    (tensor (Map.identityMap cell) (arity.change (P.models.id first.apex.old))).thenMap
      (rawName arity cell (normalModel arity cell motion₀ small₀)) := by
  have straight := congrArg (fun map => map.thenMap (encode (normalProject arity cell first) small₀).value)
    (selectedName_left arity cell first next edge motion₀ motion₁ starts₀ starts₁)
  apply straight.trans
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg ((lhs arity cell first motion₀ small₀).name.value.apply ∘ fun value => (value, point.1))
    (congrArg (fun map => map.apply point.2) (arity.change_id first.apex.old)).symm

def left : Arrow (apex arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) (lhs arity cell first motion₀ small₀) :=
  nameArrow arity cell first.apex.old (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)
    (rawKan arity cell first next edge) (rawTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁)
    (P.models.id first.apex.old) (firstMove arity cell first next edge motion₀ small₀)
    (left_reads arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀)

def right : Arrow (apex arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) (rhs arity cell next motion₁ small₁) :=
  nameArrow arity cell first.apex.old (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)
    (rawKan arity cell first next edge) (rawTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁)
    edge.value.old (nextLeg arity cell first next edge small₁)
    (congrArg (fun map => map.thenMap (encode (normalProject arity cell next) small₁).value)
      (selectedName_right arity cell first next edge motion₀ motion₁ starts₀ starts₁))

abbrev fromFirst := left arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁
abbrev fromNext := right arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁

theorem left_preserves :
    (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).display.value.Preserves
      (apex arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).family.kan
      (normalModel arity cell motion₀ small₀).family.kan := by
  have keep : (firstLeg arity cell first next edge small₀).Preserves
      (rawKan arity cell first next edge) (normalModel arity cell motion₀ small₀).family.kan :=
    FamilyMap.Preserves.thenFamily (toFirst_preserves arity cell first next edge)
      (encode_preserves (normalProject arity cell first) small₀ (physicalKan arity cell first))
  have base : arity.change (P.models.id first.apex.old) = Map.identityMap _ := arity.change_id first.apex.old
  suffices transport :
      ∀ {change : Map (arity.space first.apex.old) (arity.space first.apex.old)}
        (move : FamilyMap (rawBase arity cell first next edge) (normalModel arity cell motion₀ small₀).project change),
        change = Map.identityMap _ → move.value = (firstLeg arity cell first next edge small₀).value →
        move.Preserves (rawKan arity cell first next edge) (normalModel arity cell motion₀ small₀).family.kan by
    apply FamilyMap.Preserves.thenFamily
      (decode_preserves (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)
        (rawKan arity cell first next edge))
    exact transport _ base rfl
  intro change move same values
  cases same
  have equal : move = firstLeg arity cell first next edge small₀ := FamilyMap.equal_of_value_eq
    fun point => congrArg (fun value => value.apply point) values
  rw [equal]
  intro d box allowed
  exact keep box allowed

theorem right_preserves :
    (fromNext arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).display.value.Preserves
      (apex arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).family.kan
      (normalModel arity cell motion₁ small₁).family.kan :=
  FamilyMap.Preserves.thenFamily
    (decode_preserves (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)
      (rawKan arity cell first next edge))
    (FamilyMap.Preserves.thenFamily (toNext_preserves arity cell first next edge)
      (encode_preserves (normalProject arity cell next) small₁ (physicalKan arity cell next)))

private def leftMatchUniform :
    UniformFillers (over := rawMatch arity cell first.apex.old (rawBase arity cell first next edge) (target := normalModel arity cell motion₀ small₀)
      (P.models.id first.apex.old) (firstMove arity cell first next edge motion₀ small₀)) Cofibrations.original := by
  let firstOver := normalProject arity cell first
  let firstName := encode firstOver small₀
  let firstRead := decode firstOver small₀
  let change := arity.change (P.models.id first.apex.old)
  let target := (normalModel arity cell motion₀ small₀).project
  let recover : Map (change.pullback target) (physical arity cell first) :=
    (change.pullbackProjection target).thenMap firstRead.value
  let rename : Map (physical arity cell first) (change.pullback target) := {
    apply point := ⟨(firstName.value.apply point, firstOver.apply point),
      congrArg (fun map => map.apply (firstOver.apply point)) (arity.change_id first.apex.old)⟩
    natural point sub := Subtype.ext (Prod.ext (firstName.value.natural point sub) (firstOver.natural point sub)) }
  exact UniformFillers.retract (larger := (toFirst arity cell first next edge).value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := recover
      backBase := rename
      intoSquare point := ((iso firstOver small₀).forward_backward ((toFirst arity cell first next edge).value.apply point)).symm
      backSquare point := Subtype.ext (Prod.ext rfl ((toFirst arity cell first next edge).over point).symm)
      domainCancel _ := rfl
      baseCancel point := Subtype.ext (Prod.ext ((iso firstOver small₀).backward_forward point.val.1)
        ((firstRead.over point.val.1).trans
          (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (arity.change_id first.apex.old))))) }
    (toFirst_uniform arity cell first next edge)

theorem left_marked : Marked (attachment arity cell)
    (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) :=
  nameArrow_marked arity cell first.apex.old (rawBase arity cell first next edge) (target := normalModel arity cell motion₀ small₀) (rawSmall arity cell first next edge small₀ small₁)
    (rawKan arity cell first next edge) (rawTerm arity cell first next edge motion₀ motion₁ starts₀ starts₁)
    (P.models.id first.apex.old) (firstMove arity cell first next edge motion₀ small₀)
    (left_reads arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀)
    (P.identityMarked first.apex.old) (leftMatchUniform arity cell first next edge motion₀ small₀)

private theorem through {T : Context.{u}}
    (newLeg : Map (Apex (refine arity cell first next edge)) (physical arity cell first))
    (otherLeg : Map (Apex (refine arity cell first next edge)) (physical arity cell next))
    (fixed₀ : Map (physical arity cell first) T) (fixed₁ : Map (physical arity cell next) T)
    (same : newLeg.thenMap fixed₀ = otherLeg.thenMap fixed₁) :
    (((newLeg.thenMap (encode (normalProject arity cell first) small₀).value).thenMap
      (decode (normalProject arity cell first) small₀).value).thenMap fixed₀) =
    (((otherLeg.thenMap (encode (normalProject arity cell next) small₁).value).thenMap
      (decode (normalProject arity cell next) small₁).value).thenMap fixed₁) :=
  (congrArg (fun map => (newLeg.thenMap map).thenMap fixed₀) (encode_decode (normalProject arity cell first) small₀)).trans
    (same.trans ((congrArg (fun map => (otherLeg.thenMap map).thenMap fixed₁)
      (encode_decode (normalProject arity cell next) small₁)).symm))

theorem fixed_left :
    Arrow.thenDo (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
      (normalLeft arity cell motion₀ small₀) =
    Arrow.thenDo (fromNext arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
      (normalLeft arity cell motion₁ small₁) :=
  Arrow.ext ((P.models.id_then first.left.old).trans (congrArg Arrow.old edge.left).symm)
    (congrArg (decode (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)).value.thenMap
      (through arity cell first next edge small₀ small₁ (toFirst arity cell first next edge).value (toNext arity cell first next edge).value
        (towardLeft arity cell first).value (towardLeft arity cell next).value (to_fixed_left arity cell first next edge)))

theorem fixed_right :
    Arrow.thenDo (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
      (normalRight arity cell motion₀ small₀) =
    Arrow.thenDo (fromNext arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
      (normalRight arity cell motion₁ small₁) :=
  Arrow.ext ((P.models.id_then first.right.old).trans (congrArg Arrow.old edge.right).symm)
    (congrArg (decode (rawBase arity cell first next edge) (rawSmall arity cell first next edge small₀ small₁)).value.thenMap
      (through arity cell first next edge small₀ small₁ (toFirst arity cell first next edge).value (toNext arity cell first next edge).value
        (towardRight arity cell first).value (towardRight arity cell next).value (to_fixed_right arity cell first next edge)))

/-- A marked common refinement in the genuine ambient roof category.
    Both composites to the fixed endpoint objects are exact. -/
def common : Roof arity cell (X := X) (Y := Y) where
  apex := apex arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁
  left := Arrow.thenDo (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
    (normalLeft arity cell motion₀ small₀)
  right := Arrow.thenDo (fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁)
    (normalRight arity cell motion₀ small₀)
  cover := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment arity cell)).composition
    (left_marked arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) (normalLeft_marked arity cell motion₀ small₀)

def refineFirst : Cocycle.Refinement (@Marks B P arity cell)
    (common arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) (normalRoof arity cell motion₀ small₀) :=
  ⟨fromFirst arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁, rfl, rfl⟩

def refineNext : Cocycle.Refinement (@Marks B P arity cell)
    (common arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁) (normalRoof arity cell motion₁ small₁) :=
  ⟨fromNext arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁,
    (fixed_left arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).symm,
    (fixed_right arity cell first next edge motion₀ motion₁ starts₀ starts₁ small₀ small₁).symm⟩

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofConnectorModels
