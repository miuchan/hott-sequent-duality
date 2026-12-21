import CubicalSignatureNativeCheckedTorusRoofPostMatching
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement
import CubicalKanPreservationDescent

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostConnector

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Marks physical paired normalKan normalProject physicalKan towardLeft towardRight rawName)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel normalRoof normalLeft_marked)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeCheckedTorusRoofPostMatching (step pairMap pair_preserves name name_left name_right)
open SignatureNativeJointMappingPathFactorization (Apex forget pairIndex pairKan)
open SignatureNativeJointRefinementConnector
  (connector_small totalKan leftTotal rightTotal left_uniform leftTotal_preserves rightTotal_preserves)
open SignatureNativeSmallKanDisplay (encode decode iso decode_preserves model)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_marked nameArrow_preserves rawMatch)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev cell := Globular.{u}
private abbrev attached := attachment site.input cell

variable {X Y Z : Model (attached site)}
  {R : Roof site.input cell (X := X) (Y := Y)} (along : Arrow Y Z)
  (first : ReifiedMotion site.input cell R) (next : ReifiedMotion site.input cell (posts site along R))

private abbrev T := posts site along R
private abbrev change := step site R along
private abbrev pair := pairMap site R along
private abbrev projection := (forget (change site along (R := R))).thenMap (normalProject site.input cell R)
private abbrev small := connector_small (change site along (R := R)) first.small next.small
private abbrev choice := totalKan (pair site along (R := R)) (change site along (R := R))
  (normalKan site.input cell R) (normalKan site.input cell (T site along (R := R))) (pairKan X.family.kan Y.family.kan)

private def term : FamilyMap (snd cell (site.input.space R.apex.old))
    (projection site along (R := R)) (Map.identityMap _) where
  value := name site R along first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts
  over point := (congrArg (fun pair => pair.val.2.val.2) ((first.physicalLine.atEnd true).over point)).trans
    (R.apex.name.over point.swap)

private def apex : Model (attached site) :=
  nameModel site.input cell R.apex.old (projection site along (R := R)) (small site along first next)
    (choice site along (R := R)) (term site along first next)

private abbrev before := normalRoof site.input cell first.physicalLine first.small
private abbrev after := normalRoof site.input cell next.physicalLine next.small
private abbrev firstName := encode (normalProject site.input cell R) first.small
private abbrev nextName := encode (normalProject site.input cell (T site along (R := R))) next.small
private abbrev firstLeg := leftTotal (pair site along (R := R)) (change site along (R := R))
private abbrev nextLeg := rightTotal (pair site along (R := R)) (change site along (R := R))

private def retagBase {E Q F : Context.{u}} {e : Map E Q} {f : Map F Q}
    (base : Map Q Q) (same : base = Map.identityMap Q) (arrow : FamilyMap e f (Map.identityMap Q)) :
    FamilyMap e f base :=
  ⟨arrow.value, fun point => (arrow.over point).trans (congrArg (fun map => map.apply (e.apply point)) same).symm⟩

private theorem retagBase_preserves {E Q F : Context.{u}} {e : Map E Q} {f : Map F Q}
    (base : Map Q Q) (same : base = Map.identityMap Q) (arrow : FamilyMap e f (Map.identityMap Q))
    {sourceKan : Kan Cofibrations.original e} {targetKan : Kan Cofibrations.original f}
    (keeps : arrow.Preserves sourceKan targetKan) :
    (retagBase base same arrow).Preserves sourceKan targetKan := by
  cases same
  intro d box allowed
  exact keeps box allowed

private theorem encode_preserves {E Q : Context.{u}} (over : Map E Q) (size : Small.{u} E)
    (kan : Kan Cofibrations.original over) : (encode over size).Preserves kan (model over size kan).kan := by
  have roundtrip : (decode over size).thenFamily (encode over size) =
      FamilyMap.identityFamily (model over size kan).family.projection :=
    FamilyMap.equal_of_value_eq fun point => (iso over size).backward_forward point
  have composite : ((decode over size).thenFamily (encode over size)).Preserves
      (model over size kan).kan (model over size kan).kan :=
    roundtrip.symm ▸ FamilyMap.identity_preserves (model over size kan).kan
  intro d box allowed
  exact FamilyMap.Preserves.cancel_surjective_left
    (fun _ point => ⟨(encode over size).value.apply point, (iso over size).forward_backward point⟩)
    (decode_preserves over size kan) composite box allowed

private abbrev firstArrow := retagBase (site.input.change (P.models.id R.apex.old))
  (site.input.change_id R.apex.old) ((firstLeg site along (R := R)).thenFamily (firstName site first))

private abbrev nextArrow := retagBase (site.input.change (P.models.id R.apex.old))
  (site.input.change_id R.apex.old) ((nextLeg site along (R := R)).thenFamily (nextName site along next))

private theorem first_reads : (term site along first next).value.thenMap (firstArrow site along first).value =
    (tensor (Map.identityMap cell) (site.input.change (P.models.id R.apex.old))).thenMap
      (rawName site.input cell (before site first).apex) :=
  (congrArg (fun map => map.thenMap (firstName site first).value)
    (name_left site R along first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts)).trans
    (Map.equal_of_apply_eq fun {d} (point : (Product cell (site.input.space R.apex.old)).At d) =>
      congrArg ((before site first).apex.name.value.apply ∘ fun value => (value, point.1))
        (congrArg (fun map => map.apply point.2) (site.input.change_id R.apex.old)).symm)

private theorem next_reads : (term site along first next).value.thenMap (nextArrow site along next).value =
    (tensor (Map.identityMap cell) (site.input.change (P.models.id R.apex.old))).thenMap
      (rawName site.input cell (after site along next).apex) :=
  (congrArg (fun map => map.thenMap (nextName site along next).value)
    (name_right site R along first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts)).trans
    (Map.equal_of_apply_eq fun {d} (point : (Product cell (site.input.space R.apex.old)).At d) =>
      congrArg ((after site along next).apex.name.value.apply ∘ fun value => (value, point.1))
        (congrArg (fun map => map.apply point.2) (site.input.change_id R.apex.old)).symm)

private def left : Arrow (apex site along first next) (before site first).apex :=
  nameArrow site.input cell R.apex.old (projection site along (R := R)) (small site along first next)
    (choice site along (R := R)) (term site along first next) (P.models.id R.apex.old)
    (firstArrow site along first) (first_reads site along first next)

private def right : Arrow (apex site along first next) (after site along next).apex :=
  nameArrow site.input cell R.apex.old (projection site along (R := R)) (small site along first next)
    (choice site along (R := R)) (term site along first next) (P.models.id R.apex.old)
    (nextArrow site along next) (next_reads site along first next)

private theorem left_preserves :
    (left site along first next).display.value.Preserves (apex site along first next).family.kan (before site first).apex.family.kan :=
  nameArrow_preserves site.input cell R.apex.old (projection site along (R := R))
    (target := (before site first).apex) (small site along first next)
    (choice site along (R := R)) (term site along first next) (P.models.id R.apex.old)
    (firstArrow site along first) (first_reads site along first next)
    (retagBase_preserves _ (site.input.change_id R.apex.old) _
      (FamilyMap.Preserves.thenFamily
        (leftTotal_preserves (pair site along (R := R)) (change site along (R := R))
          (normalKan site.input cell R) (normalKan site.input cell (T site along (R := R)))
          (pairKan X.family.kan Y.family.kan))
        (encode_preserves (normalProject site.input cell R) first.small (physicalKan site.input cell R))))

private theorem right_preserves (keeps : along.display.value.Preserves Y.family.kan Z.family.kan) :
    (right site along first next).display.value.Preserves (apex site along first next).family.kan (after site along next).apex.family.kan :=
  nameArrow_preserves site.input cell R.apex.old (projection site along (R := R))
    (target := (after site along next).apex) (small site along first next)
    (choice site along (R := R)) (term site along first next) (P.models.id R.apex.old)
    (nextArrow site along next) (next_reads site along first next)
    (retagBase_preserves _ (site.input.change_id R.apex.old) _
      (FamilyMap.Preserves.thenFamily
        (rightTotal_preserves (pair site along (R := R)) (change site along (R := R))
          (normalKan site.input cell R) (normalKan site.input cell (T site along (R := R)))
          (pairKan X.family.kan Y.family.kan) (pairKan X.family.kan Z.family.kan) (pair_preserves site R along keeps))
        (encode_preserves (normalProject site.input cell (T site along (R := R))) next.small
          (physicalKan site.input cell (T site along (R := R))))))

private def leftMatching :
    UniformFillers (over := rawMatch site.input cell R.apex.old (projection site along (R := R))
      (target := (before site first).apex) (P.models.id R.apex.old) (firstArrow site along first)) Cofibrations.original := by
  let over := normalProject site.input cell R
  let encode := firstName site first
  let decode := decode over first.small
  let base := site.input.change (P.models.id R.apex.old)
  let target := (before site first).apex.project
  let read := (base.pullbackProjection target).thenMap decode.value
  let write : Map (physical site.input cell R) (base.pullback target) := {
    apply q := ⟨(encode.value.apply q, over.apply q),
      congrArg (fun map => map.apply (over.apply q)) (site.input.change_id R.apex.old)⟩
    natural q sub := Subtype.ext (Prod.ext (encode.value.natural q sub) (over.natural q sub)) }
  exact UniformFillers.retract (larger := (firstLeg site along (R := R)).value) {
      intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := read
      backBase := write
      intoSquare q := ((iso over first.small).forward_backward ((firstLeg site along (R := R)).value.apply q)).symm
      backSquare q := Subtype.ext (Prod.ext rfl ((firstLeg site along (R := R)).over q).symm)
      domainCancel _ := rfl
      baseCancel q := Subtype.ext (Prod.ext ((iso over first.small).backward_forward q.val.1)
        ((decode.over q.val.1).trans (q.property.symm.trans
          (congrArg (fun map => map.apply q.val.2) (site.input.change_id R.apex.old))))) }
    (left_uniform (change site along (R := R)) (normalKan site.input cell (T site along (R := R))))

private theorem left_marked : Marked (attached site) (left site along first next) :=
  nameArrow_marked site.input cell R.apex.old (projection site along (R := R))
    (target := (before site first).apex) (small site along first next)
    (choice site along (R := R)) (term site along first next)
    (P.models.id R.apex.old) (firstArrow site along first) (first_reads site along first next)
    (P.identityMarked _) (leftMatching site along first)

private abbrev pushedUpper := posts site along (before site first)

private theorem fixed_left :
    (left site along first next).thenDo (pushedUpper site along first).left =
      (right site along first next).thenDo (after site along next).left := by
  refine Arrow.ext rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  let p := (decode (projection site along (R := R)) (small site along first next)).value.apply point
  let out₀ := (firstLeg site along (R := R)).value.apply p
  let out₁ := (nextLeg site along (R := R)).value.apply p
  have same : (towardLeft site.input cell R).value.apply out₀ =
      (towardLeft site.input cell (T site along (R := R))).value.apply out₁ :=
    (congrArg (fun pair => pair.val.2.val.1)
      ((SignatureNativeJointRefinementConnector.right (change site along (R := R))).over p)).symm
  exact (congrArg (towardLeft site.input cell R).value.apply
    ((iso (normalProject site.input cell R) first.small).forward_backward out₀)).trans
    (same.trans ((congrArg (towardLeft site.input cell (T site along (R := R))).value.apply
      ((iso (normalProject site.input cell (T site along (R := R))) next.small).forward_backward out₁)).symm))

private theorem fixed_right :
    (left site along first next).thenDo (pushedUpper site along first).right =
      (right site along first next).thenDo (after site along next).right := by
  refine Arrow.ext rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  let p := (decode (projection site along (R := R)) (small site along first next)).value.apply point
  let out₀ := (firstLeg site along (R := R)).value.apply p
  let out₁ := (nextLeg site along (R := R)).value.apply p
  have same : along.value.apply ((towardRight site.input cell R).value.apply out₀) =
      (towardRight site.input cell (T site along (R := R))).value.apply out₁ :=
    (congrArg (fun pair => pair.val.1.val.1)
      ((SignatureNativeJointRefinementConnector.right (change site along (R := R))).over p)).symm
  exact (congrArg (fun value => along.value.apply ((towardRight site.input cell R).value.apply value))
    ((iso (normalProject site.input cell R) first.small).forward_backward out₀)).trans
    (same.trans ((congrArg (towardRight site.input cell (T site along (R := R))).value.apply
      ((iso (normalProject site.input cell (T site along (R := R))) next.small).forward_backward out₁)).symm))

/-- A marked ambient roof simultaneously refines the postcomposed upper
    roof and the upper roof computed after postcomposition. -/
def common : Roof site.input cell (X := X) (Y := Z) where
  apex := apex site along first next
  left := (left site along first next).thenDo (pushedUpper site along first).left
  right := (left site along first next).thenDo (pushedUpper site along first).right
  cover := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)).composition
    (left_marked site along first next) (before site first).cover

def toPostUpper : Cocycle.Refinement (@Marks K P site.input cell)
    (common site along first next) (posts site along first.upper) :=
  (congrArg (posts site along) first.upper_eq) ▸ ⟨left site along first next, rfl, rfl⟩

def toUpperPost : Cocycle.Refinement (@Marks K P site.input cell)
    (common site along first next) next.upper :=
  next.upper_eq ▸ ⟨right site along first next, (fixed_left site along first next).symm,
    (fixed_right site along first next).symm⟩

private theorem reindex_marked {A U V : Roof site.input cell (X := X) (Y := Z)} (same : U = V)
    (arrow : Cocycle.Refinement (@Marks K P site.input cell) A U)
    (covered : Marked (attached site) arrow.value) :
    Marked (attached site) (same ▸ arrow : Cocycle.Refinement (@Marks K P site.input cell) A V).value := by
  cases same
  exact covered

theorem toPostUpper_marked : Marked (attached site) (toPostUpper site along first next).value :=
  reindex_marked site (A := common site along first next) (U := pushedUpper site along first)
    (congrArg (posts site along) first.upper_eq)
    ⟨left site along first next, rfl, rfl⟩ (left_marked site along first next)

abbrev firstReadArrow := left site along first next
abbrev nextReadArrow := right site along first next
abbrev firstReadArrow_marked := left_marked site along first next
abbrev firstReadArrow_preserves := @left_preserves K P scope site X Y Z R along first next
abbrev nextReadArrow_preserves := @right_preserves K P scope site X Y Z R along first next

abbrev connectorIso : Iso (Apex (change site along (R := R))) (common site along first next).apex.total :=
  (iso (projection site along (R := R)) (small site along first next)).symm

abbrev firstIso : Iso (physical site.input cell R) (before site first).apex.total :=
  (iso (normalProject site.input cell R) first.small).symm

abbrev nextIso : Iso (physical site.input cell (T site along (R := R))) (after site along next).apex.total :=
  (iso (normalProject site.input cell (T site along (R := R))) next.small).symm

abbrev index := pairIndex (leftBase := site.input.change R.left.old) (rightBase := site.input.change R.right.old)
  (leftOver := X.project) (rightOver := Y.project)

theorem connector_projection :
    (connectorIso site along first next).backward.thenMap
      (((forget (change site along (R := R))).thenMap (paired site.input cell R)).thenMap (index site (R := R))) =
    (common site along first next).apex.project :=
  Map.equal_of_apply_eq fun point => (decode (projection site along (R := R)) (small site along first next)).over point

theorem connector_first :
    (connectorIso site along first next).backward.thenMap
      ((SignatureNativeJointRefinementConnector.left (change site along (R := R))).value.thenMap (firstIso site first).forward) =
    (firstReadArrow site along first next).value := rfl

theorem connector_next :
    (connectorIso site along first next).backward.thenMap
      ((SignatureNativeJointRefinementConnector.right (change site along (R := R))).value.thenMap (nextIso site along next).forward) =
    (nextReadArrow site along first next).value := rfl

private theorem reindex_keeps {A U V : Roof site.input cell (X := X) (Y := Z)} (same : U = V)
    (arrow : Cocycle.Refinement (@Marks K P site.input cell) A U)
    (keeps : arrow.value.display.value.Preserves A.apex.family.kan U.apex.family.kan) :
    (same ▸ arrow : Cocycle.Refinement (@Marks K P site.input cell) A V).value.display.value.Preserves
      A.apex.family.kan V.apex.family.kan := by
  cases same
  exact keeps

/-- The connector meets the postcomposed upper roof by a chosen-Kan map. -/
theorem toPostUpper_preserves : (toPostUpper site along first next).value.display.value.Preserves
    (common site along first next).apex.family.kan (posts site along first.upper).apex.family.kan :=
  reindex_keeps site (A := common site along first next) (U := pushedUpper site along first)
    (congrArg (posts site along) first.upper_eq)
    ⟨left site along first next, rfl, rfl⟩ (left_preserves site along first next)

/-- The other leg also preserves chosen Kan when the target substitution does. -/
theorem toUpperPost_preserves (keeps : along.display.value.Preserves Y.family.kan Z.family.kan) :
    (toUpperPost site along first next).value.display.value.Preserves
      (common site along first next).apex.family.kan next.upper.apex.family.kan :=
  reindex_keeps site (A := common site along first next) (U := after site along next) next.upper_eq
    ⟨right site along first next, (fixed_left site along first next).symm, (fixed_right site along first next).symm⟩
    (right_preserves site along first next keeps)

/-- The raw connector projections have the same composite to each
    fixed outer endpoint before reindexing the two upper apex labels. -/
abbrev fixed_left_read := @fixed_left K P scope site X Y Z R along first next
abbrev fixed_right_read := @fixed_right K P scope site X Y Z R along first next

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostConnector
