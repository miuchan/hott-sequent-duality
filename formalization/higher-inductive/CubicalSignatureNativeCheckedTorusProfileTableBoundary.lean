import CubicalSignatureNativeCheckedTorusProfileRoofTable

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileTableBoundary

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory DiagramMap)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusHornReplacement (Original atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusProfileRankSelection (Below)
open SignatureNativeCheckedTorusRelativeRankSelection (displays Motion)
open SignatureNativeCheckedTorusProfileRoofTable (along fromBelow)
open SignatureNativeCheckedTorusRecordedRoofAssembly (roof refine)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u a b

noncomputable section

variable {C : SortCategory.{a,b}} (D : Diagram.{u,a,b} C)
  {J : SortCategory.{u+1,u+1}} (F : Functor J C)

variable (shape : Shape J) (P : PrincipalMatching.Diagram.{u+1,u+1,u+1} J)
  (profile : DiagramMap (displays (along D F)) P)
  (original : ∀ i : shape.Node, Original ((along D F).object (shape.sort i)))
  (boundary : shape.Node → Prop)
  (selected : ∀ i, boundary i → (atQ ((along D F).object (shape.sort i)) seedIn).thenMap
    (original i).map.value = horns ((along D F).object (shape.sort i)))
  (rank : Nat) (table : Below (along D F) shape P profile original boundary selected rank)
  (bounded : ∀ i, shape.rank i < rank)

variable (X Y : RecordedModel D) (marked : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (oldLeft : ∀ i : shape.Node, C.Hom (F.obj (shape.sort i)) X.old)
  (oldRight : ∀ i : shape.Node, C.Hom (F.obj (shape.sort i)) Y.old)
  (coordLeft : ∀ i : shape.Node, Map (P.carrier (shape.sort i)) (D.object X.old).E)
  (coordRight : ∀ i : shape.Node, Map (P.carrier (shape.sort i)) (D.object Y.old).E)
  (compLeft : ∀ i, (profile.component (shape.sort i)).thenMap (coordLeft i) = (D.family (oldLeft i)).value)
  (compRight : ∀ i, (profile.component (shape.sort i)).thenMap (coordRight i) = (D.family (oldRight i)).value)
  (readsLeft : ∀ i, (original i).map.value.thenMap (D.family (oldLeft i)).value =
    (tensor (Map.identityMap Globular.{u}) (D.base (oldLeft i))).thenMap X.geometry.map.value)
  (readsRight : ∀ i, (original i).map.value.thenMap (D.family (oldRight i)).value =
    (tensor (Map.identityMap Globular.{u}) (D.base (oldRight i))).thenMap Y.geometry.map.value)
  (triangleLeft : ∀ {i j} (edge : shape.Edge i j), C.thenDo (F.map (shape.arrow edge)) (oldLeft j) = oldLeft i)
  (triangleRight : ∀ {i j} (edge : shape.Edge i j), C.thenDo (F.map (shape.arrow edge)) (oldRight j) = oldRight i)
  (markLeft : ∀ i, marked (oldLeft i))

private abbrev assembled := fromBelow D F shape P profile original boundary selected rank table bounded X Y (@marked)
  oldLeft oldRight coordLeft coordRight compLeft compRight readsLeft readsRight (@triangleLeft) (@triangleRight) markLeft

/-- At a kept vertex the proof of selection has the original raw cap
    as a literal full recorded model. -/
theorem vertex_fixed (i : shape.Node) (hit : boundary i) :
    (assembled D F shape P profile original boundary selected rank table bounded X Y (@marked)
      oldLeft oldRight coordLeft coordRight compLeft compRight readsLeft readsRight (@triangleLeft) (@triangleRight) markLeft).vertex (.inl i) =
      ⟨F.obj (shape.sort i), ⟨(original i).map, selected i hit⟩⟩ :=
  congrArg (fun row : Motion (along D F) shape original i => RecordedModel.mk (F.obj (shape.sort i)) row.checkedUpper)
    (table.rows.fixed i (bounded i) hit)

private theorem sameArrow {U U' V V' : RecordedModel D} {first : RecordedArrow D U V} {next : RecordedArrow D U' V'}
    (source : U = U') (target : V = V') (old : HEq first.old next.old) : HEq first next := by
  cases source
  cases target
  exact heq_of_eq (RecordedArrow.ext (eq_of_heq old))

private theorem sameRoof {first next : Cocycle (D := models D) (fun {_ _} f => marked f.old) X Y}
    (apex : first.apex = next.apex) (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  rcases first with ⟨a, l, r, cover⟩
  rcases next with ⟨b, l', r', cover'⟩
  change a = b at apex
  subst b
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

/-- A retained vertex agrees with the prescribed entire recorded roof
    once its original checked name and the two strict prefix legs agree. -/
theorem roof_fixed (i : shape.Node) (hit : boundary i)
    (preset : Cocycle (D := models D) (fun {_ _} f => marked f.old) X Y)
    (apex : ⟨F.obj (shape.sort i), ⟨(original i).map, selected i hit⟩⟩ = preset.apex)
    (left : HEq (oldLeft i) preset.left.old) (right : HEq (oldRight i) preset.right.old) :
    roof (assembled D F shape P profile original boundary selected rank table bounded X Y (@marked)
      oldLeft oldRight coordLeft coordRight compLeft compRight readsLeft readsRight (@triangleLeft) (@triangleRight) markLeft) i = preset := by
  have same := (vertex_fixed D F shape P profile original boundary selected rank table bounded X Y (@marked)
    oldLeft oldRight coordLeft coordRight compLeft compRight readsLeft readsRight (@triangleLeft) (@triangleRight) markLeft i hit).trans apex
  exact sameRoof D X Y (@marked) same (sameArrow D same rfl left) (sameArrow D same rfl right)

/-- At fixed endpoints the strict refinement witness is determined by
    the unchanged original prefix map. -/
theorem refinement_heq {first next first' next' : Cocycle (D := models D) (fun {_ _} f => marked f.old) X Y}
    {old : Cocycle.Refinement (D := models D) (fun {_ _} f => marked f.old) first next}
    {new : Cocycle.Refinement (D := models D) (fun {_ _} f => marked f.old) first' next'}
    (source : first = first') (target : next = next') (same : HEq old.value.old new.value.old) : HEq old new := by
  cases source
  cases target
  exact heq_of_eq (@Cocycle.Refinement.ext (models D) (fun {_ _} f => marked f.old) X Y first next old new
    (RecordedArrow.ext (eq_of_heq same)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileTableBoundary
