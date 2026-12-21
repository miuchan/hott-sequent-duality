import CubicalSignatureNativeCheckedTorusProfileRoofAssembly

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRoofTable

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory DiagramMap)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusHornReplacement (Original atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusProfileRankSelection (Below)
open SignatureNativeCheckedTorusRelativeRankSelection (displays)
open SignatureNativeCheckedTorusProfileRoofAssembly (Exterior vertex assemble)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open RoofLocalization (Functor)

universe u a b

noncomputable section

variable {C : SortCategory.{a,b}} (D : Diagram.{u,a,b} C)
  {J : SortCategory.{u+1,u+1}} (F : Functor J C)

/-- The checked display diagram read along the installed prefix functor.
    It retains exact original objects, base maps, and family maps. -/
def along : Diagram.{u,u+1,u+1} J where
  object i := D.object (F.obj i)
  base edge := D.base (F.map edge)
  family edge := D.family (F.map edge)
  point edge := D.point (F.map edge)
  base_id i := (congrArg (fun edge => D.base edge) (F.map_id i)).trans (D.base_id _)
  base_comp first next := (congrArg (fun edge => D.base edge) (F.map_comp first next)).trans (D.base_comp _ _)
  family_id i := (congrArg (fun edge => (D.family edge).value) (F.map_id i)).trans (D.family_id _)
  family_comp first next := (congrArg (fun edge => (D.family edge).value) (F.map_comp first next)).trans (D.family_comp _ _)

variable (shape : Shape J) (P : PrincipalMatching.Diagram.{u+1,u+1,u+1} J)
  (profile : DiagramMap (displays (along D F)) P)
  (original : ∀ i : shape.Node, Original ((along D F).object (shape.sort i)))
  (boundary : shape.Node → Prop)
  (selected : ∀ i, boundary i → (atQ ((along D F).object (shape.sort i)) seedIn).thenMap
    (original i).map.value = horns ((along D F).object (shape.sort i)))
  (rank : Nat) (table : Below (along D F) shape P profile original boundary selected rank)
  (bounded : ∀ i, shape.rank i < rank)

private abbrev names (i : shape.Node) := (table.rows.row i (bounded i)).checkedUpper

private def advance {i j : shape.Node} (edge : shape.Edge i j) : RecordedArrow D
    (vertex D shape F (names D F shape P profile original boundary selected rank table bounded) i)
    (vertex D shape F (names D F shape P profile original boundary selected rank table bounded) j) where
  old := F.map (shape.arrow edge)
  agrees := congrArg (fun line => line.endpoint true) (table.rows.natural edge (bounded i))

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

private def chart (i : shape.Node) : Exterior D (F.obj (shape.sort i)) X Y :=
  ⟨original i, P.carrier (shape.sort i), profile.component (shape.sort i), oldLeft i, oldRight i,
    coordLeft i, coordRight i, compLeft i, compRight i, readsLeft i, readsRight i⟩

/-- Convert the actual profiled rank table into a recorded roof diagram.
    The two original outer legs use their profile equations. Every
    proper refinement keeps its original prefix arrow and strict triangles. -/
def fromBelow := assemble D shape F X Y (@marked)
  (chart D F shape P profile original X Y oldLeft oldRight coordLeft coordRight compLeft compRight readsLeft readsRight)
  (names D F shape P profile original boundary selected rank table bounded)
  (fun i => congrArg (fun line => line.endpoint true) (table.fixesProfile i (bounded i)))
  (fun {_ _} edge => advance D F shape P profile original boundary selected rank table bounded edge)
  (fun {_ _} _ => rfl) (@triangleLeft) (@triangleRight) markLeft

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRoofTable
