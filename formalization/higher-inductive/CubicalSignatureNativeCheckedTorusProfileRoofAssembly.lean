import CubicalSignatureNativeCheckedTorusRecordedRoofAssembly
import CubicalSignatureNativeCheckedTorusProfileRankSelection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRoofAssembly

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open RoofLocalization (Functor)

universe u a b

noncomputable section

variable {C : SortCategory.{a,b}} (D : Diagram.{u,a,b} C)

/-- The two exact exterior name equations at a fixed apex. The
    exterior maps act through the original prescribed profile. -/
structure Exterior (A : C.Obj) (X Y : RecordedModel D) where
  before : Original (D.object A)
  carrier : Context.{u}
  projection : Map (D.object A).E carrier
  first : C.Hom A X.old
  next : C.Hom A Y.old
  left : Map carrier (D.object X.old).E
  right : Map carrier (D.object Y.old).E
  left_component : projection.thenMap left = (D.family first).value
  right_component : projection.thenMap right = (D.family next).value
  left_reads : before.map.value.thenMap (D.family first).value =
    (tensor (Map.identityMap Globular.{u}) (D.base first)).thenMap X.geometry.map.value
  right_reads : before.map.value.thenMap (D.family next).value =
    (tensor (Map.identityMap Globular.{u}) (D.base next)).thenMap Y.geometry.map.value

section Leg

variable {D} {A : C.Obj} (before : Original (D.object A)) {T : Context.{u}}
  (profile : Map (D.object A).E T) (upper : Recorded (D.object A))
  (fixed : upper.map.value.thenMap profile = before.map.value.thenMap profile)
  {Y : RecordedModel D} (old : C.Hom A Y.old) (out : Map T (D.object Y.old).E)
  (component : profile.thenMap out = (D.family old).value)
  (reads : before.map.value.thenMap (D.family old).value =
    (tensor (Map.identityMap Globular.{u}) (D.base old)).thenMap Y.geometry.map.value)

/-- Retain an original strict roof leg when replacing its source name
    by a checker name with exactly the same exterior profile. -/
def leg : RecordedArrow D (⟨A, upper⟩ : RecordedModel D) Y where
  old := old
  agrees := (congrArg upper.map.value.thenMap component.symm).trans
    ((congrArg (fun name => name.thenMap out) fixed).trans
      ((congrArg before.map.value.thenMap component).trans reads))

end Leg

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (prefixFunctor : Functor J C)
  (X Y : RecordedModel D) (marked : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (charts : ∀ i : shape.Node, Exterior D (prefixFunctor.obj (shape.sort i)) X Y)
  (names : ∀ i : shape.Node, Recorded (D.object (prefixFunctor.obj (shape.sort i))))

/-- The actual original-prefix checker vertex read at a selected name. -/
def vertex (i : shape.Node) : RecordedModel D := ⟨prefixFunctor.obj (shape.sort i), names i⟩

variable (fixed : ∀ i, (names i).map.value.thenMap (charts i).projection =
  (charts i).before.map.value.thenMap (charts i).projection)
  (advance : ∀ {i j} (_ : shape.Edge i j), RecordedArrow D (vertex D shape prefixFunctor names i) (vertex D shape prefixFunctor names j))
  (readOld : ∀ {i j} (edge : shape.Edge i j), (advance edge).old = prefixFunctor.map (shape.arrow edge))
  (leftOld : ∀ {i j} (edge : shape.Edge i j), C.thenDo (prefixFunctor.map (shape.arrow edge)) (charts j).first = (charts i).first)
  (rightOld : ∀ {i j} (edge : shape.Edge i j), C.thenDo (prefixFunctor.map (shape.arrow edge)) (charts j).next = (charts i).next)
  (leftMarked : ∀ i, marked (charts i).first)

private abbrev leftLeg (i : shape.Node) : RecordedArrow D (vertex D shape prefixFunctor names i) X :=
  leg (charts i).before (charts i).projection (names i) (fixed i) (charts i).first (charts i).left
    (charts i).left_component (charts i).left_reads

private abbrev rightLeg (i : shape.Node) : RecordedArrow D (vertex D shape prefixFunctor names i) Y :=
  leg (charts i).before (charts i).projection (names i) (fixed i) (charts i).next (charts i).right
    (charts i).right_component (charts i).right_reads

private def bothVertices : Sum shape.Node Bool → RecordedModel D
  | .inl i => vertex D shape prefixFunctor names i
  | .inr false => X
  | .inr true => Y

private def bothLegs (i : shape.Node) : ∀ side : Bool,
    RecordedArrow D (bothVertices D shape prefixFunctor X Y names (.inl i)) (bothVertices D shape prefixFunctor X Y names (.inr side))
  | false => leftLeg D shape prefixFunctor X Y charts names fixed i
  | true => rightLeg D shape prefixFunctor X Y charts names fixed i

/-- The selected profile diagram supplies the original two strict
    roof legs, left marks and all exact refinement triangles. -/
def assemble : SignatureNativeCheckedTorusRecordedRoofAssembly.Data D (fun {_ _} rule => marked rule.old) shape where
  vertex := bothVertices D shape prefixFunctor X Y names
  refine := @advance
  leg := bothLegs D shape prefixFunctor X Y charts names fixed
  refine_comp first next := RecordedArrow.ext
    ((readOld (shape.compose first next)).trans
      ((congrArg prefixFunctor.map (shape.arrow_compose first next)).trans
        ((prefixFunctor.map_comp (shape.arrow first) (shape.arrow next)).trans
          ((congrArg (fun move => C.thenDo move (prefixFunctor.map (shape.arrow next))) (readOld first).symm).trans
            (congrArg (C.thenDo (advance first).old) (readOld next).symm)))))
  triangle {_ j} edge side := by
    cases side
    · exact RecordedArrow.ext ((congrArg (fun move => C.thenDo move (charts j).first) (readOld edge)).trans (leftOld edge))
    · exact RecordedArrow.ext ((congrArg (fun move => C.thenDo move (charts j).next) (readOld edge)).trans (rightOld edge))
  leftMarked := leftMarked

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRoofAssembly
