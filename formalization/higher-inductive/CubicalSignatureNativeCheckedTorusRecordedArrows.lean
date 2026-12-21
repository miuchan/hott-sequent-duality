import CubicalSignatureNativeCheckedTorusRecordedGuard

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedArrows

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary BoundaryMap Diagram)
open SignatureNativeCheckedTorusRecordedGuard (horns edgeK horn_next named_loop_natural seedIn cellIn Recorded present
  readMember read_present present_read record_seed record_cell preserve_cell_iff)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (ClockSquare boundaryInclusion)
open SignatureNativeTorusSquareCubeChart (nameBlock readBlock readBlock_nameBlock fuseMap)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixCellAttachmentCubes (product_ext)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)
open RoofLocalization (Functor)

universe u x y

noncomputable section

/-- The entire two-horn seed, with its original wedge, is a literal
    named attachment. A map must preserve its complete cube data. -/
abbrev PreservesHorns (S T : CheckedBoundary.{u}) (base : Map S.scope.total T.scope.total) (move : Map S.E T.E) :=
  (horns S).thenMap move = (tensor (Map.identityMap FilledWedge.{u}) base).thenMap (horns T)

/-- Strictly preserving the two whole horns preserves each selected
    result loop, including its entire exterior dependence. -/
theorem preserves_sides {S T : CheckedBoundary.{u}} {base : Map S.scope.total T.scope.total} {move : Map S.E T.E}
    (whole : PreservesHorns S T base move) (side : Bool) :
    (S.loop side).thenMap (applyPaths move) = base.thenMap (T.loop side) := by
  apply Map.equal_of_apply_eq
  intro d p
  have compare : (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).thenMap move =
      nameBlock T.E (n := 1) (d := d) ((T.loop side).apply (base.apply p)) := by
    apply Map.equal_of_apply_eq
    rintro e ⟨tick, outer⟩
    induction outer using Quot.ind with
    | mk outer =>
      let q := S.scope.total.restrict p outer
      have edge := congrArg (fun map => map.apply ((faceMap globular.{u}).apply ((edgeK side).apply tick), q)) whole
      exact (congrArg move.apply (named_loop_natural S side p outer tick)).trans
        ((congrArg move.apply (horn_next S side tick q).symm).trans
          (edge.trans ((horn_next T side tick (base.apply q)).trans
            ((congrArg (fun param => (nameBlock T.E (n := 1) (d := e) ((T.loop side).apply param)).apply
                (tick, genericCube e)) (base.natural p outer).symm).trans
              (named_loop_natural T side (base.apply p) outer tick).symm))))
  have mapsName : (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).thenMap move =
      nameBlock T.E (n := 1) (d := d) (move.apply ((S.loop side).apply p)) :=
    congrArg (fuseMap 1 d).thenMap (nameMap_natural move ((S.loop side).apply p))
  exact (readBlock_nameBlock T.E _).symm.trans
    ((congrArg (readBlock T.E (n := 1) (d := d)) (mapsName.symm.trans compare)).trans (readBlock_nameBlock T.E _))

private abbrev preservesRecord {S T : CheckedBoundary.{u}} (first : Recorded S) (next : Recorded T)
    (base : Map S.scope.total T.scope.total) (move : Map S.E T.E) :=
  first.map.value.thenMap move = (tensor (Map.identityMap Globular.{u}) base).thenMap next.map.value

private theorem record_preserves_horns {S T : CheckedBoundary.{u}} (first : Recorded S) (next : Recorded T)
    {base : Map S.scope.total T.scope.total} {move : Map S.E T.E}
    (preserves : preservesRecord first next base move) : PreservesHorns S T base move :=
  (congrArg (fun name => name.thenMap move) first.selected_seed.symm).trans
    ((congrArg (tensor seedIn (Map.identityMap S.scope.total)).thenMap preserves).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) base).thenMap next.selected_seed))

/-- Both the whole recorded seed and the full new cell are tested.
    The latter test is exactly preservation of the native fifth proof. -/
theorem preserve_present_iff {S T : CheckedBoundary.{u}} (first : MemberAt S.code.name) (next : MemberAt T.code.name)
    (base : Map S.scope.total T.scope.total) (move : Map S.E T.E) :
    preservesRecord (present S first) (present T next) base move ↔
      PreservesHorns S T base move ∧
      ∀ {d} (p : S.scope.total.At d),
        move.apply (S.value (first.term.name.apply p)) = T.value (next.term.name.apply (base.apply p)) := by
  constructor
  · intro same
    refine ⟨record_preserves_horns (present S first) (present T next) same, ?_⟩
    exact (preserve_cell_iff S first next base move).mp
      ((congrArg (fun name => name.thenMap move) (record_cell S first).symm).trans
        ((congrArg (tensor cellIn (Map.identityMap S.scope.total)).thenMap same).trans
          (congrArg (tensor (Map.identityMap ClockSquare.{u}) base).thenMap (record_cell T next))))
  · rintro ⟨fixed, square⟩
    apply product_ext boundaryInclusion.{u} (faceMap globular.{u}) S.scope.total
    · exact (congrArg (fun name => name.thenMap move) (record_seed S first)).trans
        (fixed.trans (congrArg (tensor (Map.identityMap FilledWedge.{u}) base).thenMap (record_seed T next).symm))
    · exact (congrArg (fun name => name.thenMap move) (record_cell S first)).trans
        (((preserve_cell_iff S first next base move).mpr (fun p => square p)).trans
          (congrArg (tensor (Map.identityMap ClockSquare.{u}) base).thenMap (record_cell T next).symm))

section Categories

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C)

/-- A literal fifth model remembers the checked term and requires its
    strict arrows to preserve the two whole chosen horns as well. -/
def WithHorns : SortCategory where
  Obj := D.Model
  Hom X Y := {f : D.Arrow X Y // PreservesHorns (D.object X.old) (D.object Y.old)
    (D.base f.old.val) (D.family f.old.val).value}
  id X := ⟨Diagram.Arrow.id X, by
    change PreservesHorns _ _ (D.base (C.id X.old)) (D.family (C.id X.old)).value
    unfold PreservesHorns
    rw [D.family_id, D.base_id]
    rfl⟩
  thenDo f g := ⟨f.val.thenMap g.val, by
    change PreservesHorns _ _ (D.base (C.thenDo f.val.old.val g.val.old.val))
      (D.family (C.thenDo f.val.old.val g.val.old.val)).value
    unfold PreservesHorns
    rw [D.family_comp, D.base_comp]
    exact (congrArg (fun name => name.thenMap (D.family g.val.old.val).value) f.property).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base f.val.old.val)).thenMap g.property)⟩
  id_then f := Subtype.ext (D.models.id_then f.val)
  then_id f := Subtype.ext (D.models.then_id f.val)
  assoc f g h := Subtype.ext (D.models.assoc f.val g.val h.val)

/-- Globular attachment models in the corresponding displayed families
    with precisely the selected full horn seed at every native object. -/
structure RecordedModel where
  old : C.Obj
  geometry : Recorded (D.object old)

structure RecordedArrow (X Y : RecordedModel D) where
  old : C.Hom X.old Y.old
  agrees : preservesRecord X.geometry Y.geometry (D.base old) (D.family old).value

namespace RecordedArrow

variable {D} {X Y Z : RecordedModel D}

theorem ext {first next : RecordedArrow D X Y} (same : first.old = next.old) : first = next := by
  cases first
  cases next
  cases same
  rfl

def id (X : RecordedModel D) : RecordedArrow D X X where
  old := C.id X.old
  agrees := by
    unfold preservesRecord
    rw [D.family_id, D.base_id]
    rfl

def thenMap (f : RecordedArrow D X Y) (g : RecordedArrow D Y Z) : RecordedArrow D X Z where
  old := C.thenDo f.old g.old
  agrees := by
    unfold preservesRecord
    rw [D.family_comp, D.base_comp]
    exact (congrArg (fun name => name.thenMap (D.family g.old).value) f.agrees).trans
      (congrArg (tensor (Map.identityMap Globular.{u}) (D.base f.old)).thenMap g.agrees)

end RecordedArrow

def models : SortCategory where
  Obj := RecordedModel D
  Hom := RecordedArrow D
  id := RecordedArrow.id
  thenDo := RecordedArrow.thenMap
  id_then f := RecordedArrow.ext (C.id_then f.old)
  then_id f := RecordedArrow.ext (C.then_id f.old)
  assoc f g h := RecordedArrow.ext (C.assoc f.old g.old h.old)

def introduce (X : D.Model) : RecordedModel D :=
  ⟨X.old, present (D.object X.old) X.member⟩

def retain (X : RecordedModel D) : D.Model :=
  ⟨X.old, readMember (D.object X.old) X.geometry⟩

def introduceMap {X Y : D.Model} (f : (WithHorns D).Hom X Y) :
    RecordedArrow D (introduce D X) (introduce D Y) where
  old := f.val.old.val
  agrees := (preserve_present_iff X.member Y.member (D.base f.val.old.val) (D.family f.val.old.val).value).mpr
    ⟨f.property, fun p => ((Diagram.Arrow.preserves_square_iff f.val.old).mp f.val.preserves) p⟩

/-- An arrow between the two introduced models recovers the same old
    arrow and the exact whole-cell preservation test. -/
def retainBetween {X Y : D.Model} (f : RecordedArrow D (introduce D X) (introduce D Y)) :
    (WithHorns D).Hom X Y := by
  have facts := (preserve_present_iff X.member Y.member (D.base f.old) (D.family f.old).value).mp f.agrees
  let strict : D.strict.Hom X.old Y.old := ⟨f.old, preserves_sides facts.1⟩
  exact ⟨⟨strict, (Diagram.Arrow.preserves_square_iff strict).mpr (fun p => facts.2 p)⟩, facts.1⟩

/-- The globular presentation is a strict functor and keeps the
    original underlying prefix arrow literally. -/
def presentFunctor : Functor (WithHorns D) (models D) where
  obj := introduce D
  map := introduceMap D
  map_id _ := RecordedArrow.ext rfl
  map_comp _ _ := RecordedArrow.ext rfl

theorem retain_introduce_map {X Y : D.Model} (f : (WithHorns D).Hom X Y) :
    retainBetween D (introduceMap D f) = f :=
  Subtype.ext (Diagram.Arrow.ext (Subtype.ext rfl))

theorem introduce_retain_map {X Y : D.Model} (f : RecordedArrow D (introduce D X) (introduce D Y)) :
    introduceMap D (retainBetween D f) = f :=
  RecordedArrow.ext rfl

theorem retain_introduce (X : D.Model) :
    (retain D (introduce D X)).member.term.name = X.member.term.name :=
  read_present (D.object X.old) X.member

private theorem record_ext {S : CheckedBoundary.{u}} {before after : Recorded S}
    (reads : before.map.value = after.map.value) : before = after := by
  cases before with
  | mk first firstSeed =>
    cases after with
    | mk next nextSeed =>
      have exactMap : first = next :=
        FamilyMap.equal_of_value_eq (fun p => congrArg (fun map => map.apply p) reads)
      cases exactMap
      rfl

theorem introduce_retain (X : RecordedModel D) :
    introduce D (retain D X) = X :=
  congrArg (RecordedModel.mk X.old) (record_ext (present_read (D.object X.old) X.geometry))

end Categories

namespace Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsSyntax (Scope Host)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

abbrev fifth := WithHorns (diagram site host converts)
abbrev recorded := models (diagram site host converts)

/-- Present the original fifth field in the corresponding checked
    ambient family as the literal globular shape with selected horns. -/
abbrev presentation := presentFunctor (diagram site host converts)

/-- Both categories use the same inherited native mark on the
    underlying four-declaration map. -/
abbrev Marked {X Y : (fifth site host converts).Obj} (f : (fifth site host converts).Hom X Y) :=
  SignatureNativeCheckedTorusFifthStrict.Native.Marked site host converts f.val

abbrev RecordedMarked {X Y : (recorded site host converts).Obj} (f : (recorded site host converts).Hom X Y) :=
  (installed site host converts).Marked f.old

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 500000 in
theorem presentation_marks {X Y : (fifth site host converts).Obj} (f : (fifth site host converts).Hom X Y) :
    RecordedMarked site host converts ((presentation site host converts).map f) ↔ Marked site host converts f :=
  Iff.rfl

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedArrows
