import CubicalSignatureNativeCheckedTorusRetainedRefinement
import CubicalSignatureMarkedRestrictionComparison
import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedEquivalence

open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows
  (RecordedModel RecordedArrow WithHorns models presentFunctor introduce retain retainBetween introduceMap introduce_retain)
open SignatureNativeCheckedTorusRetainedRefinement (selectedMarks recordedMarks)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open SignatureLocalizedRoofRefinements (originalAmbient original_ext)
open LocalizedEquivalence (fullImage includeFullImage)

universe u v w x y

noncomputable section

set_option maxHeartbeats 750000

private theorem congr_pair {A : Sort u} {B : Sort v} {C : Sort w} (f : A → B → C)
    {a a' : A} {b b' : B} (left : a = a') (right : b = b') :
    f a b = f a' b' := by
  cases left
  cases right
  rfl

private def idTrans (A : SortCategory) : Transformation (Nerve.identity A) (Nerve.identity A) where
  component := A.id
  natural f := (A.then_id f).trans (A.id_then f).symm

private def idInv (A : SortCategory) (X : A.Obj) : Inverse (A.id X) :=
  ⟨A.id X, A.id_then _, A.id_then _⟩

variable {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)

private theorem old_cast {A A' B B' : RecordedModel D} (a : A = A') (b : B = B')
    (f : RecordedArrow D A B) :
    HEq (MarkedComma.castArrow (A := models D) a b f).old f.old := by
  cases a
  cases b
  rfl

private theorem selected_ext {A B : (WithHorns D).Obj} {f g : (WithHorns D).Hom A B}
    (old : f.val.old.val = g.val.old.val) : f = g :=
  Subtype.ext (Diagram.Arrow.ext (Subtype.ext old))

private def lift {A B : (WithHorns D).Obj} {X Y : RecordedModel D}
    (source : X = introduce D A) (target : Y = introduce D B) (f : RecordedArrow D X Y) :
    (WithHorns D).Hom A B :=
  retainBetween D (MarkedComma.castArrow (A := models D) source target f)

private theorem lift_old {A B : (WithHorns D).Obj} {X Y : RecordedModel D}
    (source : X = introduce D A) (target : Y = introduce D B) (f : RecordedArrow D X Y) :
    HEq (lift D source target f).val.old.val f.old :=
  old_cast D source target f

private def retainedMap {A B : RecordedModel D} (f : RecordedArrow D A B) :
    (WithHorns D).Hom (retain D A) (retain D B) :=
  lift D (introduce_retain D A).symm (introduce_retain D B).symm f

private theorem retained_old {A B : RecordedModel D} (f : RecordedArrow D A B) :
    (retainedMap D f).val.old.val = f.old :=
  eq_of_heq (lift_old D (introduce_retain D A).symm (introduce_retain D B).symm f)

/-- Read strict recorded arrows, not only strict arrows whose endpoints
    have already been written in the image of the presentation. -/
def read : Functor (models D) (WithHorns D) where
  obj := retain D
  map := retainedMap D
  map_id X := selected_ext D (retained_old D (RecordedArrow.id X))
  map_comp f g := selected_ext D ((retained_old D (RecordedArrow.thenMap f g)).trans
    (congr_pair C.thenDo (retained_old D f).symm (retained_old D g).symm))

private def unitArrow (A : (WithHorns D).Obj) : (WithHorns D).Hom A (retain D (introduce D A)) :=
  lift D rfl (introduce_retain D (introduce D A)).symm (RecordedArrow.id (introduce D A))

private def unitBack (A : (WithHorns D).Obj) : (WithHorns D).Hom (retain D (introduce D A)) A :=
  lift D (introduce_retain D (introduce D A)).symm rfl (RecordedArrow.id (introduce D A))

private theorem unit_old (A : (WithHorns D).Obj) :
    (unitArrow D A).val.old.val = C.id A.old :=
  eq_of_heq (lift_old D rfl (introduce_retain D (introduce D A)).symm (RecordedArrow.id (introduce D A)))

private theorem unitBack_old (A : (WithHorns D).Obj) :
    (unitBack D A).val.old.val = C.id A.old :=
  eq_of_heq (lift_old D (introduce_retain D (introduce D A)).symm rfl (RecordedArrow.id (introduce D A)))

/-- Recovering a checked fifth field can change its term derivation.
    Its presented whole name still gives a strict isomorphism. -/
def unit : Transformation (Nerve.identity (WithHorns D)) ((presentFunctor D).comp (read D)) where
  component := unitArrow D
  natural {A B} f := selected_ext D
    (((congrArg (C.thenDo f.val.old.val) (unit_old D B)).trans (C.then_id _)).trans
      ((congr_pair C.thenDo (unit_old D A) (retained_old D (introduceMap D f))).trans (C.id_then _)).symm)

private def unitInverse (A : (WithHorns D).Obj) : Inverse (unitArrow D A) where
  inv := unitBack D A
  forward_inv := selected_ext D ((congr_pair C.thenDo (unit_old D A) (unitBack_old D A)).trans (C.id_then _))
  inv_forward := selected_ext D ((congr_pair C.thenDo (unitBack_old D A) (unit_old D A)).trans (C.id_then _))

private def evaluateArrow (A : RecordedModel D) : RecordedArrow D (introduce D (retain D A)) A :=
  MarkedComma.castArrow (A := models D) (introduce_retain D A).symm rfl (RecordedArrow.id A)

private def evaluateBack (A : RecordedModel D) : RecordedArrow D A (introduce D (retain D A)) :=
  MarkedComma.castArrow (A := models D) rfl (introduce_retain D A).symm (RecordedArrow.id A)

private theorem evaluate_old (A : RecordedModel D) : (evaluateArrow D A).old = C.id A.old :=
  eq_of_heq (old_cast D (introduce_retain D A).symm rfl (RecordedArrow.id A))

private theorem evaluateBack_old (A : RecordedModel D) : (evaluateBack D A).old = C.id A.old :=
  eq_of_heq (old_cast D rfl (introduce_retain D A).symm (RecordedArrow.id A))

def evaluate : Transformation ((read D).comp (presentFunctor D)) (Nerve.identity (models D)) where
  component := evaluateArrow D
  natural {A B} f := RecordedArrow.ext
    (((congr_pair C.thenDo (retained_old D f) (evaluate_old D B)).trans (C.then_id _)).trans
      ((congrArg (fun map => C.thenDo map f.old) (evaluate_old D A)).trans (C.id_then _)).symm)

private def evaluateInverse (A : RecordedModel D) : Inverse (E := models D) (evaluateArrow D A) where
  inv := evaluateBack D A
  forward_inv := RecordedArrow.ext ((congr_pair C.thenDo (evaluate_old D A) (evaluateBack_old D A)).trans (C.id_then _))
  inv_forward := RecordedArrow.ext ((congr_pair C.thenDo (evaluateBack_old D A) (evaluate_old D A)).trans (C.id_then _))

variable (marks : ∀ {A B}, C.Hom A B → Prop)

/-- Recording and reading back the original fifth proof give an
    equivalence after localization with the inherited marks. -/
def localized : LocalizedEquivalence.Data
    (Localization.category (selectedMarks D marks)) (Localization.category (recordedMarks D marks)) :=
  MarkedRestrictionComparison.equivalence (selectedMarks D marks) (recordedMarks D marks)
    (presentFunctor D) (read D) (Nerve.identity (models D))
    (fun f cover => (congrArg (fun h => marks h) (retained_old D f)).mpr cover)
    (unit D) (idTrans _) (evaluate D)
    (fun A => mapInverse (Localization.includeMaps (selectedMarks D marks)) (unitInverse D A))
    (fun A => mapInverse (Localization.includeMaps (recordedMarks D marks)) (idInv _ A))
    (fun A => mapInverse (Localization.includeMaps (recordedMarks D marks)) (evaluateInverse D A))
    (fun _ {_X _Y} f cover => Localization.inverts (recordedMarks D marks) (introduceMap D f) cover)

theorem forward_graph :
    (Localization.includeMaps (selectedMarks D marks)).comp (localized D marks).forward =
      (presentFunctor D).comp (Localization.includeMaps (recordedMarks D marks)) :=
  Localization.descend_graph _ _ _

/-- Equality for the localized recorded arrows reflects equality for
    the original inherited localizations, including inverted marks. -/
theorem faithful {X Y : (WithHorns D).Obj}
    {first next : (Localization.category (selectedMarks D marks)).Hom X Y}
    (same : (localized D marks).forward.map first = (localized D marks).forward.map next) : first = next := by
  let iso := localized D marks
  apply Inverse.cancel_right (iso.unitInverse Y)
  exact (iso.unit.natural first).trans
    ((congrArg ((Localization.category (selectedMarks D marks)).thenDo (iso.unit.component X))
      (congrArg iso.backward.map same)).trans (iso.unit.natural next).symm)

section Composite

variable {E : SortCategory.{x,y}} (geom : Functor (models D) E)
  (geomMarks : ∀ {X Y}, E.Hom X Y → Prop)
  (compatible : ∀ {X Y} (f : (models D).Hom X Y), geomMarks (geom.map f) ↔ recordedMarks D marks f)

private abbrev fromRecorded := originalAmbient geom geomMarks (recordedMarks D marks) compatible

private theorem recorded_graph :
    (Localization.includeMaps (recordedMarks D marks)).comp (fromRecorded D marks geom geomMarks compatible) =
      geom.comp (Localization.includeMaps geomMarks) :=
  Localization.descend_graph _ _ _

private theorem composite_graph :
    (Localization.includeMaps (selectedMarks D marks)).comp
        ((localized D marks).forward.comp (fromRecorded D marks geom geomMarks compatible)) =
      ((presentFunctor D).comp geom).comp (Localization.includeMaps geomMarks) := by
  change ((Localization.includeMaps (selectedMarks D marks)).comp (localized D marks).forward).comp
      (fromRecorded D marks geom geomMarks compatible) =
    (presentFunctor D).comp (geom.comp (Localization.includeMaps geomMarks))
  rw [forward_graph]
  change (presentFunctor D).comp
      ((Localization.includeMaps (recordedMarks D marks)).comp (fromRecorded D marks geom geomMarks compatible)) =
    (presentFunctor D).comp (geom.comp (Localization.includeMaps geomMarks))
  rw [recorded_graph]

/-- A faithful geometric action proved in the recorded chart already
    reflects equalities in the literal original fifth localization. -/
theorem faithful_composite
    (reflect : ∀ {X Y : (models D).Obj}
      {first next : (Localization.category (recordedMarks D marks)).Hom X Y},
      (fromRecorded D marks geom geomMarks compatible).map first =
        (fromRecorded D marks geom geomMarks compatible).map next → first = next)
    {X Y : (WithHorns D).Obj}
    {first next : (Localization.category (selectedMarks D marks)).Hom X Y}
    (same : (originalAmbient ((presentFunctor D).comp geom) geomMarks (selectedMarks D marks)
        (fun f => compatible (introduceMap D f))).map first =
      (originalAmbient ((presentFunctor D).comp geom) geomMarks (selectedMarks D marks)
        (fun f => compatible (introduceMap D f))).map next) : first = next := by
  let select := (presentFunctor D).comp geom
  let observes : ∀ {X Y} (f : (WithHorns D).Hom X Y), geomMarks (select.map f) ↔ selectedMarks D marks f :=
    fun f => compatible (introduceMap D f)
  let F := (localized D marks).forward.comp (fromRecorded D marks geom geomMarks compatible)
  have comparison : F = originalAmbient select geomMarks (selectedMarks D marks) observes :=
    original_ext select geomMarks (selectedMarks D marks) observes F (composite_graph D marks geom geomMarks compatible)
  have maps : F.map first = F.map next := comparison.symm ▸ same
  exact faithful D marks (reflect maps)

/-- A faithful action in the recorded chart reflects equality for the
    actual functor into the selected geometric image. -/
theorem faithful_image
    (reflect : ∀ {X Y : (models D).Obj}
      {first next : (Localization.category (recordedMarks D marks)).Hom X Y},
      (fromRecorded D marks geom geomMarks compatible).map first =
        (fromRecorded D marks geom geomMarks compatible).map next → first = next)
    (names : (WithHorns D).Obj → E.Obj)
    (image : Functor (Localization.category (selectedMarks D marks))
      (fullImage (C := Localization.category geomMarks) names))
    (onGraph : ((Localization.includeMaps (selectedMarks D marks)).comp image).comp
      (includeFullImage (C := Localization.category geomMarks) names) =
      ((presentFunctor D).comp geom).comp (Localization.includeMaps geomMarks))
    {X Y : (WithHorns D).Obj}
    {first next : (Localization.category (selectedMarks D marks)).Hom X Y}
    (same : image.map first = image.map next) : first = next := by
  let select := (presentFunctor D).comp geom
  let observes : ∀ {X Y} (f : (WithHorns D).Hom X Y), geomMarks (select.map f) ↔ selectedMarks D marks f :=
    fun f => compatible (introduceMap D f)
  let projected := image.comp (includeFullImage (C := Localization.category geomMarks) names)
  have comparison : projected = originalAmbient select geomMarks (selectedMarks D marks) observes :=
    original_ext select geomMarks (selectedMarks D marks) observes projected onGraph
  have maps : (originalAmbient select geomMarks (selectedMarks D marks) observes).map first =
      (originalAmbient select geomMarks (selectedMarks D marks) observes).map next :=
    comparison ▸ (show projected.map first = projected.map next from same)
  exact faithful_composite D marks geom geomMarks compatible reflect maps

end Composite

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedEquivalence
