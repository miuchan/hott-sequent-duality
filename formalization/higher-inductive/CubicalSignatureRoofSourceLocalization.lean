import CubicalSignatureMarkedRoofSourceChange
import CubicalSignatureNativeSmallAttachmentRoofRealizationComparison
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureRoofSourceLocalization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection (mapInverse)
open GuardedCarrierReflection.Localization (category descend includeMaps inverts)
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open SignatureMarkedRoofSourceChange (pull push square unit counit)
open RoofNerves

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (marks : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (covers : HypercoverSystem (D := C) marks) (target : C.Obj)

private abbrev Roofs (source : C.Obj) := Cocycle.category marks source target
private abbrev pullOf {A B : C.Obj} (f : C.Hom A B) : Functor (Roofs marks target B) (Roofs marks target A) :=
  pull marks covers f target

private theorem components {A B T R : C.Obj} {f : C.Hom A T} {g : C.Hom B T} (cart : Pullback f g)
    {first next : C.Hom R cart.apex} (left : C.thenDo first cart.left = C.thenDo next cart.left)
    (right : C.thenDo first cart.right = C.thenDo next cart.right) : first = next := by
  have agrees := (C.assoc first cart.left f).trans
    ((congrArg (C.thenDo first) cart.square).trans (C.assoc first cart.right g).symm)
  exact (cart.unique _ _ agrees first rfl rfl).trans (cart.unique _ _ agrees next left.symm right.symm).symm

private theorem pull_right {A B : C.Obj} (f : C.Hom A B) {first next : Cocycle marks B target}
    (move : Cocycle.Refinement marks first next) :
    C.thenDo ((pullOf marks covers target f).map move).value (square marks covers f next).val.right =
      C.thenDo (square marks covers f first).val.right move.value :=
  (square marks covers f next).val.lift_right _ _ _

/-- The chosen pullback along an identity has the original roof as a
    natural comparison, with its original right leg. -/
def pullId (A : C.Obj) :
    Transformation (pullOf marks covers target (C.id A)) (Nerve.identity (Roofs marks target A)) where
  component roof :=
    ⟨(square marks covers (C.id A) roof).val.right,
      ((square marks covers (C.id A) roof).val.square.symm).trans (C.then_id _), rfl⟩
  natural move := Cocycle.Refinement.ext marks (pull_right marks covers target (C.id A) move)

section Pair

variable {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D)

private abbrev outer (roof : Cocycle marks D target) := (square marks covers g roof).val
private abbrev inner (roof : Cocycle marks D target) := (square marks covers f ((pullOf marks covers target g).obj roof)).val
private abbrev direct (roof : Cocycle marks D target) := (square marks covers (C.thenDo f g) roof).val

private theorem compatible (roof : Cocycle marks D target) :
    C.thenDo (inner marks covers target f g roof).left (C.thenDo f g) =
      C.thenDo (C.thenDo (inner marks covers target f g roof).right (outer marks covers target g roof).right) roof.left := by
  let one := inner marks covers target f g roof
  let two := outer marks covers target g roof
  exact (C.assoc one.left f g).symm.trans
    ((congrArg (fun m => C.thenDo m g) one.square).trans
      ((C.assoc one.right two.left g).trans
        ((congrArg (C.thenDo one.right) two.square).trans (C.assoc one.right two.right roof.left).symm)))

private def compareRoof (roof : Cocycle marks D target) :
    Cocycle.Refinement marks (((pullOf marks covers target g).comp (pullOf marks covers target f)).obj roof)
      ((pullOf marks covers target (C.thenDo f g)).obj roof) :=
  let one := inner marks covers target f g roof
  let two := outer marks covers target g roof
  let goal := direct marks covers target f g roof
  let coheres := compatible marks covers target f g roof
  ⟨goal.lift one.left (C.thenDo one.right two.right) coheres, goal.lift_left _ _ _,
    (C.assoc _ _ _).symm.trans ((congrArg (fun m => C.thenDo m roof.right) (goal.lift_right _ _ _)).trans
      (C.assoc _ _ _))⟩

private theorem compare_right (roof : Cocycle marks D target) :
    C.thenDo (compareRoof marks covers target f g roof).value (direct marks covers target f g roof).right =
      C.thenDo (inner marks covers target f g roof).right (outer marks covers target g roof).right :=
  (direct marks covers target f g roof).lift_right _ _ _

/-- The comparison of two successive chosen source changes to the
    chosen source change of their composite retains both original legs. -/
def pullPair :
    Transformation ((pullOf marks covers target g).comp (pullOf marks covers target f))
      (pullOf marks covers target (C.thenDo f g)) where
  component := compareRoof marks covers target f g
  natural {first next} move := by
    let afterOuter := (pullOf marks covers target g).map move
    let afterBoth := (pullOf marks covers target f).map afterOuter
    let afterDirect := (pullOf marks covers target (C.thenDo f g)).map move
    let one := compareRoof marks covers target f g first
    let two := compareRoof marks covers target f g next
    apply Cocycle.Refinement.ext marks
    apply components (direct marks covers target f g next)
    · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo _) two.left).trans afterBoth.left)).trans
        (((C.assoc _ _ _).trans ((congrArg (C.thenDo _) afterDirect.left).trans one.left)).symm)
    · let a := inner marks covers target f g first
      let b := inner marks covers target f g next
      let c := outer marks covers target g first
      let d := outer marks covers target g next
      have left :
          C.thenDo (C.thenDo afterBoth.value two.value) (direct marks covers target f g next).right =
            C.thenDo (C.thenDo a.right c.right) move.value := by
        exact (C.assoc afterBoth.value two.value _).trans
          ((congrArg (C.thenDo afterBoth.value) (compare_right marks covers target f g next)).trans
            ((C.assoc afterBoth.value b.right d.right).symm.trans
              ((congrArg (fun m => C.thenDo m d.right) (pull_right marks covers target f afterOuter)).trans
                ((C.assoc a.right afterOuter.value d.right).trans
                  ((congrArg (C.thenDo a.right) (pull_right marks covers target g move)).trans
                    (C.assoc a.right c.right move.value).symm)))))
      exact left.trans (((C.assoc _ _ _).trans
        ((congrArg (C.thenDo _) (pull_right marks covers target (C.thenDo f g) move)).trans
          ((C.assoc _ _ _).symm.trans (congrArg (fun m => C.thenDo m move.value)
            (compare_right marks covers target f g first))))).symm)

end Pair

section Actions

private def comparisons (first next : C.Obj) : Setoid (Functor (Roofs marks target next) (Roofs marks target first)) where
  r := SimplicialZigzag
  iseqv := ⟨SimplicialZigzag.refl, SimplicialZigzag.reverse, SimplicialZigzag.trans⟩

private def image {first next : C.Obj} (map : Functor (Roofs marks target next) (Roofs marks target first)) :
    Quotient (comparisons marks target first next) :=
  Quotient.mk _ map

private def compose {first middle next : C.Obj}
    (one : Quotient (comparisons marks target first middle)) (two : Quotient (comparisons marks target middle next)) :
    Quotient (comparisons marks target first next) :=
  Quotient.liftOn₂ one two (fun first next => image marks target (next.comp first))
    (fun _ _ _ _ fromOne fromTwo => Quotient.sound
      (.trans (fromTwo.whiskerAfter _) (fromOne.whiskerBefore _)))

/-- Source changes act contravariantly on the full original roof nerves.
    Arrows are their functors modulo simplicial homotopy zigzags. -/
def actions : SortCategory where
  Obj := C.Obj
  Hom := fun first next => Quotient (comparisons marks target first next)
  id source := image marks target (Nerve.identity (Roofs marks target source))
  thenDo := compose marks target
  id_then f := Quotient.inductionOn f (fun _ => rfl)
  then_id f := Quotient.inductionOn f (fun _ => rfl)
  assoc f g h := Quotient.inductionOn f fun _ => Quotient.inductionOn g fun _ =>
    Quotient.inductionOn h fun _ => rfl

def strict : Functor C (actions marks target) where
  obj := id
  map f := image marks target (pullOf marks covers target f)
  map_id source := Quotient.sound (.step (Nerve.transformationHomotopy (pullId marks covers target source)))
  map_comp f g := Quotient.sound (.reverse (.step (Nerve.transformationHomotopy (pullPair marks covers target f g))))

private def invert {A B : C.Obj} (f : C.Hom A B) (mark : marks f) :
    Inverse ((strict marks covers target).map f) where
  inv := image marks target (push marks covers f mark target)
  forward_inv := Quotient.sound (.reverse (.step (Nerve.transformationHomotopy (unit marks covers f mark target))))
  inv_forward := Quotient.sound (.step (Nerve.transformationHomotopy (counit marks covers f mark target)))

/-- Leaving the actual roof categories intact, the complete source
    action descends through every ordinary localization equation. -/
def localized : Functor (category marks) (actions marks target) :=
  descend marks (strict marks covers target) (invert marks covers target)

theorem localized_original : (includeMaps marks).comp (localized marks covers target) = strict marks covers target :=
  rfl

private def chosen {A B : C.Obj} (map : (actions marks target).Hom A B) :
    Functor (Roofs marks target B) (Roofs marks target A) :=
  Classical.choose (Quotient.exists_rep map)

private theorem chosen_exact {A B : C.Obj} (map : (actions marks target).Hom A B) :
    image marks target (chosen marks target map) = map :=
  Classical.choose_spec (Quotient.exists_rep map)

private def ofActionInverse {A B : C.Obj} (forward : Functor (Roofs marks target B) (Roofs marks target A))
    (inverse : Inverse (E := actions marks target) (image marks target forward)) : NerveEquivalence forward where
  back := chosen marks target inverse.inv
  before := Quotient.exact
    ((congrArg (fun m => compose marks target m (image marks target forward)) (chosen_exact marks target inverse.inv)).trans
      inverse.inv_forward)
  after := Quotient.exact
    ((congrArg (compose marks target (image marks target forward)) (chosen_exact marks target inverse.inv)).trans
      inverse.forward_inv)

/-- Two original source maps equal in the localization give simplicially
    homotopic pullback actions on every original marked roof nerve. -/
theorem ofEquality {A B : C.Obj} (first next : C.Hom A B)
    (same : (includeMaps marks).map first = (includeMaps marks).map next) :
    SimplicialZigzag (pullOf marks covers target first) (pullOf marks covers target next) :=
  Quotient.exact (congrArg (localized marks covers target).map same)

/-- A strict map invertible after localization changes the original
    outgoing roof nerves by an all-degree homotopy equivalence. -/
def ofInverse {A B : C.Obj} (arrow : C.Hom A B) (inverse : Inverse ((includeMaps marks).map arrow)) :
    NerveEquivalence (pullOf marks covers target arrow) :=
  ofActionInverse marks target (pullOf marks covers target arrow)
    (mapInverse (localized marks covers target) inverse)

/-- A finite comparison word acts on the actual original roof nerve.
    Its simplicial map is represented by a genuine functor of roofs. -/
def actionOf {A B : C.Obj} (arrow : (category marks).Hom A B) :
    Functor (Roofs marks target B) (Roofs marks target A) :=
  chosen marks target ((localized marks covers target).map arrow)

theorem action_original {A B : C.Obj} (arrow : C.Hom A B) :
    SimplicialZigzag (actionOf marks covers target ((includeMaps marks).map arrow)) (pullOf marks covers target arrow) :=
  Quotient.exact (chosen_exact marks target _)

theorem action_comp {A B D : C.Obj} (first : (category marks).Hom A B) (next : (category marks).Hom B D) :
    SimplicialZigzag (actionOf marks covers target ((category marks).thenDo first next))
      ((actionOf marks covers target next).comp (actionOf marks covers target first)) := by
  let view := localized marks covers target
  apply Quotient.exact (s := comparisons marks target A D)
  exact (chosen_exact marks target _).trans ((view.map_comp first next).trans
    ((congrArg (fun m => compose marks target m (view.map next)) (chosen_exact marks target (view.map first)).symm).trans
      (congrArg (compose marks target (image marks target (actionOf marks covers target first)))
        (chosen_exact marks target (view.map next)).symm)))

def equivOf {A B : C.Obj} (arrow : (category marks).Hom A B) (inverse : Inverse arrow) :
    NerveEquivalence (actionOf marks covers target arrow) :=
  let imageInverse := mapInverse (localized marks covers target) inverse
  ofActionInverse marks target (actionOf marks covers target arrow) ((chosen_exact marks target _).symm ▸ imageInverse)

omit target in
/-- Transfer the actual outgoing roof contractions to the chosen
    candidate through any equivalence in the original localization. -/
def transport {candidate known : C.Obj} (arrow : (category marks).Hom candidate known)
    (inverse : Inverse arrow) (earlier : InitialAt (C := C) marks known) : InitialAt (C := C) marks candidate :=
  fun target =>
    let action := actionOf marks covers target arrow
    let compared := equivOf marks covers target arrow inverse
    (earlier target).retractAlong compared.back action compared.after

omit target in
def transportForward {known candidate : C.Obj} (arrow : (category marks).Hom known candidate)
    (inverse : Inverse arrow) (earlier : InitialAt (C := C) marks known) : InitialAt (C := C) marks candidate :=
  fun target =>
    let action := actionOf marks covers target arrow
    let compared := equivOf marks covers target arrow inverse
    (earlier target).retractAlong action compared.back compared.before

end Actions

omit covers target in
/-- A strict section of an actual mark is invertible in the original
    localization. This permits the section as a source change even
    when it is missing from the original marking. -/
def inverseOfSection {A B : C.Obj} (sectionMap : C.Hom A B) (projection : C.Hom B A)
    (mark : marks projection) (read : C.thenDo sectionMap projection = C.id A) :
    Inverse ((includeMaps marks).map sectionMap) := by
  let view := includeMaps marks
  let inverse := inverts marks projection mark
  have split : (category marks).thenDo (view.map sectionMap) (view.map projection) = (category marks).id A :=
    (view.map_comp _ _).symm.trans ((congrArg view.map read).trans (view.map_id _))
  have chosen : inverse.inv = view.map sectionMap :=
    Inverse.cancel_right inverse (inverse.inv_forward.trans split.symm)
  exact ⟨view.map projection, split,
    (congrArg ((category marks).thenDo (view.map projection)) chosen).symm.trans inverse.forward_inv⟩

end
end NatCubical.Glue.Sections.SignatureRoofSourceLocalization
