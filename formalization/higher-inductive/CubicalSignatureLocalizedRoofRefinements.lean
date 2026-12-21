import CubicalSignatureLocalizedCocyclePresentation
import CubicalSignatureLocalizedFullImage

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofRefinements

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open RoofNerves
open GuardedCarrierReflection

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem (D := C) marked)

/-- An inverse hom map for the strict presentation of selected objects. -/
structure StrictLift where
  lift : ∀ {X Y : S.Obj}, C.Hom (present.obj X) (present.obj Y) → S.Hom X Y
  reads : ∀ {X Y : S.Obj} (f : C.Hom (present.obj X) (present.obj Y)), present.map (lift f) = f
  recovers : ∀ {X Y : S.Obj} (f : S.Hom X Y), lift (present.map f) = f

abbrev selectedMarks {X Y : S.Obj} (f : S.Hom X Y) := marked (present.map f)

abbrev SelectedLocalization := Localization.category (D := S) (selectedMarks present marked)
abbrev AmbientLocalization := Localization.category (D := C) marked

private abbrev selectedMaps := Localization.includeMaps (D := S) (selectedMarks present marked)
private abbrev ambientMaps := Localization.includeMaps (D := C) marked

def ambient : Functor (SelectedLocalization present marked) (AmbientLocalization marked) :=
  Localization.descend (D := S) (selectedMarks present marked) (present.comp (ambientMaps marked))
    (fun f cert => Localization.inverts (D := C) marked (present.map f) cert)

def mapRoof {X Y : S.Obj} (roof : Cocycle (selectedMarks present marked) X Y) : Cocycle marked (present.obj X) (present.obj Y) :=
  ⟨present.obj roof.apex, present.map roof.left, present.map roof.right, roof.cover⟩

theorem ambient_fraction {X Y : S.Obj} (roof : Cocycle (selectedMarks present marked) X Y) :
    (ambient present marked).map (Localization.fraction (selectedMarks present marked) roof) =
      Localization.fraction marked (mapRoof present marked roof) := by
  let F := ambient present marked
  let old := Localization.inverts (D := S) (selectedMarks present marked) roof.left roof.cover
  let new := Localization.inverts (D := C) marked (present.map roof.left) roof.cover
  have same : F.map old.inv = new.inv := Inverse.unique (mapInverse F old) new
  exact (F.map_comp _ _).trans (congrArg (fun map => (AmbientLocalization marked).thenDo map ((ambientMaps marked).map (present.map roof.right))) same)

theorem lift_roof (strict : StrictLift present) {X Y : S.Obj}
    (roof : Cocycle marked (present.obj X) (present.obj Y))
    (apex : S.Obj) (reads : roof.apex = present.obj apex) :
    ∃ selected, mapRoof present marked selected = roof := by
  rcases roof with ⟨base, left, right, cover⟩
  dsimp at reads
  subst base
  let left' := strict.lift left
  let right' := strict.lift right
  have cert : selectedMarks present marked left' := by
    change marked (present.map left')
    rw [strict.reads]
    exact cover
  refine ⟨⟨apex, left', right', cert⟩, ?_⟩
  change Cocycle.mk (present.obj apex) (present.map left') (present.map right') _ =
    Cocycle.mk (present.obj apex) left right cover
  congr 1
  · exact strict.reads left
  · exact strict.reads right

include system in
/-- Fullness only needs a strict refinement chain to a selected roof. -/
theorem full_of_connected_roofs
    (covered : ∀ {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)),
      ∃ selected, Nonempty (Nerve.EdgePath (Cocycle.category marked (present.obj X) (present.obj Y))
        (mapRoof present marked selected) roof))
    {X Y : S.Obj} (arrow : (AmbientLocalization marked).Hom (present.obj X) (present.obj Y)) :
    ∃ lifted : (SelectedLocalization present marked).Hom X Y, (ambient present marked).map lifted = arrow := by
  obtain ⟨roof, reads⟩ := Localization.fraction_surjective marked system arrow
  obtain ⟨selected, steps⟩ := covered roof
  exact ⟨Localization.fraction _ selected, (ambient_fraction present marked selected).trans
    (((Localization.fraction_eq_iff marked system _ _).mpr steps).trans reads)⟩

section OriginalMarks

variable (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y} (f : S.Hom X Y), marked (present.map f) ↔ weak f)

def originalAmbient : Functor (Localization.category weak) (AmbientLocalization marked) :=
  MarkedRestrictionComparison.restriction marked weak present (fun f proof => (agrees f).mpr proof)

private def useOriginal {X Y : S.Obj} (roof : Cocycle (selectedMarks present marked) X Y) :
    Cocycle weak X Y :=
  ⟨roof.apex, roof.left, roof.right, (agrees roof.left).mp roof.cover⟩

private theorem original_fraction {X Y : S.Obj} (roof : Cocycle (selectedMarks present marked) X Y) :
    (originalAmbient present marked weak agrees).map (Localization.fraction weak (useOriginal present marked weak agrees roof)) =
      Localization.fraction marked (mapRoof present marked roof) := by
  let F := originalAmbient present marked weak agrees
  let old := Localization.inverts weak roof.left ((agrees roof.left).mp roof.cover)
  let new := Localization.inverts marked (present.map roof.left) roof.cover
  have same : F.map old.inv = new.inv := Inverse.unique (mapInverse F old) new
  exact (F.map_comp _ _).trans
    (congrArg (fun map => (AmbientLocalization marked).thenDo map ((ambientMaps marked).map (present.map roof.right))) same)

include system in
/-- The same proof gives fullness with the source's inherited mark
    predicate when the strict presentation preserves and reflects it. -/
theorem original_full_of_connected_roofs
    (covered : ∀ {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)),
      ∃ selected, Nonempty (Nerve.EdgePath (Cocycle.category marked (present.obj X) (present.obj Y))
        (mapRoof present marked selected) roof))
    {X Y : S.Obj} (arrow : (AmbientLocalization marked).Hom (present.obj X) (present.obj Y)) :
    ∃ lifted : (Localization.category weak).Hom X Y,
      (originalAmbient present marked weak agrees).map lifted = arrow := by
  obtain ⟨roof, reads⟩ := Localization.fraction_surjective marked system arrow
  obtain ⟨selected, steps⟩ := covered roof
  exact ⟨Localization.fraction _ (useOriginal present marked weak agrees selected),
    (original_fraction present marked weak agrees selected).trans
      (((Localization.fraction_eq_iff marked system _ _).mpr steps).trans reads)⟩

theorem original_ext
    (F : Functor (Localization.category weak) (AmbientLocalization marked))
    (onGraph : (Localization.includeMaps weak).comp F = present.comp (ambientMaps marked)) :
    F = originalAmbient present marked weak agrees := by
  apply Localization.descend_ext weak
  exact onGraph

end OriginalMarks

/-- What is needed from the actual marked roof: a marked refinement
    of its apex from a selected model, over its two selected endpoints. -/
structure SelectedApex {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)) where
  apex : S.Obj
  into : C.Hom (present.obj apex) roof.apex
  cover : marked into

variable (strict : StrictLift present)
  (choose : ∀ {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)), SelectedApex present marked roof)

include strict in
private theorem map_injective {X Y : S.Obj} {a b : S.Hom X Y} (same : present.map a = present.map b) : a = b :=
  (strict.recovers a).symm.trans ((congrArg strict.lift same).trans (strict.recovers b))

private def liftRefinement {X Y : S.Obj} {before after : Cocycle (selectedMarks present marked) X Y}
    (move : Cocycle.Refinement marked (mapRoof present marked before) (mapRoof present marked after)) :
    Cocycle.Refinement (selectedMarks present marked) before after where
  value := strict.lift move.value
  left := map_injective present strict (((present.map_comp _ _).trans
    (congrArg (fun map => C.thenDo map (present.map after.left)) (strict.reads move.value))).trans move.left)
  right := map_injective present strict (((present.map_comp _ _).trans
    (congrArg (fun map => C.thenDo map (present.map after.right)) (strict.reads move.value))).trans move.right)

def normalize {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)) : Cocycle (selectedMarks present marked) X Y where
  apex := (choose roof).apex
  left := strict.lift (C.thenDo (choose roof).into roof.left)
  right := strict.lift (C.thenDo (choose roof).into roof.right)
  cover := by
    change marked (present.map (strict.lift _))
    rw [strict.reads]
    exact system.composition (choose roof).cover roof.cover

def normalization {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)) :
    Cocycle.Refinement marked (mapRoof present marked (normalize present marked system strict choose roof)) roof :=
  ⟨(choose roof).into, (strict.reads _).symm, (strict.reads _).symm⟩

private theorem normalize_chosen {X Y : S.Obj} (roof : Cocycle (selectedMarks present marked) X Y) :
    Localization.fraction (selectedMarks present marked) (normalize present marked system strict choose (mapRoof present marked roof)) =
      Localization.fraction (selectedMarks present marked) roof :=
  Localization.fraction_refines _ (liftRefinement present marked strict
    (normalization present marked system strict choose (mapRoof present marked roof)))

private abbrev norm {X Y : S.Obj} (roof : Cocycle marked (present.obj X) (present.obj Y)) :=
  normalize present marked system strict choose roof

section Edge

variable {X Y : S.Obj} {before after : Cocycle marked (present.obj X) (present.obj Y)}
  (move : Cocycle.Refinement marked before after)

private abbrev overlap := (system.baseChange (C.thenDo (choose before).into move.value) (choose after).into
  (choose after).cover).val

private abbrev fromFirst := C.thenDo (overlap present marked system choose move).left (choose before).into

private def common : Cocycle marked (present.obj X) (present.obj Y) where
  apex := (overlap present marked system choose move).apex
  left := C.thenDo (fromFirst present marked system choose move) before.left
  right := C.thenDo (fromFirst present marked system choose move) before.right
  cover := system.composition (system.composition
    (system.baseChange (C.thenDo (choose before).into move.value) (choose after).into (choose after).cover).property
    (choose before).cover) before.cover

private theorem common_read {target : C.Obj} (left : C.Hom before.apex target) (right : C.Hom after.apex target)
    (agrees : C.thenDo move.value right = left) :
    C.thenDo (fromFirst present marked system choose move) left =
      C.thenDo (overlap present marked system choose move).right (C.thenDo (choose after).into right) := by
  let pair := overlap present marked system choose move
  exact (C.assoc _ _ _).trans
    ((congrArg (C.thenDo pair.left) ((congrArg (C.thenDo (choose before).into) agrees.symm).trans
      (C.assoc _ _ _).symm)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (fun f => C.thenDo f right) pair.square).trans (C.assoc _ _ _))))

private def toBefore : Cocycle.Refinement (selectedMarks present marked)
    (norm present marked system strict choose (common present marked system choose move)) (norm present marked system strict choose before) :=
  let joint := common present marked system choose move
  let leg := (overlap present marked system choose move).left
  liftRefinement present marked strict {
    value := C.thenDo (choose joint).into leg
    left := (C.assoc _ _ _).trans ((congrArg (C.thenDo (choose joint).into)
      ((congrArg (C.thenDo leg) (strict.reads _)).trans (C.assoc _ _ _).symm)).trans (strict.reads _).symm)
    right := (C.assoc _ _ _).trans ((congrArg (C.thenDo (choose joint).into)
      ((congrArg (C.thenDo leg) (strict.reads _)).trans (C.assoc _ _ _).symm)).trans (strict.reads _).symm) }

private def toAfter : Cocycle.Refinement (selectedMarks present marked)
    (norm present marked system strict choose (common present marked system choose move)) (norm present marked system strict choose after) :=
  let joint := common present marked system choose move
  let leg := (overlap present marked system choose move).right
  liftRefinement present marked strict {
    value := C.thenDo (choose joint).into leg
    left := (C.assoc _ _ _).trans ((congrArg (C.thenDo (choose joint).into)
      ((congrArg (C.thenDo leg) (strict.reads _)).trans (common_read present marked system choose move before.left after.left move.left).symm)).trans
        (strict.reads _).symm)
    right := (C.assoc _ _ _).trans ((congrArg (C.thenDo (choose joint).into)
      ((congrArg (C.thenDo leg) (strict.reads _)).trans (common_read present marked system choose move before.right after.right move.right).symm)).trans
        (strict.reads _).symm) }

include move in
/-- A strict ambient refinement becomes an equality between the actual
    selected fractions, via a common strict refinement in the source. -/
theorem normalize_refines : Localization.fraction (selectedMarks present marked) (norm present marked system strict choose before) =
    Localization.fraction (selectedMarks present marked) (norm present marked system strict choose after) :=
  (Localization.fraction_refines _ (toBefore present marked system strict choose move)).symm.trans
    (Localization.fraction_refines _ (toAfter present marked system strict choose move))

end Edge

section Fractions

variable {D : SortCategory.{u,v}} {weak : ∀ {X Y}, D.Hom X Y → Prop}
  {X Y Z : D.Obj} (first : Cocycle weak X Y) (next : Cocycle weak Y Z) (out : Cocycle weak X Z)
  (left : D.Hom out.apex first.apex) (right : D.Hom out.apex next.apex) (leftMark : weak left)
  (square : D.thenDo left first.right = D.thenDo right next.left)
  (outLeft : D.thenDo left first.left = out.left) (outRight : D.thenDo right next.right = out.right)

include leftMark square outLeft outRight in
/-- A strict matching pair of maps of marked roofs computes the
    composite fraction. The category need only supply this pair. -/
theorem fraction_of_pair : Localization.fraction (D := D) weak out = (Localization.category (D := D) weak).thenDo
    (Localization.fraction (D := D) weak first) (Localization.fraction (D := D) weak next) := by
  let Q := Localization.includeMaps (D := D) weak
  let L := Localization.category (D := D) weak
  let a := Localization.inverts weak first.left first.cover
  let b := Localization.inverts weak next.left next.cover
  let l := Localization.inverts weak left leftMark
  let t := Localization.inverts weak out.left out.cover
  have toLeft : L.thenDo (Q.map left) (Q.map first.left) = Q.map out.left :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map outLeft)
  have toRight : L.thenDo (Q.map right) (Q.map next.right) = Q.map out.right :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map outRight)
  have inside : L.thenDo (Q.map left) (Q.map first.right) = L.thenDo (Q.map right) (Q.map next.left) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map square).trans (Q.map_comp _ _))
  have crosses : L.thenDo l.inv (Q.map right) = L.thenDo (Q.map first.right) b.inv := by
    apply Inverse.cancel_right b
    have begins := (L.assoc l.inv (Q.map right) (Q.map next.left)).trans
      ((congrArg (L.thenDo l.inv) inside.symm).trans
        ((L.assoc _ _ _).symm.trans ((congrArg (fun f => L.thenDo f (Q.map first.right)) l.inv_forward).trans (L.id_then _))))
    exact begins.trans ((L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map first.right)) b.inv_forward).trans (L.then_id _))).symm
  let assembled := composeInverse l a
  let transported : Inverse (Q.map out.left) := ⟨assembled.inv,
    (congrArg (fun map => L.thenDo map assembled.inv) toLeft.symm).trans assembled.forward_inv,
    (congrArg (L.thenDo assembled.inv) toLeft.symm).trans assembled.inv_forward⟩
  have split : t.inv = L.thenDo a.inv l.inv := t.unique transported
  change L.thenDo t.inv (Q.map out.right) = L.thenDo (L.thenDo a.inv (Q.map first.right)) (L.thenDo b.inv (Q.map next.right))
  calc
    _ = L.thenDo (L.thenDo a.inv l.inv) (L.thenDo (Q.map right) (Q.map next.right)) :=
      (congrArg (fun inv => L.thenDo inv (Q.map out.right)) split).trans (congrArg (L.thenDo (L.thenDo a.inv l.inv)) toRight.symm)
    _ = L.thenDo a.inv (L.thenDo (L.thenDo l.inv (Q.map right)) (Q.map next.right)) :=
      (L.assoc _ _ _).trans (congrArg (L.thenDo a.inv) (L.assoc _ _ _).symm)
    _ = L.thenDo a.inv (L.thenDo (L.thenDo (Q.map first.right) b.inv) (Q.map next.right)) :=
      congrArg (fun f => L.thenDo a.inv (L.thenDo f (Q.map next.right))) crosses
    _ = _ := (congrArg (L.thenDo a.inv) (L.assoc _ _ _)).trans (L.assoc _ _ _).symm

end Fractions

section Words

variable {X Y Z : S.Obj} (first : Cocycle (selectedMarks present marked) X Y) (next : Cocycle (selectedMarks present marked) Y Z)

private abbrev paired := SignatureHypercoverSpanComposition.compose system (mapRoof present marked first) (mapRoof present marked next)
private abbrev pair := SignatureHypercoverSpanComposition.pair system (mapRoof present marked first) (mapRoof present marked next)

private abbrev composeSelected := norm present marked system strict choose (paired present marked system first next)

private theorem composeSelected_fraction :
    Localization.fraction (selectedMarks present marked) (composeSelected present marked system strict choose first next) =
      (SelectedLocalization present marked).thenDo (Localization.fraction (selectedMarks present marked) first)
        (Localization.fraction (selectedMarks present marked) next) := by
  let given := choose (paired present marked system first next)
  let matching := pair present marked system first next
  let normalized := composeSelected present marked system strict choose first next
  let l := strict.lift (C.thenDo given.into matching.left)
  let r := strict.lift (C.thenDo given.into matching.right)
  have leftWeak : selectedMarks present marked l := by
    change marked (present.map l)
    rw [strict.reads]
    exact system.composition given.cover (system.baseChange (present.map first.right) (present.map next.left) next.cover).property
  have mapped (old : S.Obj) (projection : C.Hom (present.obj given.apex) (present.obj old))
      {target : S.Obj} (map : S.Hom old target) :
      present.map (S.thenDo (strict.lift projection) map) = C.thenDo projection (present.map map) :=
    (present.map_comp _ _).trans (congrArg (fun f => C.thenDo f (present.map map)) (strict.reads projection))
  apply fraction_of_pair (D := S) first next normalized l r leftWeak
  · apply map_injective present strict
    exact (mapped first.apex _ first.right).trans ((C.assoc _ _ _).trans
      ((congrArg (C.thenDo given.into) matching.square).trans
        ((C.assoc _ _ _).symm.trans (mapped next.apex _ next.left).symm)))
  · apply map_injective present strict
    exact (mapped first.apex _ first.left).trans ((C.assoc _ _ _).trans (strict.reads _).symm)
  · apply map_injective present strict
    exact (mapped next.apex _ next.right).trans ((C.assoc _ _ _).trans (strict.reads _).symm)

include system in
private theorem idMarked (X : S.Obj) : selectedMarks present marked (S.id X) := by
  change marked (present.map (S.id X))
  rw [present.map_id]
  exact system.identities (present.obj X)

private def graph {X Y : S.Obj} (f : S.Hom X Y) : Cocycle (selectedMarks present marked) X Y :=
  ⟨X, S.id X, f, idMarked present marked system X⟩

private theorem graph_fraction {X Y : S.Obj} (f : S.Hom X Y) :
    Localization.fraction (selectedMarks present marked) (graph present marked system f) = (selectedMaps present marked).map f := by
  let L := SelectedLocalization present marked
  let Q := selectedMaps present marked
  have identity := (Localization.inverts _ (S.id X) (idMarked present marked system X)).inv_of_id (Q.map_id X)
  exact (congrArg (fun a => L.thenDo a (Q.map f)) identity).trans (L.id_then _)

include system strict choose in
private theorem word_fraction {X Y : S.Obj} (word : Localization.Word (selectedMarks present marked) X Y) :
    ∃ roof : Cocycle (selectedMarks present marked) X Y, Localization.fraction (selectedMarks present marked) roof =
      Localization.read (selectedMarks present marked) word := by
  induction word with
  | id X =>
    exact ⟨graph present marked system (S.id X), (graph_fraction present marked system (S.id X)).trans ((selectedMaps present marked).map_id X)⟩
  | send f => exact ⟨graph present marked system f, graph_fraction present marked system f⟩
  | @undo X Y f cert =>
    let L := SelectedLocalization present marked
    let Q := selectedMaps present marked
    let inverse := Localization.inverts _ f cert
    refine ⟨⟨X, f, S.id X, cert⟩, ?_⟩
    exact (congrArg (L.thenDo inverse.inv) (Q.map_id X)).trans (L.then_id inverse.inv)
  | append first next before after =>
    obtain ⟨a, aReads⟩ := before
    obtain ⟨b, bReads⟩ := after
    let L := SelectedLocalization present marked
    exact ⟨composeSelected present marked system strict choose a b,
      (composeSelected_fraction present marked system strict choose a b).trans
        ((congrArg (fun f => L.thenDo f _) aReads).trans (congrArg (L.thenDo _) bReads))⟩

include system strict choose in
theorem selected_fraction_surjective {X Y : S.Obj} (arrow : (SelectedLocalization present marked).Hom X Y) :
    ∃ roof : Cocycle (selectedMarks present marked) X Y, Localization.fraction (selectedMarks present marked) roof = arrow := by
  obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
  exact word_fraction present marked system strict choose word

end Words

section FullFaithfulness

private theorem normalize_path {X Y : S.Obj}
    {before after : (Cocycle.category marked (present.obj X) (present.obj Y)).Obj}
    (path : Nerve.EdgePath (Cocycle.category marked (present.obj X) (present.obj Y)) before after) :
    Localization.fraction (selectedMarks present marked) (norm present marked system strict choose before) =
      Localization.fraction (selectedMarks present marked) (norm present marked system strict choose after) := by
  induction path with
  | constant _ => rfl
  | edge arrow => exact normalize_refines present marked system strict choose arrow
  | backward arrow => exact (normalize_refines present marked system strict choose arrow).symm
  | thenPath _ _ first next => exact first.trans next

include system strict choose in
/-- Every ambient arrow between selected objects is represented by
    an actual selected roof. -/
theorem full {X Y : S.Obj} (arrow : (AmbientLocalization marked).Hom (present.obj X) (present.obj Y)) :
    ∃ lifted : (SelectedLocalization present marked).Hom X Y, (ambient present marked).map lifted = arrow := by
  obtain ⟨roof, reads⟩ := Localization.fraction_surjective marked system arrow
  exact ⟨Localization.fraction _ (norm present marked system strict choose roof),
    (ambient_fraction present marked _).trans
      ((Localization.fraction_refines marked (normalization present marked system strict choose roof)).trans reads)⟩

include system strict choose in
/-- Every ambient equality of selected localized arrows descends to
    an equality built from strict selected refinements. -/
theorem faithful {X Y : S.Obj} {f g : (SelectedLocalization present marked).Hom X Y}
    (same : (ambient present marked).map f = (ambient present marked).map g) : f = g := by
  obtain ⟨first, before⟩ := selected_fraction_surjective present marked system strict choose f
  obtain ⟨next, after⟩ := selected_fraction_surjective present marked system strict choose g
  have reads : Localization.fraction marked (mapRoof present marked first) = Localization.fraction marked (mapRoof present marked next) :=
    (ambient_fraction present marked first).symm.trans ((congrArg (ambient present marked).map before).trans
      (same.trans ((congrArg (ambient present marked).map after).symm.trans (ambient_fraction present marked next))))
  obtain ⟨path⟩ := (Localization.fraction_eq_iff marked system _ _).mp reads
  exact before.symm.trans ((normalize_chosen present marked system strict choose first).symm.trans
    ((normalize_path present marked system strict choose path).trans
      ((normalize_chosen present marked system strict choose next).trans after)))

abbrev fullImage := LocalizedEquivalence.fullImage (C := AmbientLocalization marked) present.obj

/-- The strict presentation on localized arrows keeps its source
    objects and maps into the full ambient image. -/
def comparison : Functor (SelectedLocalization present marked) (fullImage present marked) where
  obj := id
  map := (ambient present marked).map
  map_id := (ambient present marked).map_id
  map_comp := (ambient present marked).map_comp

private def recoverArrow {X Y : S.Obj} (arrow : (fullImage present marked).Hom X Y) :
    (SelectedLocalization present marked).Hom X Y :=
  Classical.choose (full present marked system strict choose arrow)

private theorem recoverArrow_reads {X Y : S.Obj} (arrow : (fullImage present marked).Hom X Y) :
    (ambient present marked).map (recoverArrow present marked system strict choose arrow) = arrow :=
  Classical.choose_spec (full present marked system strict choose arrow)

/-- Read ambient arrows by actual selected roofs, with a functor law
    forced by strict refinement reflection. -/
def restore : Functor (fullImage present marked) (SelectedLocalization present marked) where
  obj := id
  map := recoverArrow present marked system strict choose
  map_id X := faithful present marked system strict choose
    ((recoverArrow_reads present marked system strict choose ((fullImage present marked).id X)).trans
      ((ambient present marked).map_id X).symm)
  map_comp first next := by
    apply faithful present marked system strict choose
    let F := ambient present marked
    let L := AmbientLocalization marked
    exact (recoverArrow_reads present marked system strict choose ((fullImage present marked).thenDo first next)).trans
      ((congrArg (fun map => L.thenDo map next) (recoverArrow_reads present marked system strict choose first).symm).trans
        ((congrArg (L.thenDo (F.map (recoverArrow present marked system strict choose first)))
          (recoverArrow_reads present marked system strict choose next).symm).trans (F.map_comp _ _).symm))

theorem comparison_restore : (comparison present marked).comp (restore present marked system strict choose) =
    RoofNerves.Nerve.identity (SelectedLocalization present marked) := by
  refine Functor.ext (first := (comparison present marked).comp (restore present marked system strict choose)) rfl ?_
  apply heq_of_eq
  funext X Y arrow
  exact faithful present marked system strict choose (recoverArrow_reads present marked system strict choose _)

theorem restore_comparison : (restore present marked system strict choose).comp (comparison present marked) =
    RoofNerves.Nerve.identity (fullImage present marked) := by
  refine Functor.ext (first := (restore present marked system strict choose).comp (comparison present marked)) rfl ?_
  apply heq_of_eq
  funext X Y arrow
  exact recoverArrow_reads present marked system strict choose arrow

end FullFaithfulness

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofRefinements
