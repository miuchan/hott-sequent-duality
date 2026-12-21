import CubicalPresheafGlueKan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula)

namespace Extent

def newest (d : Nat) (endpoint : Bool) : Extent (d+1) :=
  formula (.literal 0 endpoint)

theorem newest_holds (endpoint : Bool) (sub : CubeSub (d+1) e) :
    (newest d endpoint).holds sub ↔ ((sub 0).signed endpoint).erase.holds [] = true := Iff.rfl

def newestDecidable (endpoint : Bool) (sub : CubeSub (d+1) e) : Decidable ((newest d endpoint).holds sub) :=
  decidable_of_iff (((sub 0).signed endpoint).erase.holds [] = true) (newest_holds endpoint sub).symm

theorem newest_pull_lift (endpoint : Bool) (sub : CubeSub d e) :
    (newest d endpoint).pull sub.lift = newest e endpoint := by
  apply ext_holds
  intro f next
  exact (newest_holds endpoint (sub.lift.thenDo next)).trans (newest_holds endpoint next).symm

theorem newest_close_active (d : Nat) (endpoint : Bool) :
    (newest d endpoint).holds (CubeSub.close endpoint) := by
  cases endpoint <;> rfl

theorem newest_true_after_false (sub : CubeSub d e) :
    ¬ (newest d true).holds ((CubeSub.close false).thenDo sub) :=
  fun impossible => Bool.noConfusion ((newest_holds _ _).mp impossible)

end Extent

theorem Kan.compose_equal {cof : Cofibrations} {over : Map family context} (kan : Kan cof over)
    {first next : Box over d} (same : first = next)
    (firstAllowed : cof.allows first.extent) (nextAllowed : cof.allows next.extent) :
    kan.compose first firstAllowed = kan.compose next nextAllowed := by
  subst next
  rfl

/-- A uniform choice of full fillers for an existing uniform composition. -/
structure Filling {cof : Cofibrations} {over : Map family context} (kan : Kan cof over) where
  fill : ∀ {d} (box : Box over d), cof.allows box.extent → family.At (d+1)
  atParameter : ∀ {d} (box : Box over d) (allowed : cof.allows box.extent),
    over.apply (fill box allowed) = box.parameter
  lower : ∀ {d} (box : Box over d) (allowed : cof.allows box.extent),
    family.restrict (fill box allowed) (CubeSub.close false) = box.cap
  upper : ∀ {d} (box : Box over d) (allowed : cof.allows box.extent),
    family.restrict (fill box allowed) (CubeSub.close true) = kan.compose box allowed
  onSide : ∀ {d e} (box : Box over d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : box.extent.holds sub),
    family.restrict (fill box allowed) sub.lift = box.side.value sub active
  natural : ∀ {d e} (box : Box over d) (allowed : cof.allows box.extent) (sub : CubeSub d e),
    family.restrict (fill box allowed) sub.lift = fill (box.pull sub) (cof.pull allowed sub)

theorem Filling.fill_equal {cof : Cofibrations} {over : Map family context} {kan : Kan cof over}
    (filling : Filling kan) {first next : Box over d} (same : first = next)
    (firstAllowed : cof.allows first.extent) (nextAllowed : cof.allows next.extent) :
    filling.fill first firstAllowed = filling.fill next nextAllowed := by
  subst next
  rfl

abbrev exteriorMap (sub : CubeSub (d+1) e) : CubeSub d e := CubeSub.weaken.thenDo sub

theorem exteriorMap_lift (sub : CubeSub d e) (next : CubeSub (e+1) f) :
    exteriorMap (sub.lift.thenDo next) = sub.thenDo (exteriorMap next) := by
  change CubeSub.weaken.thenDo (sub.lift.thenDo next) = sub.thenDo (CubeSub.weaken.thenDo next)
  rw [← cube_compose, weaken_lift, cube_compose]

theorem exteriorMap_close (endpoint : Bool) (sub : CubeSub d e) :
    exteriorMap ((CubeSub.close endpoint).thenDo sub) = sub := by
  change CubeSub.weaken.thenDo ((CubeSub.close endpoint).thenDo sub) = sub
  rw [← cube_compose, weaken_close, cube_left_identity]

/-- The image of a full filler under a map. Its cap and side are the
    exact given base cap and base side. -/
structure FillingImage {over : Map family context} {d : Nat} (box : Box over d) where
  value : family.At (d+1)
  atParameter : over.apply value = box.parameter
  lower : family.restrict value (CubeSub.close false) = box.cap
  onSide : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    family.restrict value sub.lift = box.side.value sub active

namespace FillingImage

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {box : Box over d} (image : FillingImage box)

def positiveWall : Wall family (Extent.newest d true) where
  value sub _ := family.restrict image.value (exteriorMap sub).lift
  natural sub next _ _ := by
    rw [family.compose, CubeSub.lift_compose, cube_compose]
  congruent same _ _ := family.congruent image.value ((same.before CubeSub.weaken).lift)

def enlargedSide : Wall family ((Extent.newest d true).union (box.extent.pull CubeSub.weaken)) :=
  @Wall.union _ _ _ _ image.positiveWall (box.side.pull CubeSub.weaken)
    (fun {_} sub => Extent.newestDecidable true sub) (fun sub _ active => image.onSide (exteriorMap sub) active)

theorem enlarged_on_newest (sub : CubeSub (d+1) e) (active : (Extent.newest d true).holds sub) :
    image.enlargedSide.value sub (.inl active) = family.restrict image.value (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable true next
  exact Wall.union_left image.positiveWall (box.side.pull CubeSub.weaken) _ sub active

theorem enlarged_on_exterior (sub : CubeSub (d+1) e) (active : box.extent.holds (exteriorMap sub)) :
    image.enlargedSide.value sub (.inr active) = box.side.value (exteriorMap sub) active := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable true next
  exact Wall.union_right image.positiveWall (box.side.pull CubeSub.weaken) _ sub active

/-- To obtain the preservation path, compose along the original
    direction with an added wall at the new direction's upper endpoint. -/
def enlarged : Box over (d+1) where
  parameter := context.restrict box.parameter CubeSub.weaken.lift
  extent := (Extent.newest d true).union (box.extent.pull CubeSub.weaken)
  cap := family.restrict box.cap CubeSub.weaken
  side := image.enlargedSide
  capAt := by rw [← over.natural, box.capAt, Box.end_restrict]
  sideAt sub active := by
    rw [context.compose, CubeSub.lift_compose]
    rcases active with added | outer
    · rw [image.enlarged_on_newest sub added, ← over.natural, image.atParameter]
    · rw [image.enlarged_on_exterior sub outer, box.sideAt]
  lower sub active := by
    change family.restrict (image.enlargedSide.value sub active) (CubeSub.close false) =
      family.restrict (family.restrict box.cap CubeSub.weaken) sub
    rw [family.compose]
    rcases active with added | outer
    · rw [image.enlarged_on_newest sub added, ← Box.end_restrict, image.lower]
    · rw [image.enlarged_on_exterior sub outer]
      exact box.lower (exteriorMap sub) outer

theorem enlarged_lower :
    image.enlarged.pull (CubeSub.close false) = box := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.parameter CubeSub.weaken.lift) (CubeSub.close false).lift = box.parameter
    rw [context.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, context.identity]
  · apply Extent.ext_holds
    intro e sub
    change (Extent.newest d true).holds ((CubeSub.close false).thenDo sub) ∨
      box.extent.holds (exteriorMap ((CubeSub.close false).thenDo sub)) ↔ box.extent.holds sub
    rw [exteriorMap_close]
    exact ⟨fun h => h.resolve_left (Extent.newest_true_after_false sub), Or.inr⟩
  · exact restrict_weaken_close family box.cap false
  · intro e sub before after
    have outer := before.resolve_left (Extent.newest_true_after_false sub)
    exact (image.enlarged_on_exterior _ outer).trans (box.side.value_congr (exteriorMap_close false sub) outer after)

def pull (sub : CubeSub d e) : FillingImage (box.pull sub) where
  value := family.restrict image.value sub.lift
  atParameter := by rw [← over.natural, image.atParameter]; rfl
  lower := by rw [← Box.end_restrict, image.lower]; rfl
  onSide next active := by
    rw [family.compose, CubeSub.lift_compose, image.onSide _ active]
    rfl

theorem enlarged_pull (sub : CubeSub d e) :
    image.enlarged.pull sub.lift = (image.pull sub).enlarged := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.parameter CubeSub.weaken.lift) sub.lift.lift =
      context.restrict (context.restrict box.parameter sub.lift) CubeSub.weaken.lift
    rw [context.compose, context.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]
  · apply Extent.ext_holds
    intro f next
    change (Extent.newest d true).holds (sub.lift.thenDo next) ∨ box.extent.holds (exteriorMap (sub.lift.thenDo next)) ↔
      (Extent.newest e true).holds next ∨ box.extent.holds (sub.thenDo (exteriorMap next))
    rw [exteriorMap_lift]
    exact or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm) Iff.rfl
  · exact restrict_weaken_lift family box.cap sub
  · intro f next before after
    rcases before with fresh | outer
    · have freshAfter : (Extent.newest e true).holds next :=
        (Extent.newest_holds _ _).mpr ((Extent.newest_holds _ _).mp fresh)
      have imageEq : family.restrict image.value (exteriorMap (sub.lift.thenDo next)).lift =
          family.restrict (family.restrict image.value sub.lift) (exteriorMap next).lift := by
        rw [family.compose, CubeSub.lift_compose, exteriorMap_lift]
      exact (image.enlarged_on_newest _ fresh).trans
        (imageEq.trans ((image.pull sub).enlarged_on_newest next freshAfter).symm)
    · have outerAfter : (box.pull sub).extent.holds (exteriorMap next) := by
        change box.extent.holds (sub.thenDo (exteriorMap next))
        rw [← exteriorMap_lift]
        exact outer
      exact (image.enlarged_on_exterior _ outer).trans
        ((box.side.value_congr (exteriorMap_lift sub next) outer outerAfter).trans
          ((image.pull sub).enlarged_on_exterior next outerAfter).symm)

variable {cof : Cofibrations} (kan : Kan cof over)
variable (allowEndpoint : ∀ d, cof.allows (Extent.newest d true)) (allowed : cof.allows box.extent)

def preservation : family.At (d+1) :=
  kan.compose image.enlarged (cof.union (allowEndpoint d) (cof.pull allowed CubeSub.weaken))

theorem preservation_at :
    over.apply (image.preservation kan allowEndpoint allowed) = context.restrict box.upper CubeSub.weaken :=
  (kan.atUpper _ _).trans (Box.end_restrict box.parameter CubeSub.weaken true).symm

theorem preservation_lower :
    family.restrict (image.preservation kan allowEndpoint allowed) (CubeSub.close false) = kan.compose box allowed :=
  (kan.natural _ _ _).trans (kan.compose_equal image.enlarged_lower _ _)

theorem preservation_upper :
    family.restrict (image.preservation kan allowEndpoint allowed) (CubeSub.close true) =
      family.restrict image.value (CubeSub.close true) := by
  let active := Extent.newest_close_active d true
  refine (kan.onSide image.enlarged _ (CubeSub.close true) (.inl active)).trans ?_
  change family.restrict (image.enlargedSide.value (CubeSub.close true) (.inl active)) (CubeSub.close true) = _
  rw [image.enlarged_on_newest _ active]
  change family.restrict (family.restrict image.value (CubeSub.weaken.thenDo (CubeSub.close true)).lift)
    (CubeSub.close true) = _
  rw [weaken_close, cube_lift_identity, family.identity]

theorem preservation_on_exterior (sub : CubeSub d e) (active : box.extent.holds sub) :
    family.restrict (image.preservation kan allowEndpoint allowed) sub.lift =
      ((box.side.endpoint true).constantWall).value sub active := by
  have visible : box.extent.holds (exteriorMap sub.lift) := by
    change box.extent.holds (CubeSub.weaken.thenDo sub.lift)
    rw [weaken_lift]
    exact box.extent.stable active CubeSub.weaken
  refine (kan.onSide image.enlarged _ sub.lift (.inr visible)).trans ?_
  change family.restrict (image.enlargedSide.value sub.lift (.inr visible)) (CubeSub.close true) = _
  rw [image.enlarged_on_exterior _ visible]
  have same := (box.side.endpoint true).natural sub CubeSub.weaken active (box.extent.stable active CubeSub.weaken)
  exact (congrArg (fun value => family.restrict value (CubeSub.close true))
    (box.side.value_congr (weaken_lift sub) visible _)).trans same.symm

theorem preservation_pull (sub : CubeSub d e) :
    family.restrict (image.preservation kan allowEndpoint allowed) sub.lift =
      (image.pull sub).preservation kan allowEndpoint (cof.pull allowed sub) :=
  (kan.natural _ _ _).trans (kan.compose_equal (image.enlarged_pull sub) _ _)

theorem preservation_equal {nextBox : Box over d} {next : FillingImage nextBox}
    (boxes : box = nextBox) (values : image.value = next.value) (nextAllowed : cof.allows nextBox.extent) :
    image.preservation kan allowEndpoint allowed = next.preservation kan allowEndpoint nextAllowed := by
  subst nextBox
  cases image
  cases next
  cases values
  rfl

end FillingImage

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable {cof : Cofibrations} (baseKan : Kan cof data.baseOver) {partKan : Kan cof data.partFaceOver}
variable (filling : Filling partKan) (allowEndpoint : ∀ d, cof.allows (Extent.newest d true))
variable (box : Box data.contextMap d) (allowed : cof.allows box.extent)

/-- Forward image of the actual filler in the partial family. -/
def filledImage (whole : face.holds box.parameter) : FillingImage (unglueBox box) where
  value := data.forward.apply (filling.fill (projectPart box whole) allowed)
  atParameter := (data.over _).trans (congrArg Subtype.val (filling.atParameter (projectPart box whole) allowed))
  lower :=
    (data.forward.natural (filling.fill (projectPart box whole) allowed) (CubeSub.close false)).trans
      ((congrArg data.forward.apply (filling.lower (projectPart box whole) allowed)).trans (by
        have opened : face.holds (data.contextMap.apply box.cap) :=
          box.capAt.symm ▸ face.stable whole (CubeSub.close false)
        exact congrArg Value.base (data.fromPart_openAt box.cap.2 opened)))
  onSide sub active := by
    rw [data.forward.natural, filling.onSide (projectPart box whole) allowed sub active]
    have opened : face.holds (data.contextMap.apply (box.side.value sub active)) :=
      (box.sideAt sub active).symm ▸ face.stable whole sub.lift
    exact congrArg Value.base (data.fromPart_openAt (box.side.value sub active).2 opened)

def preserveAt (whole : face.holds box.parameter) : data.Base.At (d+1) :=
  (filledImage filling box allowed whole).preservation baseKan allowEndpoint allowed

theorem preserveAt_pull (whole : face.holds box.parameter) (sub : CubeSub d e) :
    data.Base.restrict (preserveAt baseKan filling allowEndpoint box allowed whole) sub.lift =
      preserveAt baseKan filling allowEndpoint (box.pull sub) (cof.pull allowed sub) (face.stable whole sub.lift) := by
  refine ((filledImage filling box allowed whole).preservation_pull baseKan allowEndpoint allowed sub).trans ?_
  apply FillingImage.preservation_equal (boxes := unglueBox_pull box sub)
  change data.Base.restrict (data.forward.apply (filling.fill (projectPart box whole) allowed)) sub.lift = _
  exact (data.forward.natural _ sub.lift).trans (congrArg data.forward.apply
    ((filling.natural (projectPart box whole) allowed sub).trans
      (filling.fill_equal (projectPart_pull box whole sub) _ (cof.pull allowed sub))))

theorem preserveAt_equal {nextBox : Box data.contextMap d} (same : box = nextBox)
    (nextAllowed : cof.allows nextBox.extent) (whole : face.holds box.parameter) (after : face.holds nextBox.parameter) :
    preserveAt baseKan filling allowEndpoint box allowed whole =
      preserveAt baseKan filling allowEndpoint nextBox nextAllowed after := by
  subst nextBox
  rfl

def wholePreservation : Wall data.Base (wholeExtent box) where
  value sub whole := preserveAt baseKan filling allowEndpoint (box.pull sub) (cof.pull allowed sub) whole
  natural sub next active after :=
    (preserveAt_pull baseKan filling allowEndpoint (box.pull sub) (cof.pull allowed sub) active next).trans
      (preserveAt_equal baseKan filling allowEndpoint _ _ (box.pull_compose sub next) _ _ after)
  congruent same before after :=
    preserveAt_equal baseKan filling allowEndpoint _ _ (box.pull_congruent same) _ before after

theorem wholePreservation_at (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    data.baseOver.apply ((wholePreservation baseKan filling allowEndpoint box allowed).value sub active) =
      context.restrict box.upper (sub.thenDo CubeSub.weaken) := by
  refine ((filledImage filling (box.pull sub) (cof.pull allowed sub) active).preservation_at
    baseKan allowEndpoint (cof.pull allowed sub)).trans ?_
  change context.restrict (context.restrict (context.restrict box.parameter sub.lift) (CubeSub.close true)) CubeSub.weaken = _
  rw [← Box.end_restrict, context.compose]
  rfl

theorem wholePreservation_lower (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    ((wholePreservation baseKan filling allowEndpoint box allowed).endpoint false).value sub active =
      data.Base.restrict (approximation baseKan box allowed) sub :=
  ((filledImage filling (box.pull sub) (cof.pull allowed sub) active).preservation_lower
      baseKan allowEndpoint (cof.pull allowed sub)).trans
    (approximation_pull baseKan box allowed sub).symm

theorem wholePreservation_upper (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    ((wholePreservation baseKan filling allowEndpoint box allowed).endpoint true).value sub active =
      data.forward.apply ((wholeComposite box allowed partKan).value sub active) := by
  refine ((filledImage filling (box.pull sub) (cof.pull allowed sub) active).preservation_upper
    baseKan allowEndpoint (cof.pull allowed sub)).trans ?_
  exact (data.forward.natural _ (CubeSub.close true)).trans
    (congrArg data.forward.apply (filling.upper (projectPart (box.pull sub) active) (cof.pull allowed sub)))

theorem wholePreservation_overlap (sub : CubeSub d e) (active : (wholeExtent box).holds sub)
    (outer : box.extent.holds sub) :
    (wholePreservation baseKan filling allowEndpoint box allowed).value sub active =
      (exteriorWall box).value sub outer := by
  have full : (unglueBox (box.pull sub)).extent.holds CubeSub.identity := by
    change box.extent.holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact outer
  have onSide := (filledImage filling (box.pull sub) (cof.pull allowed sub) active).preservation_on_exterior
    baseKan allowEndpoint (cof.pull allowed sub) CubeSub.identity full
  rw [cube_lift_identity, data.Base.identity] at onSide
  refine onSide.trans ?_
  change data.Base.restrict (data.Base.restrict ((unglueBox box).side.value (sub.thenDo CubeSub.identity) full)
      (CubeSub.close true)) CubeSub.weaken = _
  exact congrArg (fun wall => data.Base.restrict (data.Base.restrict wall (CubeSub.close true)) CubeSub.weaken)
    ((unglueBox box).side.value_congr (cube_right_identity sub) full outer)

theorem wholePreservation_pull (sub : CubeSub d e) (next : CubeSub e f)
    (before : (wholeExtent box).holds (sub.thenDo next)) (after : (wholeExtent (box.pull sub)).holds next) :
    (wholePreservation baseKan filling allowEndpoint box allowed).value (sub.thenDo next) before =
      (wholePreservation baseKan filling allowEndpoint (box.pull sub) (cof.pull allowed sub)).value next after :=
  preserveAt_equal baseKan filling allowEndpoint _ _ (box.pull_compose sub next).symm _ before after

end Data

end NatCubical.Glue.Sections
