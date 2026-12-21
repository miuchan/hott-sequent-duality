import CubicalPresheafKan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

theorem weaken_lift (sub : CubeSub d e) :
    CubeSub.weaken.thenDo sub.lift = sub.thenDo CubeSub.weaken := rfl

theorem weaken_close (d : Nat) (endpoint : Bool) :
    (CubeSub.weaken : CubeSub d (d+1)).thenDo (CubeSub.close endpoint) = CubeSub.identity := rfl

theorem restrict_weaken_lift (family : Presheaf) (value : family.At d) (sub : CubeSub d e) :
    family.restrict (family.restrict value CubeSub.weaken) sub.lift =
      family.restrict (family.restrict value sub) CubeSub.weaken := by
  rw [family.compose, family.compose, weaken_lift]

theorem restrict_weaken_close (family : Presheaf) (value : family.At d) (endpoint : Bool) :
    family.restrict (family.restrict value CubeSub.weaken) (CubeSub.close endpoint) = value := by
  rw [family.compose, weaken_close, family.identity]

def Partial.constantWall {family : Presheaf} {extent : Extent d} (sectionData : Partial family extent) :
    Wall family extent where
  value sub active := family.restrict (sectionData.value sub active) CubeSub.weaken
  natural sub next active after := by
    rw [restrict_weaken_lift, sectionData.natural sub next active after]
  congruent same active after := congrArg (fun x => family.restrict x CubeSub.weaken)
    (sectionData.congruent same active after)

/-- The inner face as a presheaf of parameters. A partial type composes
    over this context, including only lines entirely in the face. -/
def Face.context {context : Presheaf.{u}} (face : Face context) : Presheaf.{u} where
  At d := {parameter : context.At d // face.holds parameter}
  restrict value sub := ⟨context.restrict value.val sub, face.stable value.property sub⟩
  identity value := Subtype.ext (context.identity value.val)
  compose value first next := Subtype.ext (context.compose value.val first next)
  congruent := by
    intro d e value first next same
    exact Subtype.ext (context.congruent value.val same)

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}

def partFaceOver (data : Data.{u,v} context face) : Map data.Part face.context where
  apply value := ⟨data.partOver.apply value, data.supported value⟩
  natural value sub := Subtype.ext (data.partOver.natural value sub)

variable {cof : Cofibrations} (baseKan : Kan cof data.baseOver)
variable (box : Box data.contextMap d) (allowed : cof.allows box.extent)

def unglueBox : Box data.baseOver d := box.map data.unglue (fun value => value.2.base_at)

theorem unglueBox_pull (sub : CubeSub d e) :
    (unglueBox box).pull sub = unglueBox (box.pull sub) :=
  box.map_pull data.unglue (fun value => value.2.base_at) sub

def approximation : data.Base.At d := baseKan.compose (unglueBox box) allowed

theorem approximation_at : data.baseOver.apply (approximation baseKan box allowed) = box.upper :=
  baseKan.atUpper _ _

theorem approximation_pull (sub : CubeSub d e) :
    data.Base.restrict (approximation baseKan box allowed) sub =
      approximation baseKan (box.pull sub) (cof.pull allowed sub) := by
  let left : {input : Box data.baseOver e // cof.allows input.extent} :=
    ⟨(unglueBox box).pull sub, cof.pull allowed sub⟩
  let right : {input : Box data.baseOver e // cof.allows input.extent} :=
    ⟨unglueBox (box.pull sub), cof.pull allowed sub⟩
  have equal : left = right := Subtype.ext (unglueBox_pull box sub)
  exact (baseKan.natural (unglueBox box) allowed sub).trans
    (congrArg (fun projected => baseKan.compose projected.val projected.property) equal)

abbrev upperExtent : Extent d := Extent.atParameter face box.upper

def wholeExtent : Extent d where
  holds sub := face.holds (context.restrict box.parameter sub.lift)
  stable := by
    intro e f sub active next
    rw [← CubeSub.lift_compose, ← context.compose]
    exact face.stable active next.lift
  congruent same := by rw [context.congruent box.parameter same.lift]

theorem whole_to_upper (sub : CubeSub d e) (whole : (wholeExtent box).holds sub) :
    (upperExtent box).holds sub := by
  change face.holds (context.restrict box.upper sub)
  unfold Box.upper
  rw [Box.end_restrict]
  exact face.stable whole (CubeSub.close true)

theorem wholeExtent_pull (sub : CubeSub d e) :
    wholeExtent (box.pull sub) = (wholeExtent box).pull sub := by
  apply Extent.ext_holds
  intro f next
  change face.holds (context.restrict (context.restrict box.parameter sub.lift) next.lift) ↔
    face.holds (context.restrict box.parameter (sub.thenDo next).lift)
  rw [context.compose, CubeSub.lift_compose]

theorem upperExtent_pull (sub : CubeSub d e) :
    upperExtent (box.pull sub) = (upperExtent box).pull sub :=
  (congrArg (Extent.atParameter face) (Box.end_restrict box.parameter sub true).symm).trans
    (Extent.at_restrict face box.upper sub)

theorem upperExtent_formula {guard : Dimension (d+1)}
    (presented : Extent.atParameter face box.parameter = Extent.formula guard) :
    upperExtent box = Extent.formula (guard.subst (CubeSub.close true)) := by
  exact (Extent.at_restrict face box.parameter (CubeSub.close true)).trans
    ((congrArg (fun extent => extent.pull (CubeSub.close true)) presented).trans
      (Extent.formula_pull guard (CubeSub.close true)))

theorem wholeExtent_formula {guard : Dimension (d+1)}
    (presented : Extent.atParameter face box.parameter = Extent.formula guard) :
    wholeExtent box = Extent.formula (Extent.quantifyNewest guard) := by
  apply Extent.ext_holds
  intro e sub
  change (Extent.atParameter face box.parameter).holds sub.lift ↔
    (Extent.formula (Extent.quantifyNewest guard)).holds sub
  rw [presented, Extent.formula_holds, Extent.formula_holds, Extent.quantified_truth]

abbrev exteriorUpper (sub : CubeSub d e) (active : box.extent.holds sub) : data.glued.At e :=
  (box.side.endpoint true).value sub active

theorem exteriorUpper_at (sub : CubeSub d e) (active : box.extent.holds sub) :
    (exteriorUpper box sub active).1 = context.restrict box.upper sub := by
  change context.restrict ((box.side.value sub active).1) (CubeSub.close true) = _
  rw [show (box.side.value sub active).1 = context.restrict box.parameter sub.lift from box.sideAt sub active,
    ← Box.end_restrict]
  rfl

abbrev exteriorBase (sub : CubeSub d e) (active : box.extent.holds sub) : data.Base.At e :=
  (exteriorUpper box sub active).2.base

theorem exteriorBase_eq_endpoint (sub : CubeSub d e) (active : box.extent.holds sub) :
    exteriorBase box sub active = ((unglueBox box).side.endpoint true).value sub active := rfl

def exteriorWall : Wall data.Base box.extent := ((unglueBox box).side.endpoint true).constantWall

def exteriorPiece (sub : CubeSub d e) (outer : box.extent.holds sub) (inner : (upperExtent box).holds sub) :
    data.Part.At e :=
  ((exteriorUpper box sub outer).2.openAt ((exteriorUpper_at box sub outer).symm ▸ inner)).val

private theorem open_congr {left right : data.glued.At e} (equal : left = right)
    (before : face.holds left.1) (after : face.holds right.1) :
    (left.2.openAt before).val = (right.2.openAt after).val := by
  cases equal
  rfl

private theorem open_restrict (value : data.glued.At d) (active : face.holds value.1)
    (sub : CubeSub d e) (opened : face.holds (data.glued.restrict value sub).1) :
    data.Part.restrict (value.2.openAt active).val sub =
      ((data.glued.restrict value sub).2.openAt opened).val :=
  (value.2.natural CubeSub.identity sub _ opened).trans (value.2.openAt_restrict sub opened).symm

private theorem cap_open (whole : face.holds box.parameter) : face.holds box.cap.1 :=
  show face.holds (data.contextMap.apply box.cap) from box.capAt.symm ▸ face.stable whole (CubeSub.close false)

private theorem wall_open (whole : face.holds box.parameter) (sub : CubeSub d e)
    (active : box.extent.holds sub) : face.holds (box.side.value sub active).1 :=
  show face.holds (data.contextMap.apply (box.side.value sub active)) from
    (box.sideAt sub active).symm ▸ face.stable whole sub.lift

/-- On the whole-line face the actual glued cap and every actual side
    line project to the component box of the partial type. -/
def projectPart (whole : face.holds box.parameter) : Box data.partFaceOver d where
  parameter := ⟨box.parameter, whole⟩
  extent := box.extent
  cap := (box.cap.2.openAt (cap_open box whole)).val
  side :=
    { value := fun sub active => ((box.side.value sub active).2.openAt (wall_open box whole sub active)).val
      natural := fun sub next active after =>
        let was := wall_open box whole sub active
        let now := face.stable was next.lift
        (open_restrict (box.side.value sub active) was next.lift now).trans
          (open_congr (box.side.natural sub next active after) now (wall_open box whole _ after))
      congruent := fun same active after =>
        open_congr (box.side.congruent same active after) _ _ }
  capAt := Subtype.ext ((box.cap.2.openAt _).property.trans box.capAt)
  sideAt sub active := Subtype.ext
    (((box.side.value sub active).2.openAt (wall_open box whole sub active)).property.trans (box.sideAt sub active))
  lower sub active := by
    let wallProof := wall_open box whole sub active
    let atLower := face.stable wallProof (CubeSub.close false)
    let capProof := cap_open box whole
    let atCap := face.stable capProof sub
    exact (open_restrict (box.side.value sub active) wallProof (CubeSub.close false) atLower).trans
      ((open_congr (box.lower sub active) atLower atCap).trans (open_restrict box.cap capProof sub atCap).symm)

theorem projectPart_pull (whole : face.holds box.parameter) (sub : CubeSub d e) :
    (projectPart box whole).pull sub = projectPart (box.pull sub) (face.stable whole sub.lift) := by
  apply Box.ext_components
    (left := (projectPart box whole).pull sub) (right := projectPart (box.pull sub) (face.stable whole sub.lift))
    rfl rfl (open_restrict box.cap (cap_open box whole) sub (cap_open (box.pull sub) (face.stable whole sub.lift)))
  intros
  rfl

private theorem projectPart_congr {first next : Box data.contextMap d} (same : first = next)
    (before : face.holds first.parameter) (after : face.holds next.parameter) :
    projectPart first before = projectPart next after := by
  cases same
  rfl

variable (partKan : Kan cof data.partFaceOver)

def wholeComposite : Partial data.Part (wholeExtent box) where
  value sub whole := partKan.compose (projectPart (box.pull sub) whole) (cof.pull allowed sub)
  natural := by
    intro e f sub next active after
    let beforeBox := projectPart (box.pull sub) active
    let left : {input : Box data.partFaceOver f // cof.allows input.extent} :=
      ⟨beforeBox.pull next, cof.pull (cof.pull allowed sub) next⟩
    let right : {input : Box data.partFaceOver f // cof.allows input.extent} :=
      ⟨projectPart (box.pull (sub.thenDo next)) after, cof.pull allowed (sub.thenDo next)⟩
    have equal : left = right := Subtype.ext
      ((projectPart_pull (box.pull sub) active next).trans
        (projectPart_congr (box.pull_compose sub next) (face.stable active next.lift) after))
    exact (partKan.natural beforeBox (cof.pull allowed sub) next).trans
      (congrArg (fun checked => partKan.compose checked.val checked.property) equal)
  congruent := by
    intro e first next same before after
    let left : {input : Box data.partFaceOver e // cof.allows input.extent} :=
      ⟨projectPart (box.pull first) before, cof.pull allowed first⟩
    let right : {input : Box data.partFaceOver e // cof.allows input.extent} :=
      ⟨projectPart (box.pull next) after, cof.pull allowed next⟩
    have equal : left = right := Subtype.ext (projectPart_congr (box.pull_congruent same) before after)
    exact congrArg (fun checked => partKan.compose checked.val checked.property) equal

theorem wholeComposite_on_exterior (sub : CubeSub d e) (whole : (wholeExtent box).holds sub)
    (active : box.extent.holds sub) :
    (wholeComposite box allowed partKan).value sub whole =
      exteriorPiece box sub active (whole_to_upper box sub whole) := by
  have full : (box.pull sub).extent.holds CubeSub.identity := by
    change box.extent.holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  refine (partKan.full (projectPart (box.pull sub) whole) _ full).trans ?_
  let wallProof := wall_open (box.pull sub) whole CubeSub.identity full
  let atUpper := face.stable wallProof (CubeSub.close true)
  exact (open_restrict (box.side.value (sub.thenDo CubeSub.identity) full)
      wallProof (CubeSub.close true) atUpper).trans
    (open_congr (congrArg (fun value => data.glued.restrict value (CubeSub.close true))
      (box.side.value_congr (cube_right_identity sub) full active)) atUpper
      ((exteriorUpper_at box sub active).symm ▸ whole_to_upper box sub whole))

theorem wholeComposite_pull (sub : CubeSub d e) (next : CubeSub e f)
    (before : (wholeExtent box).holds (sub.thenDo next)) (after : (wholeExtent (box.pull sub)).holds next) :
    (wholeComposite box allowed partKan).value (sub.thenDo next) before =
      (wholeComposite (box.pull sub) (cof.pull allowed sub) partKan).value next after := by
  let left : {input : Box data.partFaceOver f // cof.allows input.extent} :=
    ⟨projectPart (box.pull (sub.thenDo next)) before, cof.pull allowed (sub.thenDo next)⟩
  let right : {input : Box data.partFaceOver f // cof.allows input.extent} :=
    ⟨projectPart ((box.pull sub).pull next) after, cof.pull (cof.pull allowed sub) next⟩
  have equal : left = right := Subtype.ext (projectPart_congr (box.pull_compose sub next).symm before after)
  exact congrArg (fun checked => partKan.compose checked.val checked.property) equal

theorem exteriorPiece_restrict (sub : CubeSub d e) (next : CubeSub e f)
    (active : box.extent.holds sub) (after : box.extent.holds (sub.thenDo next))
    (opened : face.holds (context.restrict (exteriorUpper box sub active).1 next))
    (inner : (upperExtent box).holds (sub.thenDo next)) :
    (exteriorUpper box sub active).2.pieces next opened = exteriorPiece box (sub.thenDo next) after inner := by
  have equal := (box.side.endpoint true).natural sub next active after
  exact ((exteriorUpper box sub active).2.openAt_restrict next opened).symm.trans
    (open_congr equal opened ((exteriorUpper_at box _ after).symm ▸ inner))

theorem approximation_on_exterior (sub : CubeSub d e) (active : box.extent.holds sub) :
    data.Base.restrict (approximation baseKan box allowed) sub = exteriorBase box sub active :=
  baseKan.onSide (unglueBox box) allowed sub active

/-- The endpoint extension produces the partial term and the actual
    correction paths on the upper face. Their overlap with the exterior
    is prescribed on the whole path, not just at its endpoints. -/
structure EndpointExtension where
  piece : Partial data.Part (upperExtent box)
  path : Wall data.Base (upperExtent box)
  pathAt : ∀ {e} (sub : CubeSub d e) (active : (upperExtent box).holds sub),
    data.baseOver.apply (path.value sub active) =
      context.restrict box.upper (sub.thenDo CubeSub.weaken)
  lower : ∀ {e} (sub : CubeSub d e) (active : (upperExtent box).holds sub),
    (path.endpoint false).value sub active = data.Base.restrict (approximation baseKan box allowed) sub
  upper : ∀ {e} (sub : CubeSub d e) (active : (upperExtent box).holds sub),
    (path.endpoint true).value sub active = data.forward.apply (piece.value sub active)
  overlap : ∀ {e} (sub : CubeSub d e) (inner : (upperExtent box).holds sub) (outer : box.extent.holds sub),
    path.value sub inner = (exteriorWall box).value sub outer
  onExterior : ∀ {e} (sub : CubeSub d e) (inner : (upperExtent box).holds sub) (outer : box.extent.holds sub),
    piece.value sub inner = exteriorPiece box sub outer inner

namespace EndpointExtension

variable {baseKan box allowed} (extension : EndpointExtension baseKan box allowed)
variable (test : face.Test)

def decidableUpper {e} (sub : CubeSub d e) : Decidable ((upperExtent box).holds sub) :=
  decidable_of_iff (test.exposed (context.restrict box.upper sub) = true) (test.exposed_iff _)

def correctionWall : Wall data.Base ((upperExtent box).union box.extent) :=
  @Wall.union _ _ _ _ extension.path (exteriorWall box) (decidableUpper (box := box) test) extension.overlap

theorem correctionWall_inner (sub : CubeSub d e) (active : (upperExtent box).holds sub) :
    (extension.correctionWall test).value sub (.inl active) = extension.path.value sub active := by
  letI {e} (next : CubeSub d e) := decidableUpper (box := box) test next
  exact Wall.union_left extension.path (exteriorWall box) extension.overlap sub active

theorem correctionWall_exterior (sub : CubeSub d e) (active : box.extent.holds sub) :
    (extension.correctionWall test).value sub (.inr active) = (exteriorWall box).value sub active := by
  letI {e} (next : CubeSub d e) := decidableUpper (box := box) test next
  exact Wall.union_right extension.path (exteriorWall box) extension.overlap sub active

def correctedBox : Box data.baseOver d where
  parameter := context.restrict box.upper CubeSub.weaken
  extent := (upperExtent box).union box.extent
  cap := approximation baseKan box allowed
  side := extension.correctionWall test
  capAt := (approximation_at _ _ _).trans (restrict_weaken_close context box.upper false).symm
  sideAt sub active := by
    rw [context.compose, weaken_lift]
    rcases active with inner | outer
    · exact (congrArg data.baseOver.apply (extension.correctionWall_inner test sub inner)).trans (extension.pathAt sub inner)
    · refine (congrArg data.baseOver.apply (extension.correctionWall_exterior test sub outer)).trans ?_
      change data.baseOver.apply (data.Base.restrict (exteriorBase box sub outer) CubeSub.weaken) = _
      rw [← data.baseOver.natural, (exteriorUpper box sub outer).2.base_at, exteriorUpper_at, context.compose]
  lower sub active := by
    rcases active with inner | outer
    · exact (congrArg (fun x => data.Base.restrict x (CubeSub.close false))
        (extension.correctionWall_inner test sub inner)).trans (extension.lower sub inner)
    · refine (congrArg (fun x => data.Base.restrict x (CubeSub.close false))
        (extension.correctionWall_exterior test sub outer)).trans ?_
      exact (restrict_weaken_close data.Base (exteriorBase box sub outer) false).trans
        (approximation_on_exterior baseKan box allowed sub outer).symm

def resultValue (upperAllowed : cof.allows (upperExtent box)) : data.Value box.upper where
  base := baseKan.compose (extension.correctedBox test) (cof.union upperAllowed allowed)
  base_at := (baseKan.atUpper _ _).trans (restrict_weaken_close context box.upper true)
  pieces := extension.piece.value
  natural := extension.piece.natural
  congruent := extension.piece.congruent
  agrees sub inner :=
    ((baseKan.onSide (extension.correctedBox test) (cof.union upperAllowed allowed) sub (.inl inner)).trans
      ((congrArg (fun x => data.Base.restrict x (CubeSub.close true))
        (extension.correctionWall_inner test sub inner)).trans (extension.upper sub inner))).symm

theorem result_base_on_exterior (upperAllowed : cof.allows (upperExtent box))
    (sub : CubeSub d e) (active : box.extent.holds sub) :
    data.Base.restrict (extension.resultValue test upperAllowed).base sub = exteriorBase box sub active := by
  refine (baseKan.onSide (extension.correctedBox test) _ sub (.inr active)).trans ?_
  exact (congrArg (fun x => data.Base.restrict x (CubeSub.close true))
      (extension.correctionWall_exterior test sub active)).trans
    (restrict_weaken_close data.Base (exteriorBase box sub active) true)

theorem result_full (upperAllowed : cof.allows (upperExtent box))
    (active : box.extent.holds CubeSub.identity) :
    (⟨box.upper, extension.resultValue test upperAllowed⟩ : data.glued.At d) =
      exteriorUpper box CubeSub.identity active := by
  have parameter := (exteriorUpper_at box CubeSub.identity active).trans (context.identity box.upper)
  apply Sigma.ext parameter.symm
  apply Value.heq_components parameter.symm
  · exact (data.Base.identity _).symm.trans (extension.result_base_on_exterior test upperAllowed CubeSub.identity active)
  · intro e sub inner opened
    have outer := box.extent.stable active sub
    exact (extension.onExterior sub inner outer).trans
      (exteriorPiece_restrict box CubeSub.identity sub active outer opened inner).symm

/-- If the endpoint extension returns the prescribed partial term on the
    whole-line boundary, the stored Glue result returns that same composite. -/
theorem result_on_whole (upperAllowed : cof.allows (upperExtent box)) (partKan : Kan cof data.partFaceOver)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub)
    (extendsBoundary :
      extension.piece.value sub (whole_to_upper box sub active) = (wholeComposite box allowed partKan).value sub active) :
    (((extension.resultValue test upperAllowed).restrict sub).openAt (whole_to_upper box sub active)).val =
      (wholeComposite box allowed partKan).value sub active :=
  ((extension.resultValue test upperAllowed).openAt_restrict sub (whole_to_upper box sub active)).trans extendsBoundary

end EndpointExtension

/-- Uniform endpoint extension on the upper face. The comparisons here
    concern the extension itself on a changed box, before base correction. -/
structure UniformExtension where
  upperAllowed : ∀ {d} (box : Box data.contextMap d), cof.allows box.extent → cof.allows (upperExtent box)
  choose : ∀ {d} (box : Box data.contextMap d) (allowed : cof.allows box.extent),
    EndpointExtension baseKan box allowed
  path_pull : ∀ {d e f} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (next : CubeSub e f) (before : (upperExtent box).holds (sub.thenDo next))
    (after : (upperExtent (box.pull sub)).holds next),
    (choose box allowed).path.value (sub.thenDo next) before =
      (choose (box.pull sub) (cof.pull allowed sub)).path.value next after
  piece_pull : ∀ {d e f} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (next : CubeSub e f) (before : (upperExtent box).holds (sub.thenDo next))
    (after : (upperExtent (box.pull sub)).holds next),
    (choose box allowed).piece.value (sub.thenDo next) before =
      (choose (box.pull sub) (cof.pull allowed sub)).piece.value next after

namespace UniformExtension

variable {baseKan} (extensions : UniformExtension baseKan) (test : face.Test)

theorem correctedBox_pull (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) :
    ((extensions.choose box allowed).correctedBox test).pull sub =
      (extensions.choose (box.pull sub) (cof.pull allowed sub)).correctedBox test := by
  apply Box.ext_components
  · change context.restrict (context.restrict box.upper CubeSub.weaken) sub.lift =
      context.restrict (box.pull sub).upper CubeSub.weaken
    exact (restrict_weaken_lift context box.upper sub).trans
      (congrArg (fun x => context.restrict x CubeSub.weaken) (Box.end_restrict box.parameter sub true))
  · apply Extent.ext_holds
    intro f next
    change (upperExtent box).holds (sub.thenDo next) ∨ box.extent.holds (sub.thenDo next) ↔
      (upperExtent (box.pull sub)).holds next ∨ (box.pull sub).extent.holds next
    rw [upperExtent_pull]
    rfl
  · exact approximation_pull baseKan box allowed sub
  · intro f next first last
    change ((extensions.choose box allowed).correctionWall test).value (sub.thenDo next) first =
      ((extensions.choose (box.pull sub) (cof.pull allowed sub)).correctionWall test).value next last
    rcases first with inner | outer
    · have after : (upperExtent (box.pull sub)).holds next := by
        rw [upperExtent_pull]
        exact inner
      exact ((extensions.choose box allowed).correctionWall_inner test (sub.thenDo next) inner).trans
        ((extensions.path_pull box allowed sub next inner after).trans
          ((extensions.choose (box.pull sub) (cof.pull allowed sub)).correctionWall_inner test next after).symm)
    · exact ((extensions.choose box allowed).correctionWall_exterior test (sub.thenDo next) outer).trans
        ((extensions.choose (box.pull sub) (cof.pull allowed sub)).correctionWall_exterior test next outer).symm

def result (box : Box data.contextMap d) (allowed : cof.allows box.extent) : data.glued.At d :=
  ⟨box.upper, (extensions.choose box allowed).resultValue test (extensions.upperAllowed box allowed)⟩

theorem result_pull (box : Box data.contextMap d) (allowed : cof.allows box.extent) (sub : CubeSub d e) :
    data.glued.restrict (extensions.result test box allowed) sub =
      extensions.result test (box.pull sub) (cof.pull allowed sub) := by
  have same := Box.end_restrict box.parameter sub true
  apply Sigma.ext same
  apply Value.heq_components same
  · let correction := (extensions.choose box allowed).correctedBox test
    let left : {input : Box data.baseOver e // cof.allows input.extent} :=
      ⟨correction.pull sub, cof.pull (cof.union (extensions.upperAllowed box allowed) allowed) sub⟩
    let right : {input : Box data.baseOver e // cof.allows input.extent} :=
      ⟨(extensions.choose (box.pull sub) (cof.pull allowed sub)).correctedBox test,
        cof.union (extensions.upperAllowed (box.pull sub) (cof.pull allowed sub)) (cof.pull allowed sub)⟩
    have boxes : left = right := Subtype.ext (extensions.correctedBox_pull test box allowed sub)
    exact (baseKan.natural correction (cof.union (extensions.upperAllowed box allowed) allowed) sub).trans
      (congrArg (fun certified => baseKan.compose certified.val certified.property) boxes)
  · intro f next before after
    exact extensions.piece_pull box allowed sub next _ after

/-- The final CCHM correction gives a uniform Kan operation from a
    uniform endpoint extension on the actual partial face. -/
def glueKan : Kan cof data.contextMap where
  compose := extensions.result test
  atUpper _ _ := rfl
  natural := extensions.result_pull test
  full box allowed active := (extensions.choose box allowed).result_full test (extensions.upperAllowed box allowed) active

end UniformExtension
end Data

namespace Examples

private def movingFace : Dimension 2 := .join (.literal 0 true) (.literal 1 false)
private def quantifiedTruth (sub : CubeSub 1 e) : Bool :=
  ((Extent.quantifyNewest movingFace).subst sub).erase.holds []

-- The upper endpoint opens the face even on the unassigned exterior cube.
#guard (movingFace.subst (CubeSub.close true)).erase.holds []
#guard !(quantifiedTruth CubeSub.identity)
#guard quantifiedTruth (CubeSub.close false : CubeSub 1 0)
#guard !(quantifiedTruth (CubeSub.close true : CubeSub 1 0))
#guard (movingFace.subst (CubeSub.close false : CubeSub 1 0).lift).erase.holds []

end Examples

end NatCubical.Glue.Sections
