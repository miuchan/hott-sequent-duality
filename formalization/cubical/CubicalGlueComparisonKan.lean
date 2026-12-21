import CubicalGlueFamilyComparison

namespace NatCubical.Glue.Sections.Data.GlueComparison

open BoundSides (CubeSub Dimension)

universe u v w z

variable {source : Presheaf.{w}} {target : Presheaf.{z}} {sourceFace : Face source} {targetFace : Face target}
variable {first : Data.{w,u} source sourceFace} {next : Data.{z,v} target targetFace} {change : Map source target}
variable (comparison : GlueComparison first next change)

def faceMap : Map sourceFace.context targetFace.context where
  apply parameter := ⟨change.apply parameter.val, (comparison.face parameter.val).mp parameter.property⟩
  natural parameter sub := Subtype.ext (change.natural parameter.val sub)

def partAlongFace : FamilyMap first.partFaceOver next.partFaceOver comparison.faceMap :=
  ⟨comparison.part.value, fun part => Subtype.ext (comparison.part.over part)⟩

def mapFibreBoundary {d : Nat} {base : first.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := first) base extent) :
    FibreBoundary (data := next) (comparison.base.value.apply base) extent where
  piece :=
    { value := fun sub active => comparison.part.value.apply (boundary.piece.value sub active)
      natural := fun sub after active full => (comparison.part.value.natural _ after).trans
        (congrArg comparison.part.value.apply (boundary.piece.natural sub after active full))
      congruent := fun same active full =>
        congrArg comparison.part.value.apply (boundary.piece.congruent same active full) }
  path := boundary.path.map comparison.base.value
  pathAt sub active := by
    refine (comparison.base.over _).trans ((congrArg change.apply (boundary.pathAt sub active)).trans ?_)
    exact (change.natural _ _).symm.trans
      (congrArg (fun parameter => target.restrict parameter (sub.thenDo CubeSub.weaken)) (comparison.base.over base).symm)
  lower sub active := by
    change next.Base.restrict (comparison.base.value.apply (boundary.path.value sub active)) (CubeSub.close false) =
      next.Base.restrict (comparison.base.value.apply base) sub
    exact (comparison.base.value.natural _ _).trans
      ((congrArg comparison.base.value.apply (boundary.lower sub active)).trans
        (comparison.base.value.natural base sub).symm)
  upper sub active := by
    change next.Base.restrict (comparison.base.value.apply (boundary.path.value sub active)) (CubeSub.close true) =
      next.forward.apply (comparison.part.value.apply (boundary.piece.value sub active))
    rw [comparison.base.value.natural]
    exact (congrArg comparison.base.value.apply (boundary.upper sub active)).trans (comparison.forward _)

/-- Exact preservation of the chosen relative extension, including its
    path coordinate, by the actual part and base projections. -/
def PreservesFibreExtension {cof : Cofibrations}
    (firstExtension : FibreExtension (data := first) (cof := cof))
    (nextExtension : FibreExtension (data := next) (cof := cof)) : Prop :=
  ∀ {d : Nat} (base : first.Base.At d) (extent : Extent d) (active : sourceFace.holds (first.baseOver.apply base))
    (nextActive : targetFace.holds (next.baseOver.apply (comparison.base.value.apply base)))
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := first) base extent),
    let left := firstExtension.extend base extent active allowed boundary
    let right := nextExtension.extend (comparison.base.value.apply base) extent nextActive allowed
      (comparison.mapFibreBoundary boundary)
    (comparison.part.value.apply left.piece, comparison.base.value.apply left.path) = (right.piece, right.path)

variable {d : Nat} (box : Box first.contextMap d)

abbrev mappedBox := comparison.familyMap.mapBox box

theorem whole_iff {e : Nat} (sub : CubeSub d e) :
    (wholeExtent box).holds sub ↔ (wholeExtent (comparison.mappedBox box)).holds sub := by
  change sourceFace.holds (source.restrict box.parameter sub.lift) ↔
    targetFace.holds (target.restrict (change.apply box.parameter) sub.lift)
  rw [change.natural]
  exact comparison.face _

theorem upper_iff {e : Nat} (sub : CubeSub d e) :
    (upperExtent box).holds sub ↔ (upperExtent (comparison.mappedBox box)).holds sub := by
  change sourceFace.holds (source.restrict box.upper sub) ↔
    targetFace.holds (target.restrict (comparison.mappedBox box).upper sub)
  rw [← comparison.familyMap.mapBox_upper box, change.natural]
  exact comparison.face _

theorem wholeExtent_map : wholeExtent box = wholeExtent (comparison.mappedBox box) :=
  Extent.ext_holds (comparison.whole_iff box)

theorem upperExtent_map : upperExtent box = upperExtent (comparison.mappedBox box) :=
  Extent.ext_holds (comparison.upper_iff box)

theorem unglueBox_map :
    comparison.base.mapBox (unglueBox box) = unglueBox (comparison.mappedBox box) := by
  apply Box.ext_components rfl rfl rfl
  intros
  rfl

theorem openAt_map {e : Nat} {parameter : source.At e} (value : first.Value parameter)
    (active : sourceFace.holds parameter) (visible : targetFace.holds (change.apply parameter)) :
    comparison.part.value.apply (value.openAt active).val = ((comparison.value value).openAt visible).val :=
  rfl

private theorem rawOpen_congr {e : Nat} {left right : next.glued.At e}
    (same : left = right) (visible : targetFace.holds left.1) (after : targetFace.holds right.1) :
    (left.2.openAt visible).val = (right.2.openAt after).val := by
  subst right
  rfl

theorem exteriorUpper_map {e : Nat} (sub : CubeSub d e) (outer : box.extent.holds sub) :
    comparison.familyMap.value.apply (exteriorUpper box sub outer) =
      exteriorUpper (comparison.mappedBox box) sub outer :=
  (comparison.familyMap.value.natural (box.side.value sub outer) (CubeSub.close true)).symm

theorem exteriorPiece_map {e : Nat} (sub : CubeSub d e) (outer : box.extent.holds sub)
    (inner : (upperExtent box).holds sub) (after : (upperExtent (comparison.mappedBox box)).holds sub) :
    comparison.part.value.apply (exteriorPiece box sub outer inner) =
      exteriorPiece (comparison.mappedBox box) sub outer after := by
  let present : sourceFace.holds (exteriorUpper box sub outer).1 :=
    (exteriorUpper_at box sub outer).symm ▸ (show sourceFace.holds (source.restrict box.upper sub) from inner)
  let visible := (comparison.face _).mp present
  let nextVisible : targetFace.holds (exteriorUpper (comparison.mappedBox box) sub outer).1 :=
    (exteriorUpper_at (comparison.mappedBox box) sub outer).symm ▸
      (show targetFace.holds (target.restrict (comparison.mappedBox box).upper sub) from after)
  exact (comparison.openAt_map (exteriorUpper box sub outer).2 present visible).trans
    (rawOpen_congr (comparison.exteriorUpper_map box sub outer) visible nextVisible)

theorem exteriorWall_map {e : Nat} (sub : CubeSub d e) (outer : box.extent.holds sub) :
    comparison.base.value.apply ((exteriorWall box).value sub outer) =
      (exteriorWall (comparison.mappedBox box)).value sub outer := by
  let restrictBase := fun (value : next.glued.At e) => next.Base.restrict value.2.base CubeSub.weaken
  exact (comparison.base.value.natural (exteriorBase box sub outer) CubeSub.weaken).symm.trans
    (congrArg restrictBase (comparison.exteriorUpper_map box sub outer))

theorem projectPart_map (whole : sourceFace.holds box.parameter)
    (after : targetFace.holds (comparison.mappedBox box).parameter) :
    comparison.partAlongFace.mapBox (projectPart box whole) = projectPart (comparison.mappedBox box) after := by
  apply Box.ext_components rfl rfl
  · have active : sourceFace.holds (first.contextMap.apply box.cap) := box.capAt.symm ▸ sourceFace.stable whole (CubeSub.close false)
    exact comparison.openAt_map box.cap.2 active ((comparison.face _).mp active)
  · intro e sub before nextVisible
    have active : sourceFace.holds (first.contextMap.apply (box.side.value sub before)) := (box.sideAt sub before).symm ▸
      sourceFace.stable whole sub.lift
    exact comparison.openAt_map (box.side.value sub before).2 active ((comparison.face _).mp active)

private theorem projectPart_congr {e : Nat} {left right : Box next.contextMap e} (same : left = right)
    (before : targetFace.holds left.parameter) (after : targetFace.holds right.parameter) :
    projectPart left before = projectPart right after := by
  subst right
  rfl

theorem projectPart_pull_map {e : Nat} (sub : CubeSub d e) (whole : (wholeExtent box).holds sub)
    (after : (wholeExtent (comparison.mappedBox box)).holds sub) :
    comparison.partAlongFace.mapBox (projectPart (box.pull sub) whole) =
      projectPart ((comparison.mappedBox box).pull sub) after :=
  (comparison.projectPart_map (box.pull sub) whole ((comparison.face _).mp whole)).trans
    (projectPart_congr (comparison.familyMap.mapBox_pull box sub).symm ((comparison.face _).mp whole) after)

section Endpoint

variable {cof : Cofibrations} {firstBase : Kan cof first.baseOver} {nextBase : Kan cof next.baseOver}

/-- A comparison of every selected endpoint piece and path suffices to
    compare the corrected boxes and the final raw Glue compositions. -/
theorem glueKan_preserves_of_endpoint
    (basePreserves : comparison.base.Preserves firstBase nextBase)
    (firstTest : sourceFace.Test) (nextTest : targetFace.Test)
    (firstExtension : UniformExtension firstBase) (nextExtension : UniformExtension nextBase)
    (endpoint : ∀ {d e : Nat} (box : Box first.contextMap d) (allowed : cof.allows box.extent)
      (sub : CubeSub d e) (active : (upperExtent box).holds sub)
      (after : (upperExtent (comparison.mappedBox box)).holds sub),
      let left := firstExtension.choose box allowed
      let right := nextExtension.choose (comparison.mappedBox box) allowed
      (comparison.part.value.apply (left.piece.value sub active),
        comparison.base.value.apply (left.path.value sub active)) =
      (right.piece.value sub after, right.path.value sub after)) :
    comparison.familyMap.Preserves (firstExtension.glueKan firstTest) (nextExtension.glueKan nextTest) := by
  intro d box allowed
  let left := firstExtension.choose box allowed
  let right := nextExtension.choose (comparison.mappedBox box) allowed
  let leftAllowed := firstExtension.upperAllowed box allowed
  let rightAllowed := nextExtension.upperAllowed (comparison.mappedBox box) allowed
  have corrected : comparison.base.mapBox (left.correctedBox firstTest) = right.correctedBox nextTest := by
    apply Box.ext_components
    · exact (change.natural box.upper CubeSub.weaken).symm.trans
        (congrArg (fun value => target.restrict value CubeSub.weaken) (comparison.familyMap.mapBox_upper box))
    · exact congrArg (fun extent => extent.union box.extent) (comparison.upperExtent_map box)
    · exact (basePreserves (unglueBox box) allowed).trans
        (nextBase.compose_equal (comparison.unglueBox_map box) _ _)
    · intro e sub firstActive nextActive
      change comparison.base.value.apply ((left.correctionWall firstTest).value sub firstActive) =
        (right.correctionWall nextTest).value sub nextActive
      rcases firstActive with inner | outer
      · have after := (comparison.upper_iff box sub).mp inner
        exact (congrArg comparison.base.value.apply (left.correctionWall_inner firstTest sub inner)).trans
          ((congrArg Prod.snd (endpoint box allowed sub inner after)).trans
            (right.correctionWall_inner nextTest sub after).symm)
      · exact (congrArg comparison.base.value.apply (left.correctionWall_exterior firstTest sub outer)).trans
          ((comparison.exteriorWall_map box sub outer).trans
            (right.correctionWall_exterior nextTest sub outer).symm)
  change (⟨change.apply box.upper, comparison.value (left.resultValue firstTest leftAllowed)⟩ :
    next.glued.At d) = ⟨(comparison.mappedBox box).upper, right.resultValue nextTest rightAllowed⟩
  have parameter := comparison.familyMap.mapBox_upper box
  apply Sigma.ext parameter
  apply Value.heq_components parameter
  · exact (basePreserves (left.correctedBox firstTest) (cof.union leftAllowed allowed)).trans
      (nextBase.compose_equal corrected _ (cof.union rightAllowed allowed))
  · intro e sub before after
    exact congrArg Prod.fst (endpoint box allowed sub ((comparison.sideActive sub).mpr before) after)

end Endpoint


section Components

variable {cof : Cofibrations}
variable {firstBase : Kan cof first.baseOver} {nextBase : Kan cof next.baseOver}
variable {firstPart : Kan cof first.partFaceOver} {nextPart : Kan cof next.partFaceOver}
variable (basePreserves : comparison.base.Preserves firstBase nextBase)
variable (partPreserves : comparison.partAlongFace.Preserves firstPart nextPart)
variable (allowZero : ∀ n, cof.allows (Extent.newest n false))
variable (allowOne : ∀ n, cof.allows (Extent.newest n true))

private theorem approximation_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (basePreserves : comparison.base.Preserves firstBase nextBase) :
    comparison.base.value.apply (approximation firstBase box allowed) =
      approximation nextBase (comparison.mappedBox box) allowed :=
  (basePreserves (unglueBox box) allowed).trans
    (nextBase.compose_equal (comparison.unglueBox_map box) _ _)

include partPreserves in
private theorem wholeComposite_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (whole : (wholeExtent box).holds sub)
    (after : (wholeExtent (comparison.mappedBox box)).holds sub) :
    comparison.part.value.apply ((wholeComposite box allowed firstPart).value sub whole) =
      (wholeComposite (comparison.mappedBox box) allowed nextPart).value sub after :=
  (partPreserves (projectPart (box.pull sub) whole) (cof.pull allowed sub)).trans
    (nextPart.compose_equal (comparison.projectPart_pull_map box sub whole after) _ _)

include basePreserves partPreserves in
private theorem preserveAt_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (whole : sourceFace.holds box.parameter) (after : targetFace.holds (comparison.mappedBox box).parameter) :
    comparison.base.value.apply
      (preserveAt firstBase (firstPart.deriveFilling allowZero) allowOne box allowed whole) =
    preserveAt nextBase (nextPart.deriveFilling allowZero) allowOne (comparison.mappedBox box) allowed after := by
  let image := filledImage (firstPart.deriveFilling allowZero) box allowed whole
  refine (FamilyMap.Preserves.preservation comparison.base basePreserves allowOne _ allowed image).trans ?_
  apply FillingImage.preservation_equal (boxes := comparison.unglueBox_map box) (nextAllowed := allowed)
  change comparison.base.value.apply (first.forward.apply ((firstPart.deriveFilling allowZero).fill
    (projectPart box whole) allowed)) =
      next.forward.apply ((nextPart.deriveFilling allowZero).fill (projectPart (comparison.mappedBox box) after) allowed)
  exact (comparison.forward _).trans (congrArg next.forward.apply
    ((FamilyMap.Preserves.filling comparison.partAlongFace partPreserves allowZero (projectPart box whole) allowed).trans
      ((nextPart.deriveFilling allowZero).fill_equal (comparison.projectPart_map box whole after) _ _)))

include basePreserves partPreserves in
private theorem wholePreservation_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (whole : (wholeExtent box).holds sub)
    (after : (wholeExtent (comparison.mappedBox box)).holds sub) :
    comparison.base.value.apply
      ((wholePreservation firstBase (firstPart.deriveFilling allowZero) allowOne box allowed).value sub whole) =
    (wholePreservation nextBase (nextPart.deriveFilling allowZero) allowOne
      (comparison.mappedBox box) allowed).value sub after := by
  have mapped : targetFace.holds (comparison.mappedBox (box.pull sub)).parameter := (comparison.face _).mp whole
  exact (comparison.preserveAt_map basePreserves partPreserves allowZero allowOne (box.pull sub)
    (cof.pull allowed sub) whole mapped).trans
      (preserveAt_equal nextBase (nextPart.deriveFilling allowZero) allowOne _ _
        (comparison.familyMap.mapBox_pull box sub).symm _ mapped after)

theorem fibreBoundaryExtent_map (box : Box first.contextMap d) :
    fibreBoundaryExtent box = fibreBoundaryExtent (comparison.mappedBox box) := by
  change (wholeExtent box).union ((upperExtent box).intersection box.extent) =
    (wholeExtent (comparison.mappedBox box)).union ((upperExtent (comparison.mappedBox box)).intersection box.extent)
  rw [comparison.wholeExtent_map box, comparison.upperExtent_map box]

private abbrev firstPreservation : UniformPreservation firstBase firstPart :=
  derivePreservation firstBase (firstPart.deriveFilling allowZero) allowOne

private abbrev nextPreservation : UniformPreservation nextBase nextPart :=
  derivePreservation nextBase (nextPart.deriveFilling allowZero) allowOne

variable (firstTest : sourceFace.Test) (nextTest : targetFace.Test)

include basePreserves partPreserves in
theorem fibreBoundary_map (box : Box first.contextMap d) (allowed : cof.allows box.extent) :
    HEq (comparison.mapFibreBoundary
      (glueFibreBoundary firstBase firstPart box allowed firstTest (firstPreservation allowZero allowOne)))
      (glueFibreBoundary nextBase nextPart (comparison.mappedBox box) allowed nextTest (nextPreservation allowZero allowOne)) := by
  let firstPres := firstPreservation (firstBase := firstBase) (firstPart := firstPart) allowZero allowOne
  let nextPres := nextPreservation (nextBase := nextBase) (nextPart := nextPart) allowZero allowOne
  let left := glueFibreBoundary firstBase firstPart box allowed firstTest firstPres
  let right := glueFibreBoundary nextBase nextPart (comparison.mappedBox box) allowed nextTest nextPres
  apply FibreBoundary.heq_fields (left := comparison.mapFibreBoundary left) (right := right)
    (comparison.approximation_map box allowed basePreserves) (comparison.fibreBoundaryExtent_map box)
  · intro e sub before after
    change comparison.part.value.apply (left.piece.value sub before) = right.piece.value sub after
    rcases before with whole | exterior
    · have moved := (comparison.whole_iff box sub).mp whole
      exact (congrArg comparison.part.value.apply
        (glueFibreBoundary_whole_piece _ _ _ _ firstTest firstPres sub whole)).trans
        ((comparison.wholeComposite_map partPreserves box allowed sub whole moved).trans
          (glueFibreBoundary_whole_piece _ _ _ _ nextTest nextPres sub moved).symm)
    · have moved := (comparison.upper_iff box sub).mp exterior.1
      exact (congrArg comparison.part.value.apply
        (glueFibreBoundary_exterior_piece _ _ _ _ firstTest firstPres sub exterior.1 exterior.2)).trans
        ((comparison.exteriorPiece_map box sub exterior.2 exterior.1 moved).trans
          (glueFibreBoundary_exterior_piece _ _ _ _ nextTest nextPres sub moved exterior.2).symm)
  · intro e sub before after
    change comparison.base.value.apply (left.path.value sub before) = right.path.value sub after
    rcases before with whole | exterior
    · have moved := (comparison.whole_iff box sub).mp whole
      exact (congrArg comparison.base.value.apply
        (glueFibreBoundary_whole_path _ _ _ _ firstTest firstPres sub whole)).trans
        ((comparison.wholePreservation_map basePreserves partPreserves allowZero allowOne box allowed sub whole moved).trans
          (glueFibreBoundary_whole_path _ _ _ _ nextTest nextPres sub moved).symm)
    · have moved := (comparison.upper_iff box sub).mp exterior.1
      exact (congrArg comparison.base.value.apply
        (glueFibreBoundary_exterior_path _ _ _ _ firstTest firstPres sub exterior.1 exterior.2)).trans
        ((comparison.exteriorWall_map box sub exterior.2).trans
          (glueFibreBoundary_exterior_path _ _ _ _ nextTest nextPres sub moved exterior.2).symm)

variable (firstAdmissible : FibreAdmissibility (data := first) (cof := cof))
variable (nextAdmissible : FibreAdmissibility (data := next) (cof := cof))
variable (firstExtension : FibreExtension (data := first) (cof := cof))
variable (nextExtension : FibreExtension (data := next) (cof := cof))
variable (extensionPreserves : comparison.PreservesFibreExtension firstExtension nextExtension)

include basePreserves partPreserves extensionPreserves in
private theorem extendHere_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (active : sourceFace.holds box.upper) (after : targetFace.holds (comparison.mappedBox box).upper) :
    let left := (firstPreservation (firstBase := firstBase) (firstPart := firstPart) allowZero allowOne).extendHere
      box allowed firstTest firstAdmissible firstExtension active
    let right := (nextPreservation (nextBase := nextBase) (nextPart := nextPart) allowZero allowOne).extendHere
      (comparison.mappedBox box) allowed nextTest nextAdmissible nextExtension after
    (comparison.part.value.apply left.piece, comparison.base.value.apply left.path) = (right.piece, right.path) := by
  let original := comparison.mappedBox box
  let base := approximation firstBase box allowed
  let nextBaseValue := approximation nextBase original allowed
  let extent := fibreBoundaryExtent box
  let nextExtent := fibreBoundaryExtent original
  let admissible := firstAdmissible.boundaryAllowed box allowed
  let admitted := nextAdmissible.boundaryAllowed original allowed
  let initial := glueFibreBoundary firstBase firstPart box allowed firstTest
    (firstPreservation (firstBase := firstBase) (firstPart := firstPart) allowZero allowOne)
  have baseEq := comparison.approximation_map box allowed basePreserves
  have extentEq := comparison.fibreBoundaryExtent_map box
  have boundaryEq := comparison.fibreBoundary_map basePreserves partPreserves allowZero allowOne firstTest nextTest box allowed
  have baseActive : sourceFace.holds (first.baseOver.apply base) :=
    (approximation_at firstBase box allowed).symm ▸ active
  have projectedActive : targetFace.holds (next.baseOver.apply (comparison.base.value.apply base)) :=
    (comparison.base.over base).symm ▸ (comparison.face _).mp baseActive
  have finalActive : targetFace.holds (next.baseOver.apply nextBaseValue) :=
    (approximation_at nextBase original allowed).symm ▸ after
  exact (extensionPreserves base extent baseActive projectedActive admissible initial).trans
    (Prod.ext
      (nextExtension.piece_congr baseEq extentEq boundaryEq projectedActive finalActive admissible admitted)
      (nextExtension.path_congr baseEq extentEq boundaryEq projectedActive finalActive admissible admitted))

include basePreserves partPreserves extensionPreserves in
private theorem endpoint_map (box : Box first.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : (upperExtent box).holds sub)
    (after : (upperExtent (comparison.mappedBox box)).holds sub) :
    let left := (firstPreservation (firstBase := firstBase) (firstPart := firstPart) allowZero allowOne).extendGlue
      firstTest firstAdmissible firstExtension
    let right := (nextPreservation (nextBase := nextBase) (nextPart := nextPart) allowZero allowOne).extendGlue
      nextTest nextAdmissible nextExtension
    (comparison.part.value.apply ((left.choose box allowed).piece.value sub active),
      comparison.base.value.apply ((left.choose box allowed).path.value sub active)) =
    ((right.choose (comparison.mappedBox box) allowed).piece.value sub after,
      (right.choose (comparison.mappedBox box) allowed).path.value sub after) := by
  have firstActive : sourceFace.holds (box.pull sub).upper := by
    change sourceFace.holds (source.restrict (source.restrict box.parameter sub.lift) (CubeSub.close true))
    rw [← Box.end_restrict]
    exact active
  have mappedActive : targetFace.holds ((comparison.mappedBox box).pull sub).upper := by
    change targetFace.holds
      (target.restrict (target.restrict (comparison.mappedBox box).parameter sub.lift) (CubeSub.close true))
    rw [← Box.end_restrict]
    exact after
  have maps := comparison.familyMap.mapBox_pull box sub
  have moved : targetFace.holds (comparison.mappedBox (box.pull sub)).upper :=
    (congrArg Box.upper maps) ▸ mappedActive
  refine (comparison.extendHere_map basePreserves partPreserves allowZero allowOne firstTest nextTest
    firstAdmissible nextAdmissible firstExtension nextExtension extensionPreserves
    (box.pull sub) (cof.pull allowed sub) firstActive moved).trans ?_
  let preservation := nextPreservation (nextBase := nextBase) (nextPart := nextPart) allowZero allowOne
  exact Prod.ext
    (preservation.extendHere_piece_congr nextTest nextAdmissible nextExtension maps.symm _ _ moved mappedActive)
    (preservation.extendHere_path_congr nextTest nextAdmissible nextExtension maps.symm _ _ moved mappedActive)

include basePreserves partPreserves extensionPreserves in
theorem constructedGlue_preserves :
    comparison.familyMap.Preserves
      (((firstPreservation (firstBase := firstBase) (firstPart := firstPart) allowZero allowOne).extendGlue
        firstTest firstAdmissible firstExtension).glueKan firstTest)
      (((nextPreservation (nextBase := nextBase) (nextPart := nextPart) allowZero allowOne).extendGlue
        nextTest nextAdmissible nextExtension).glueKan nextTest) :=
  comparison.glueKan_preserves_of_endpoint basePreserves firstTest nextTest _ _
    (comparison.endpoint_map basePreserves partPreserves allowZero allowOne firstTest nextTest
      firstAdmissible nextAdmissible firstExtension nextExtension extensionPreserves)


end Components


/-- Exact naturality of the chosen CCHM Glue composition under a strict
    relative comparison of the input families and their fibre extensions. -/
theorem cchmGlueKan_preserves
    (firstBase : Kan Cofibrations.original first.baseOver) (nextBase : Kan Cofibrations.original next.baseOver)
    (firstPart : Kan Cofibrations.original first.partFaceOver) (nextPart : Kan Cofibrations.original next.partFaceOver)
    (basePreserves : comparison.base.Preserves firstBase nextBase)
    (partPreserves : comparison.partAlongFace.Preserves firstPart nextPart)
    (firstTest : sourceFace.Test) (nextTest : targetFace.Test)
    (firstPresented : ∀ {d} (parameter : source.At d),
      ∃ guard : Dimension d, Extent.atParameter sourceFace parameter = Extent.formula guard)
    (nextPresented : ∀ {d} (parameter : target.At d),
      ∃ guard : Dimension d, Extent.atParameter targetFace parameter = Extent.formula guard)
    (firstExtension : FibreExtension (data := first) (cof := Cofibrations.original))
    (nextExtension : FibreExtension (data := next) (cof := Cofibrations.original))
    (extensionPreserves : comparison.PreservesFibreExtension firstExtension nextExtension) :
    comparison.familyMap.Preserves
      (first.cchmGlueKan firstBase firstPart firstTest firstPresented firstExtension)
      (next.cchmGlueKan nextBase nextPart nextTest nextPresented nextExtension) :=
  comparison.constructedGlue_preserves basePreserves partPreserves (fun _ => ⟨.literal 0 false, rfl⟩)
    (fun _ => ⟨.literal 0 true, rfl⟩) firstTest nextTest
    (original_fibre_admissibility firstPresented) (original_fibre_admissibility nextPresented)
    firstExtension nextExtension extensionPreserves


end NatCubical.Glue.Sections.Data.GlueComparison
