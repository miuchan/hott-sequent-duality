import CubicalKanBaseChange
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {old : Presheaf.{u}} {new : Presheaf.{w}} {face : Face old} {data : Data.{u,v} old face}
variable (change : Map new old)
variable (box : Box (data.pull change).contextMap d)

abbrev originalBox := (data.glueFamilyMap change).mapBox box

theorem wholeExtent_baseChange :
    wholeExtent (originalBox change box) = wholeExtent box := by
  apply Extent.ext_holds
  intro e sub
  change face.holds (old.restrict (change.apply box.parameter) sub.lift) ↔
    face.holds (change.apply (new.restrict box.parameter sub.lift))
  rw [change.natural]

theorem upperExtent_baseChange :
    upperExtent (originalBox change box) = upperExtent box := by
  apply Extent.ext_holds
  intro e sub
  change face.holds (old.restrict (originalBox change box).upper sub) ↔
    face.holds (change.apply (new.restrict box.upper sub))
  rw [← (data.glueFamilyMap change).mapBox_upper box, change.natural]

theorem unglueBox_baseChange :
    (data.baseFamilyMap change).mapBox (unglueBox box) = unglueBox (originalBox change box) := by
  apply Box.ext_components (left := (data.baseFamilyMap change).mapBox (unglueBox box))
    (right := unglueBox (originalBox change box)) rfl rfl rfl
  intros
  rfl

theorem projectPart_baseChange (whole : (face.pull change).holds box.parameter) :
    (data.partFamilyMap change).mapBox (projectPart box whole) =
      projectPart (originalBox change box) whole := by
  apply Box.ext_components (left := (data.partFamilyMap change).mapBox (projectPart box whole))
    (right := projectPart (originalBox change box) whole) rfl rfl rfl
  intros
  rfl

theorem exteriorUpper_baseChange (sub : CubeSub d e) (outer : box.extent.holds sub) :
    (data.glueFamilyMap change).value.apply (exteriorUpper box sub outer) =
      exteriorUpper (originalBox change box) sub outer :=
  ((data.glueFamilyMap change).value.natural (box.side.value sub outer) (CubeSub.close true)).symm

private theorem exposed_equal {left right : data.glued.At e} (same : left = right)
    (leftActive : face.holds left.1) (rightActive : face.holds right.1) :
    (left.2.openAt leftActive).val = (right.2.openAt rightActive).val := by
  cases same
  rfl

theorem exteriorPiece_baseChange (sub : CubeSub d e) (outer : box.extent.holds sub)
    (newInner : (upperExtent box).holds sub) (oldInner : (upperExtent (originalBox change box)).holds sub) :
    (exteriorPiece box sub outer newInner).val.2 =
      exteriorPiece (originalBox change box) sub outer oldInner := by
  have opened : face.holds (change.apply (exteriorUpper box sub outer).1) :=
    congrArg change.apply (exteriorUpper_at box sub outer).symm ▸ newInner
  have oldOpened : face.holds (exteriorUpper (originalBox change box) sub outer).1 :=
    (exteriorUpper_at (originalBox change box) sub outer).symm ▸ oldInner
  exact exposed_equal (exteriorUpper_baseChange change box sub outer) opened oldOpened

theorem exteriorWall_baseChange (sub : CubeSub d e) (outer : box.extent.holds sub) :
    ((exteriorWall box).value sub outer).val.2 = (exteriorWall (originalBox change box)).value sub outer := by
  exact congrArg (fun value : data.glued.At e => data.Base.restrict value.2.base CubeSub.weaken)
    (exteriorUpper_baseChange change box sub outer)

variable {cof : Cofibrations}
variable (baseKan : Kan cof data.baseOver) (partKan : Kan cof data.partFaceOver)

abbrev baseKanChange : Kan cof (data.pull change).baseOver := baseKan.baseChange change
abbrev partKanChange : Kan cof (data.pull change).partFaceOver := (data.partLift change).liftKan partKan

theorem approximation_baseChange (allowed : cof.allows box.extent) :
    (approximation (baseKanChange change baseKan) box allowed).val.2 =
      approximation baseKan (originalBox change box) allowed :=
  ((data.baseOver.pullbackLift change).liftKan_preserves baseKan (unglueBox box) allowed).trans
    (baseKan.compose_equal (unglueBox_baseChange change box) _ _)

theorem projectPart_pull_map (sub : CubeSub d e) (newWhole : (wholeExtent box).holds sub)
    (oldWhole : (wholeExtent (originalBox change box)).holds sub) :
    (data.partFamilyMap change).mapBox (projectPart (box.pull sub) newWhole) =
      projectPart ((originalBox change box).pull sub) oldWhole := by
  have mapped := (data.glueFamilyMap change).mapBox_pull box sub
  have moved : face.holds (originalBox change (box.pull sub)).parameter := newWhole
  have projectEq {left right : Box data.contextMap e} (same : left = right)
      (leftOpen : face.holds left.parameter) (rightOpen : face.holds right.parameter) :
      projectPart left leftOpen = projectPart right rightOpen := by
    subst right
    rfl
  exact (projectPart_baseChange change (box.pull sub) newWhole).trans (projectEq mapped.symm moved oldWhole)

theorem wholeComposite_baseChange (allowed : cof.allows box.extent) (sub : CubeSub d e)
    (newWhole : (wholeExtent box).holds sub) (oldWhole : (wholeExtent (originalBox change box)).holds sub) :
    ((wholeComposite box allowed (partKanChange change partKan)).value sub newWhole).val.2 =
      (wholeComposite (originalBox change box) allowed partKan).value sub oldWhole :=
  ((data.partLift change).liftKan_preserves partKan (projectPart (box.pull sub) newWhole)
    (cof.pull allowed sub)).trans (partKan.compose_equal (projectPart_pull_map change box sub newWhole oldWhole) _ _)

variable (allowZero : ∀ d, cof.allows (Extent.newest d false))
variable (allowOne : ∀ d, cof.allows (Extent.newest d true))

theorem preserveAt_baseChange (allowed : cof.allows box.extent) (whole : (face.pull change).holds box.parameter) :
    (preserveAt (baseKanChange change baseKan) ((partKanChange change partKan).deriveFilling allowZero)
      allowOne box allowed whole).val.2 =
    preserveAt baseKan (partKan.deriveFilling allowZero) allowOne (originalBox change box) allowed whole := by
  let image := filledImage ((partKanChange change partKan).deriveFilling allowZero) box allowed whole
  have comp := FamilyMap.Preserves.preservation (data.baseFamilyMap change)
    ((data.baseOver.pullbackLift change).liftKan_preserves baseKan) allowOne _ allowed image
  refine comp.trans ?_
  apply FillingImage.preservation_equal (boxes := unglueBox_baseChange change box)
    (nextAllowed := allowed)
  change data.forward.apply (((partKanChange change partKan).deriveFilling allowZero).fill
      (projectPart box whole) allowed).val.2 =
    data.forward.apply ((partKan.deriveFilling allowZero).fill (projectPart (originalBox change box) whole) allowed)
  exact congrArg data.forward.apply
    ((FamilyMap.Preserves.filling (data.partFamilyMap change) ((data.partLift change).liftKan_preserves partKan)
      allowZero (projectPart box whole) allowed).trans
      ((partKan.deriveFilling allowZero).fill_equal (projectPart_baseChange change box whole) _ _))

theorem wholePreservation_baseChange (allowed : cof.allows box.extent) (sub : CubeSub d e)
    (newWhole : (wholeExtent box).holds sub) (oldWhole : (wholeExtent (originalBox change box)).holds sub) :
    ((wholePreservation (baseKanChange change baseKan) ((partKanChange change partKan).deriveFilling allowZero)
      allowOne box allowed).value sub newWhole).val.2 =
    (wholePreservation baseKan (partKan.deriveFilling allowZero) allowOne (originalBox change box) allowed).value sub oldWhole := by
  refine (preserveAt_baseChange change (box.pull sub) baseKan partKan allowZero allowOne (cof.pull allowed sub)
    newWhole).trans ?_
  exact preserveAt_equal baseKan (partKan.deriveFilling allowZero) allowOne _ _
    ((data.glueFamilyMap change).mapBox_pull box sub).symm _ newWhole oldWhole

theorem fibreBoundaryExtent_baseChange :
    fibreBoundaryExtent (originalBox change box) = fibreBoundaryExtent box := by
  change (wholeExtent (originalBox change box)).union ((upperExtent (originalBox change box)).intersection box.extent) =
    (wholeExtent box).union ((upperExtent box).intersection box.extent)
  rw [wholeExtent_baseChange, upperExtent_baseChange]

variable (test : face.Test)

private abbrev oldPreservation : UniformPreservation baseKan partKan :=
  derivePreservation baseKan (partKan.deriveFilling allowZero) allowOne

private abbrev newPreservation : UniformPreservation (baseKanChange change baseKan) (partKanChange change partKan) :=
  derivePreservation (baseKanChange change baseKan) ((partKanChange change partKan).deriveFilling allowZero) allowOne

theorem fibreBoundary_baseChange (allowed : cof.allows box.extent) :
    HEq ((glueFibreBoundary (baseKanChange change baseKan) (partKanChange change partKan) box allowed
      (Face.Test.baseChange face change test) (newPreservation change baseKan partKan allowZero allowOne)).forgetChange change)
      (glueFibreBoundary baseKan partKan (originalBox change box) allowed test
        (oldPreservation baseKan partKan allowZero allowOne)) := by
  let newTest := Face.Test.baseChange face change test
  let newPres := newPreservation change baseKan partKan allowZero allowOne
  let oldPres := oldPreservation baseKan partKan allowZero allowOne
  let newBoundary := glueFibreBoundary (baseKanChange change baseKan) (partKanChange change partKan) box allowed newTest newPres
  let oldBoundary := glueFibreBoundary baseKan partKan (originalBox change box) allowed test oldPres
  apply FibreBoundary.heq_fields (left := newBoundary.forgetChange change) (right := oldBoundary)
    (approximation_baseChange change box baseKan allowed) (fibreBoundaryExtent_baseChange change box).symm
  · intro e sub before after
    change (newBoundary.piece.value sub before).val.2 = oldBoundary.piece.value sub after
    rcases before with whole | exterior
    · have moved : (wholeExtent (originalBox change box)).holds sub := by
        rw [wholeExtent_baseChange]
        exact whole
      exact (congrArg (fun value => value.val.2) (glueFibreBoundary_whole_piece _ _ _ _ newTest newPres sub whole)).trans
        ((wholeComposite_baseChange change box partKan allowed sub whole moved).trans
          (glueFibreBoundary_whole_piece _ _ _ _ test oldPres sub moved).symm)
    · have moved : (upperExtent (originalBox change box)).holds sub := by
        rw [upperExtent_baseChange]
        exact exterior.1
      exact (congrArg (fun value => value.val.2)
        (glueFibreBoundary_exterior_piece _ _ _ _ newTest newPres sub exterior.1 exterior.2)).trans
        ((exteriorPiece_baseChange change box sub exterior.2 exterior.1 moved).trans
          (glueFibreBoundary_exterior_piece _ _ _ _ test oldPres sub moved exterior.2).symm)
  · intro e sub before after
    change (newBoundary.path.value sub before).val.2 = oldBoundary.path.value sub after
    rcases before with whole | exterior
    · have moved : (wholeExtent (originalBox change box)).holds sub := by
        rw [wholeExtent_baseChange]
        exact whole
      exact (congrArg (fun value => value.val.2) (glueFibreBoundary_whole_path _ _ _ _ newTest newPres sub whole)).trans
        ((wholePreservation_baseChange change box baseKan partKan allowZero allowOne allowed sub whole moved).trans
          (glueFibreBoundary_whole_path _ _ _ _ test oldPres sub moved).symm)
    · have moved : (upperExtent (originalBox change box)).holds sub := by
        rw [upperExtent_baseChange]
        exact exterior.1
      exact (congrArg (fun value => value.val.2)
        (glueFibreBoundary_exterior_path _ _ _ _ newTest newPres sub exterior.1 exterior.2)).trans
        ((exteriorWall_baseChange change box sub exterior.2).trans
          (glueFibreBoundary_exterior_path _ _ _ _ test oldPres sub moved exterior.2).symm)

variable (admissible : FibreAdmissibility (data := data) (cof := cof))
variable (newAdmissible : FibreAdmissibility (data := data.pull change) (cof := cof))
variable (extension : FibreExtension (data := data) (cof := cof))

private abbrev oldExtended :=
  (oldPreservation baseKan partKan allowZero allowOne).extendGlue test admissible extension

private abbrev newExtended :=
  (newPreservation change baseKan partKan allowZero allowOne).extendGlue (Face.Test.baseChange face change test)
    newAdmissible (extension.pullChange change)

private theorem extendHere_baseChange (allowed : cof.allows box.extent)
    (newActive : (face.pull change).holds box.upper) (oldActive : face.holds (originalBox change box).upper) :
    let first := (newPreservation change baseKan partKan allowZero allowOne).extendHere box allowed
      (Face.Test.baseChange face change test) newAdmissible (extension.pullChange change) newActive
    let next := (oldPreservation baseKan partKan allowZero allowOne).extendHere (originalBox change box) allowed
      test admissible extension oldActive
    (first.piece.val.2, first.path.val.2) = (next.piece, next.path) := by
  let base := approximation (baseKanChange change baseKan) box allowed
  let nextBase := approximation baseKan (originalBox change box) allowed
  let extent := fibreBoundaryExtent box
  let nextExtent := fibreBoundaryExtent (originalBox change box)
  let legal := newAdmissible.boundaryAllowed box allowed
  let nextLegal := admissible.boundaryAllowed (originalBox change box) allowed
  let boundary := glueFibreBoundary (baseKanChange change baseKan) (partKanChange change partKan) box allowed
    (Face.Test.baseChange face change test) (newPreservation change baseKan partKan allowZero allowOne)
  let nextBoundary := glueFibreBoundary baseKan partKan (originalBox change box) allowed test
    (oldPreservation baseKan partKan allowZero allowOne)
  have baseEq : base.val.2 = nextBase := approximation_baseChange change box baseKan allowed
  have extentEq : extent = nextExtent := (fibreBoundaryExtent_baseChange change box).symm
  have boundaryEq : HEq (boundary.forgetChange change) nextBoundary :=
    fibreBoundary_baseChange change box baseKan partKan allowZero allowOne test allowed
  have pulledActive : (face.pull change).holds ((data.pull change).baseOver.apply base) :=
    (approximation_at (baseKanChange change baseKan) box allowed).symm ▸ newActive
  have nextActive : face.holds (data.baseOver.apply nextBase) :=
    (approximation_at baseKan (originalBox change box) allowed).symm ▸ oldActive
  have baseActive : face.holds (data.baseOver.apply base.val.2) :=
    (congrArg data.baseOver.apply baseEq).symm ▸ nextActive
  apply Prod.ext
  · exact (extension.pullChange_piece change base extent pulledActive baseActive legal boundary).trans
      (extension.piece_congr baseEq extentEq boundaryEq baseActive nextActive legal nextLegal)
  · exact (extension.pullChange_path change base extent pulledActive baseActive legal boundary).trans
      (extension.path_congr baseEq extentEq boundaryEq baseActive nextActive legal nextLegal)

theorem endpoint_baseChange (allowed : cof.allows box.extent) (sub : CubeSub d e)
    (newActive : (upperExtent box).holds sub) (oldActive : (upperExtent (originalBox change box)).holds sub) :
    let first := (newExtended change baseKan partKan allowZero allowOne test newAdmissible extension).choose box allowed
    let next := (oldExtended baseKan partKan allowZero allowOne test admissible extension).choose
      (originalBox change box) allowed
    ((first.piece.value sub newActive).val.2, (first.path.value sub newActive).val.2) =
      (next.piece.value sub oldActive, next.path.value sub oldActive) := by
  have activeNew : (face.pull change).holds (box.pull sub).upper := by
    change (face.pull change).holds (new.restrict (new.restrict box.parameter sub.lift) (CubeSub.close true))
    exact Box.end_restrict box.parameter sub true ▸ newActive
  have activeOld : face.holds ((originalBox change box).pull sub).upper := by
    change face.holds (old.restrict (old.restrict (originalBox change box).parameter sub.lift) (CubeSub.close true))
    exact Box.end_restrict (originalBox change box).parameter sub true ▸ oldActive
  have maps := (data.glueFamilyMap change).mapBox_pull box sub
  have moved : face.holds (originalBox change (box.pull sub)).upper :=
    (congrArg Box.upper maps) ▸ activeOld
  refine (extendHere_baseChange change (box.pull sub) baseKan partKan allowZero allowOne test
    admissible newAdmissible extension (cof.pull allowed sub) activeNew moved).trans ?_
  let pres := oldPreservation baseKan partKan allowZero allowOne
  exact Prod.ext
    (pres.extendHere_piece_congr test admissible extension maps.symm _ _ moved activeOld)
    (pres.extendHere_path_congr test admissible extension maps.symm _ _ moved activeOld)

theorem correctedBox_baseChange (allowed : cof.allows box.extent) :
    let first := (newExtended change baseKan partKan allowZero allowOne test newAdmissible extension).choose box allowed
    let next := (oldExtended baseKan partKan allowZero allowOne test admissible extension).choose
      (originalBox change box) allowed
    (data.baseFamilyMap change).mapBox (first.correctedBox (Face.Test.baseChange face change test)) =
      next.correctedBox test := by
  let newTest := Face.Test.baseChange face change test
  let first := (newExtended change baseKan partKan allowZero allowOne test newAdmissible extension).choose box allowed
  let next := (oldExtended baseKan partKan allowZero allowOne test admissible extension).choose
    (originalBox change box) allowed
  apply Box.ext_components
    (left := (data.baseFamilyMap change).mapBox (first.correctedBox newTest))
    (right := next.correctedBox test)
  · exact (change.natural box.upper CubeSub.weaken).symm.trans
      (congrArg (fun x => old.restrict x CubeSub.weaken) ((data.glueFamilyMap change).mapBox_upper box))
  · exact congrArg (fun extent => extent.union box.extent) (upperExtent_baseChange change box).symm
  · exact approximation_baseChange change box baseKan allowed
  · intro e sub before after
    change ((first.correctionWall newTest).value sub before).val.2 = (next.correctionWall test).value sub after
    rcases before with inner | outer
    · have moved : (upperExtent (originalBox change box)).holds sub := by
        rw [upperExtent_baseChange]
        exact inner
      exact (congrArg (fun item => item.val.2) (first.correctionWall_inner newTest sub inner)).trans
        ((congrArg Prod.snd (endpoint_baseChange change box baseKan partKan allowZero allowOne test
          admissible newAdmissible extension allowed sub inner moved)).trans
          (next.correctionWall_inner test sub moved).symm)
    · exact (congrArg (fun item => item.val.2) (first.correctionWall_exterior newTest sub outer)).trans
        ((exteriorWall_baseChange change box sub outer).trans (next.correctionWall_exterior test sub outer).symm)

theorem constructedGlue_preserves :
    (data.glueFamilyMap change).Preserves
      ((newExtended change baseKan partKan allowZero allowOne test newAdmissible extension).glueKan
        (Face.Test.baseChange face change test))
      ((oldExtended baseKan partKan allowZero allowOne test admissible extension).glueKan test) := by
  intro d box allowed
  let newTest := Face.Test.baseChange face change test
  let first := (newExtended change baseKan partKan allowZero allowOne test newAdmissible extension).choose box allowed
  let next := (oldExtended baseKan partKan allowZero allowOne test admissible extension).choose
    (originalBox change box) allowed
  let upperSource := newAdmissible.upperAllowed box allowed
  let upperTarget := admissible.upperAllowed (originalBox change box) allowed
  change (⟨change.apply box.upper, data.forgetPullValue change (first.resultValue newTest upperSource)⟩ :
    data.glued.At d) = ⟨(originalBox change box).upper, next.resultValue test upperTarget⟩
  have parameter := (data.glueFamilyMap change).mapBox_upper box
  apply Sigma.ext parameter
  apply Value.heq_components parameter
  · exact ((data.baseOver.pullbackLift change).liftKan_preserves baseKan (first.correctedBox newTest)
      (cof.union upperSource allowed)).trans
      (baseKan.compose_equal (correctedBox_baseChange change box baseKan partKan allowZero allowOne test
        admissible newAdmissible extension allowed) _ (cof.union upperTarget allowed))
  · intro e sub left right
    have visible : (upperExtent box).holds sub := by
      change face.holds (change.apply (new.restrict box.upper sub))
      rw [← change.natural]
      exact left
    exact congrArg Prod.fst (endpoint_baseChange change box baseKan partKan allowZero allowOne test
      admissible newAdmissible extension allowed sub visible right)

end Data

namespace Data

variable {old : Presheaf.{u}} {new : Presheaf.{w}} {face : Face old} {data : Data.{u,v} old face}
variable (change : Map new old)
variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
variable (test : face.Test)
variable (presented : ∀ {d} (parameter : old.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)
variable (extension : FibreExtension (data := data) (cof := Cofibrations.original))

include presented in
theorem presented_baseChange {d : Nat} (parameter : new.At d) :
    ∃ guard : Dimension d, Extent.atParameter (face.pull change) parameter = Extent.formula guard := by
  obtain ⟨guard, holds⟩ := presented (change.apply parameter)
  refine ⟨guard, ?_⟩
  apply Extent.ext_holds
  intro e sub
  have comparison : face.holds (change.apply (new.restrict parameter sub)) ↔
      (Extent.atParameter face (change.apply parameter)).holds sub := by
    change face.holds (change.apply (new.restrict parameter sub)) ↔ face.holds (old.restrict (change.apply parameter) sub)
    rw [change.natural]
  exact comparison.trans (by rw [holds])

/-- CCHM Glue composition commutes with arbitrary changes of the parameter
    presheaf under the canonical comparison of the glued carriers. -/
theorem cchmGlueKan_baseChange :
    (data.glueFamilyMap change).Preserves
      (cchmGlueKan (baseKanChange change baseKan) (partKanChange change partKan)
        (Face.Test.baseChange face change test) (presented_baseChange change presented) (extension.pullChange change))
      (cchmGlueKan baseKan partKan test presented extension) :=
  constructedGlue_preserves change baseKan partKan (fun _ => ⟨.literal 0 false, rfl⟩)
    (fun _ => ⟨.literal 0 true, rfl⟩) test (original_fibre_admissibility presented)
    (original_fibre_admissibility (presented_baseChange change presented)) extension

theorem cchmGlueKan_baseChange_eq :
    cchmGlueKan (baseKanChange change baseKan) (partKanChange change partKan)
      (Face.Test.baseChange face change test) (presented_baseChange change presented) (extension.pullChange change) =
    (data.glueFamilyLift change).liftKan (cchmGlueKan baseKan partKan test presented extension) :=
  (data.glueFamilyLift change).liftKan_unique _ _ (cchmGlueKan_baseChange change baseKan partKan test presented extension)

def decodedFamilyMap :
    FamilyMap ((data.pull change).decodedContextMap (Face.Test.baseChange face change test))
      (data.decodedContextMap test) change where
  value :=
    { apply := fun value => (data.decode test).apply ((data.glueFamilyMap change).value.apply
        (((data.pull change).encode (Face.Test.baseChange face change test)).apply value))
      natural := by
        intro d e value sub
        let encode := (data.pull change).encode (Face.Test.baseChange face change test)
        let decode := data.decode test
        let project := (data.glueFamilyMap change).value
        exact (decode.natural (project.apply (encode.apply value)) sub).trans
          (congrArg decode.apply ((project.natural (encode.apply value) sub).trans
            (congrArg project.apply (encode.natural value sub)))) }
  over _ := rfl

theorem decodedMapBox_encode (box : Box ((data.pull change).decodedContextMap (Face.Test.baseChange face change test)) d) :
    (data.glueFamilyMap change).mapBox (box.map ((data.pull change).encode (Face.Test.baseChange face change test))
      (fun _ => rfl)) =
      ((decodedFamilyMap change test).mapBox box).map (data.encode test) (fun _ => rfl) := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact (data.restoreAt_decodeAt test _).symm
  · intro e sub active after
    exact (data.restoreAt_decodeAt test _).symm

/-- The same equation holds after full-face readback, on both presentations
    of values. The comparison retains the full compatible partial section. -/
theorem cchmDecodedGlueKan_baseChange :
    (decodedFamilyMap change test).Preserves
      (cchmDecodedGlueKan (baseKanChange change baseKan) (partKanChange change partKan)
        (Face.Test.baseChange face change test) (presented_baseChange change presented) (extension.pullChange change))
      (cchmDecodedGlueKan baseKan partKan test presented extension) := by
  intro d box allowed
  let newTest := Face.Test.baseChange face change test
  let newKan := cchmGlueKan (baseKanChange change baseKan) (partKanChange change partKan)
    newTest (presented_baseChange change presented) (extension.pullChange change)
  let original := cchmGlueKan baseKan partKan test presented extension
  let encodedBox : Box (data.pull change).contextMap d :=
    box.map ((data.pull change).encode newTest) (fun _ => rfl)
  let newValue := newKan.compose encodedBox allowed
  let oldBox : Box data.contextMap d := ((decodedFamilyMap change test).mapBox box).map (data.encode test) (fun _ => rfl)
  change data.decodeAt test ((data.glueFamilyMap change).value.apply
    ((data.pull change).restoreAt newTest ((data.pull change).decodeAt newTest newValue))) =
    data.decodeAt test (original.compose oldBox allowed)
  rw [(data.pull change).restoreAt_decodeAt]
  apply congrArg (data.decodeAt test)
  exact (cchmGlueKan_baseChange change baseKan partKan test presented extension encodedBox allowed).trans
    (original.compose_equal (decodedMapBox_encode change test box) _ _)

end Data

end NatCubical.Glue.Sections
