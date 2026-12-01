import CubicalRecipeJudgement
import CubicalScheduledGlueRussell
import CubicalRelativeFibreFace
import CubicalFibrantIsoEquivalence

namespace NatCubical.Glue.Sections.CheckedGlueComposition

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)

variable {source target : Language} {coded : CodedMap source target}
  {context : Presheaf.{0}} {face : Face context} {data : Data.{0,0} context face}
  {parameter : Map target.family context}

/-- Interpret a finite code as an actual retained Glue member, including
the compatible partial section, over the interpreted parameter. -/
abbrev Interpretation (coded : CodedMap source target) (data : Data.{0,0} context face)
    (parameter : Map target.family context) :=
  FamilyMap coded.map data.contextMap parameter

variable (model : Interpretation coded data parameter)
  {raw : RawBox source target d} (checked : RawBox.Checked coded raw)

abbrev interpretedBox : Box data.contextMap d := model.mapBox checked.box

theorem interpretedBox_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    interpretedBox model pulled = (interpretedBox model checked).pull sub :=
  (congrArg model.mapBox (checked.reindex_box sub pulled)).trans (model.mapBox_pull checked.box sub).symm

/-- Read the certified cap and entire side before installing their actual
Glue interpretations in the shared composition graphs. -/
def fields : ScheduledKanBox.Fields (interpretedBox model checked) where
  cap := checked.cap.compile.map fun cap => ⟨model.value.apply cap.val, congrArg model.value.apply cap.property⟩
  side := checked.sides.compile.map fun side =>
    ⟨side.val.map model.value, congrArg (fun wall => wall.map model.value) side.property⟩

variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
  (test : face.Test)
  (presented : ∀ {d} (parameter : context.At d), ∃ guard : Dimension d,
    Extent.atParameter face parameter = Extent.formula guard)
  (extension : Data.FibreExtension (data := data) (cof := Cofibrations.original))

abbrev chosenKan := Data.cchmGlueKan baseKan partKan test presented extension

abbrev selected : data.glued.At d :=
  (chosenKan baseKan partKan test presented extension).compose (interpretedBox model checked) checked.allowed

/-- Retain the actual upper parameter and the composed base and partial
members. The schedule uses the supplied, chosen relative extension. -/
def compile : ReadyCuts.Rooted (ScheduledKanBox.UpperMember (interpretedBox model checked)) :=
  ScheduledGlue.compile baseKan partKan test presented extension
    (interpretedBox model checked) checked.allowed (fields model checked)

theorem compile_canonical :
    (compile model checked baseKan partKan test presented extension).canonical =
      ScheduledKanBox.chosen (chosenKan baseKan partKan test presented extension)
        (interpretedBox model checked) checked.allowed :=
  ScheduledGlue.compile_canonical baseKan partKan test presented extension
    (interpretedBox model checked) checked.allowed (fields model checked)

theorem compile_terminal
    {state : ReadyCuts.State (compile model checked baseKan partKan test presented extension).program}
    (reached : ReadyCuts.Reaches
      (ReadyCuts.initial (compile model checked baseKan partKan test presented extension).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile model checked baseKan partKan test presented extension
    (state.values graph.root).map (cast graph.resultType) =
      some (ScheduledKanBox.chosen (chosenKan baseKan partKan test presented extension)
        (interpretedBox model checked) checked.allowed) :=
  ((compile model checked baseKan partKan test presented extension).terminal_value reached terminal).trans
    (congrArg some (compile_canonical model checked baseKan partKan test presented extension))

theorem selected_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    data.glued.restrict (selected model checked baseKan partKan test presented extension) sub =
      selected model pulled baseKan partKan test presented extension :=
  ((chosenKan baseKan partKan test presented extension).natural (interpretedBox model checked) checked.allowed sub).trans
    ((chosenKan baseKan partKan test presented extension).compose_equal
      (interpretedBox_reindex model checked sub pulled).symm _ _)

theorem upper_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    context.restrict (interpretedBox model checked).upper sub = (interpretedBox model pulled).upper :=
  (Box.end_restrict (interpretedBox model checked).parameter sub true).trans
    (congrArg Box.upper (interpretedBox_reindex model checked sub pulled).symm)

theorem compile_indexed_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (⟨data.glued.restrict (compile model checked baseKan partKan test presented extension).canonical.val sub,
      (data.contextMap.natural _ sub).symm.trans
        ((congrArg (fun index => context.restrict index sub)
          (compile model checked baseKan partKan test presented extension).canonical.property).trans
          (upper_reindex model checked sub pulled))⟩ : ScheduledKanBox.UpperMember (interpretedBox model pulled)) =
      (compile model pulled baseKan partKan test presented extension).canonical := by
  apply Subtype.ext
  rw [compile_canonical model checked, compile_canonical model pulled]
  exact selected_reindex model checked baseKan partKan test presented extension sub pulled

def writtenUpper (row : Row source d) (sub : CubeSub d e) : data.glued.At e :=
  data.glued.restrict (data.glued.restrict (model.value.apply (source.denote row.line)) sub.lift)
    (CubeSub.close true)

theorem selected_onRow (row : Row source d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    data.glued.restrict (selected model checked baseKan partKan test presented extension) sub =
      writtenUpper model row sub := by
  have present : (interpretedBox model checked).extent.holds sub :=
    (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  have upper := (chosenKan baseKan partKan test presented extension).onSide
    (interpretedBox model checked) checked.allowed sub present
  change _ = data.glued.restrict (model.value.apply (checked.box.side.value sub present)) (CubeSub.close true) at upper
  rw [checked.row_exact sub present row listed active] at upper
  exact upper.trans (congrArg (fun member => data.glued.restrict member (CubeSub.close true))
    (model.value.natural (source.denote row.line) sub.lift).symm)

theorem selected_onWhole (sub : CubeSub d e)
    (active : (Data.wholeExtent (interpretedBox model checked)).holds sub) :
    (((data.glued.restrict (selected model checked baseKan partKan test presented extension) sub).2).openAt
      (Data.whole_to_upper (interpretedBox model checked) sub active)).val =
      (Data.wholeComposite (interpretedBox model checked) checked.allowed partKan).value sub active :=
  Data.cchmGlueKan_on_whole baseKan partKan test presented extension
    (interpretedBox model checked) checked.allowed sub active

private theorem pull_identity (box : Box data.contextMap d) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change context.restrict box.parameter CubeSub.identity.lift = box.parameter
    rw [cube_lift_identity, context.identity]
  · apply Extent.ext_holds
    intro e sub
    change box.extent.holds (CubeSub.identity.thenDo sub) ↔ box.extent.holds sub
    rw [cube_left_identity]
  · exact data.glued.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

/-- Opening the result at an exposed upper parameter returns the partial
value of the actual relative fibre-extension graph. -/
theorem selected_openAt_fibrePoint (active : face.holds (interpretedBox model checked).upper) :
    ((selected model checked baseKan partKan test presented extension).2.openAt active).val =
      (ScheduledGlue.fibrePointGraph baseKan partKan test presented extension
        (interpretedBox model checked) checked.allowed (fields model checked) active).canonical.piece := by
  let preserve := Data.derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  let admits := Data.original_fibre_admissibility (data := data) presented
  refine Eq.trans (b := (preserve.extendHere (interpretedBox model checked)
    checked.allowed test admits extension active).piece) ?_ ?_
  · change (preserve.extendHere ((interpretedBox model checked).pull CubeSub.identity) _
      test admits extension _).piece = _
    exact preserve.extendHere_piece_congr test admits extension (pull_identity (interpretedBox model checked))
      _ _ _ _
  · exact (congrArg Data.FibrePoint.piece (ScheduledGlue.fibrePointGraph_canonical baseKan partKan
      test presented extension (interpretedBox model checked) checked.allowed (fields model checked) active)).symm

theorem selected_onFullExterior (active : (interpretedBox model checked).extent.holds CubeSub.identity) :
    selected model checked baseKan partKan test presented extension =
      ((interpretedBox model checked).side.endpoint true).value CubeSub.identity active :=
  (chosenKan baseKan partKan test presented extension).full
    (interpretedBox model checked) checked.allowed active

abbrev decodedBox : Box (data.decodedContextMap test) d :=
  (interpretedBox model checked).map (data.decode test) (fun _ => rfl)

private theorem decodedBox_restores :
    (decodedBox model checked test).map (data.encode test) (fun _ => rfl) = interpretedBox model checked := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact data.restoreAt_decodeAt test _
  · intro e sub before after
    exact data.restoreAt_decodeAt test _

/-- Schedule the retained composition and decode its result using the
actual exposure test at the selected upper parameter. -/
def compileDecoded : ReadyCuts.Rooted (ScheduledKanBox.UpperMember (decodedBox model checked test)) :=
  (compile model checked baseKan partKan test presented extension).map fun read =>
    ⟨(data.decode test).apply read.val, read.property⟩

theorem compileDecoded_canonical :
    (compileDecoded model checked baseKan partKan test presented extension).canonical =
      ScheduledKanBox.chosen (Data.cchmDecodedGlueKan baseKan partKan test presented extension)
        (decodedBox model checked test) checked.allowed := by
  apply Subtype.ext
  unfold compileDecoded
  rw [ReadyCuts.Rooted.canonical_map, compile_canonical]
  apply congrArg (data.decode test).apply
  exact (chosenKan baseKan partKan test presented extension).compose_equal
    (decodedBox_restores model checked test).symm _ _

theorem compileDecoded_terminal
    {state : ReadyCuts.State (compileDecoded model checked baseKan partKan test presented extension).program}
    (reaches : ReadyCuts.Reaches
      (ReadyCuts.initial (compileDecoded model checked baseKan partKan test presented extension).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileDecoded model checked baseKan partKan test presented extension
    (state.values graph.root).map (cast graph.resultType) =
      some (ScheduledKanBox.chosen (Data.cchmDecodedGlueKan baseKan partKan test presented extension)
        (decodedBox model checked test) checked.allowed) :=
  ((compileDecoded model checked baseKan partKan test presented extension).terminal_value reaches terminal).trans
    (congrArg some (compileDecoded_canonical model checked baseKan partKan test presented extension))

theorem compileDecoded_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (data.decoded test).restrict (compileDecoded model checked baseKan partKan test presented extension).canonical.val sub =
      (compileDecoded model pulled baseKan partKan test presented extension).canonical.val := by
  unfold compileDecoded
  rw [ReadyCuts.Rooted.canonical_map, ReadyCuts.Rooted.canonical_map,
    compile_canonical model checked, compile_canonical model pulled]
  exact ((data.decode test).natural (selected model checked baseKan partKan test presented extension) sub).trans
    (congrArg (data.decode test).apply (selected_reindex model checked baseKan partKan test presented extension sub pulled))

def checkAndCompile (raw : RawBox source target d) :
    Option ((checked : RawBox.Checked coded raw) ×
      ReadyCuts.Rooted (ScheduledKanBox.UpperMember (interpretedBox model checked))) :=
  (raw.checkBox coded).map fun checked => ⟨checked, compile model checked baseKan partKan test presented extension⟩

theorem checkAndCompile_accepted (raw : RawBox source target d) :
    (checkAndCompile model baseKan partKan test presented extension raw).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndCompile, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

def checkAndCompileDecoded (raw : RawBox source target d) :
    Option ((checked : RawBox.Checked coded raw) ×
      ReadyCuts.Rooted (ScheduledKanBox.UpperMember (decodedBox model checked test))) :=
  (raw.checkBox coded).map fun checked => ⟨checked, compileDecoded model checked baseKan partKan test presented extension⟩

theorem checkAndCompileDecoded_accepted (raw : RawBox source target d) :
    (checkAndCompileDecoded model baseKan partKan test presented extension raw).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndCompileDecoded, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

namespace Example

open AnnotatedJudgementCheck (intervalLanguage)

private abbrev parameterLine := representable 1
private abbrev innerFace := representableFace (.literal 0 true : Dimension 1)
private abbrev exposed := representableFaceTest (.literal 0 true : Dimension 1)

private def labelFamily : Displayed.{0,0} parameterLine where
  fibre _ := Bool
  restrict flag _ := flag
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; exact HEq.rfl

private def labelKan : Kan Cofibrations.original labelFamily.projection where
  compose box _ := ⟨box.upper, box.cap.2⟩
  atUpper _ _ := rfl
  natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
  full box _ active := by
    apply Sigma.ext
    · change box.upper = parameterLine.restrict (box.side.value CubeSub.identity active).1 (CubeSub.close true)
      have atLine : (box.side.value CubeSub.identity active).1 = box.parameter := by
        have same := box.sideAt CubeSub.identity active
        change (box.side.value CubeSub.identity active).1 = parameterLine.restrict box.parameter (CubeSub.identity.lift) at same
        rwa [cube_lift_identity, parameterLine.identity] at same
      rw [atLine]
      rfl
    · exact heq_of_eq (congrArg Sigma.snd (box.lower CubeSub.identity active)).symm

private abbrev labels : Fibrant.{0,0} parameterLine := ⟨labelFamily, labelKan⟩

private def flipMap : FamilyMap labelFamily.projection labelFamily.projection (Map.identityMap parameterLine) where
  value := ⟨fun label => ⟨label.1, !label.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def flipIso : FibrantIso labels labels where
  forward := flipMap
  backward := flipMap
  forward_backward value := Sigma.ext rfl (heq_of_eq (Bool.not_not _))
  backward_forward value := Sigma.ext rfl (heq_of_eq (Bool.not_not _))
  forward_preserves := by intro d box allowed; rfl
  backward_preserves := by intro d box allowed; rfl

private abbrev glueData := flipIso.asRelativeEquivalence.restrictedData innerFace
private abbrev chosenExtension := flipIso.asRelativeEquivalence.restrictedExtension innerFace

private def partialKan : Kan Cofibrations.original glueData.partFaceOver :=
  (RelativeEquivalence.partType (source := labels) innerFace).kan

private theorem facePresented {d} (parameter : parameterLine.At d) :
    ∃ guard : Dimension d, Extent.atParameter innerFace parameter = Extent.formula guard := by
  induction parameter using Quot.ind with
  | mk sub =>
    refine ⟨(sub 0), Extent.ext_holds ?_⟩
    intro e next
    rfl

private abbrev labelLanguage : Language where
  family := labelFamily.total
  Code d := Dimension d × Bool
  denote code := ⟨intervalLanguage.denote code.1, code.2⟩
  rename code sub := (code.1.subst sub, code.2)
  rename_denote _ _ := rfl
  equal first next := intervalLanguage.equal first.1 next.1 && (first.2 == next.2)
  equal_iff first next := by
    rw [Bool.and_eq_true, intervalLanguage.equal_iff, beq_iff_eq]
    constructor
    · rintro ⟨param, mark⟩
      exact Sigma.ext param (heq_of_eq mark)
    · intro eq
      exact ⟨congrArg Sigma.fst eq, congrArg Sigma.snd eq⟩
  derivation code := .given (family := labelFamily.total) ⟨intervalLanguage.denote code.1, code.2⟩

private def labelCode : CodedMap labelLanguage intervalLanguage where
  map := labelFamily.projection
  encode code := code.1
  sound _ := rfl

private def glueLabel (label : labelFamily.total.At d) : glueData.Value label.1 where
  base := label
  base_at := rfl
  pieces sub active := ⟨⟨parameterLine.restrict label.1 sub, active⟩, !label.2⟩
  natural sub next active after := by
    apply Sigma.ext
    · exact Subtype.ext (parameterLine.compose label.1 sub next)
    · rfl
  congruent same _ _ := by
    apply Sigma.ext
    · exact Subtype.ext (parameterLine.congruent label.1 same)
    · rfl
  agrees sub _ := Sigma.ext rfl (heq_of_eq (Bool.not_not _))

private def glueInterpretation : Interpretation labelCode glueData (Map.identityMap parameterLine) where
  value := {
    apply := fun label => ⟨label.1, glueLabel label⟩
    natural := by
      intro d e label sub
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Data.Value.ext_components
        · rfl
        · intro f after active
          apply Sigma.ext
          · exact Subtype.ext (parameterLine.compose label.1 sub after).symm
          · rfl
  }
  over _ := rfl

private def timeLine : Dimension 2 := .join (.literal 0 true) (.literal 1 true)

private def proper : RawBox labelLanguage intervalLanguage 1 :=
  ⟨timeLine, (.literal 0 true, true), [⟨.literal 0 false, (timeLine, true)⟩]⟩

private def conflicting : RawBox labelLanguage intervalLanguage 1 :=
  { proper with rows := proper.rows ++ [⟨.literal 0 false, (timeLine, false)⟩] }

private def reflected : CubeSub 1 1 := fun _ => .literal 0 false

#guard (checkAndCompile glueInterpretation labelKan partialKan exposed facePresented chosenExtension proper).isSome
#guard !(checkAndCompile glueInterpretation labelKan partialKan exposed facePresented chosenExtension conflicting).isSome
#guard (checkAndCompileDecoded glueInterpretation labelKan partialKan exposed facePresented chosenExtension
  (proper.reindex reflected)).isSome

private def accepted : RawBox.Checked labelCode proper :=
  RawBox.certify labelCode proper (by decide)

private abbrev box := interpretedBox glueInterpretation accepted
private abbrev result := selected glueInterpretation accepted labelKan partialKan exposed facePresented chosenExtension

theorem exposedUpper : innerFace.holds box.upper := (exposed.exposed_iff _).mp (by decide)

theorem properExterior : ¬ box.extent.holds CubeSub.identity := by
  intro active
  obtain ⟨row, member, full⟩ := (accepted.extent_exact CubeSub.identity).mp active
  simp only [proper, List.mem_singleton] at member
  subst row
  exact Bool.noConfusion ((Extent.formula_holds _ _).mp full)

theorem properWhole : ¬ (Data.wholeExtent box).holds CubeSub.identity := by
  change exposed.exposed (parameterLine.restrict box.parameter CubeSub.identity.lift) ≠ true
  decide

theorem wholeAtOne : (Data.wholeExtent box).holds (CubeSub.close true : CubeSub 1 0) := by
  apply (exposed.exposed_iff _).mp
  decide

theorem selectedNegatedLabels :
    result.2.base.2 = true ∧ (result.2.openAt exposedUpper).val.2 = false := by
  have baseLabel : result.2.base.2 = true := rfl
  refine ⟨baseLabel, ?_⟩
  have lowerView := result.2.agrees CubeSub.identity
    (by rw [parameterLine.identity]; exact exposedUpper)
  have inverted : (!((result.2.openAt exposedUpper).val.2)) = result.2.base.2 :=
    congrArg Sigma.snd lowerView
  rw [baseLabel] at inverted
  cases marked : (result.2.openAt exposedUpper).val.2 with
  | false => rfl
  | true =>
    rw [marked] at inverted
    contradiction

theorem terminalNegatedLabels
    {state : ReadyCuts.State (compile glueInterpretation accepted labelKan partialKan exposed
      facePresented chosenExtension).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial
      (compile glueInterpretation accepted labelKan partialKan exposed facePresented chosenExtension).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compile glueInterpretation accepted labelKan partialKan exposed facePresented chosenExtension
    ∃ value : ScheduledKanBox.UpperMember box,
      (state.values graph.root).map (cast graph.resultType) = some value ∧ value.val.2.base.2 = true ∧
      ∃ active : innerFace.holds value.val.1, (value.val.2.openAt active).val.2 = false := by
  let named : ScheduledKanBox.UpperMember box := ⟨result, rfl⟩
  refine ⟨named, ?_, ?_⟩
  · exact compile_terminal glueInterpretation accepted labelKan partialKan exposed facePresented chosenExtension
      reached terminal
  · exact ⟨selectedNegatedLabels.1, exposedUpper, selectedNegatedLabels.2⟩

end Example

end NatCubical.Glue.Sections.CheckedGlueComposition
