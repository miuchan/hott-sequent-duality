import CubicalProperFaceGlueKernel

namespace NatCubical.Glue.Sections.MovingFaceGlueInference

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex display pre vertexSub chosenKan)
open AnnotatedJudgementCheck (Language RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)
open ProperFaceGlueKernel (Inverse pack EmptyKeepsCap VertexSeparates FixedEndOnFace)
open ComposedKanInference (Family Unary Term)

abbrev stage := representable 1

private def coordinate (r : Dimension d) : stage.At d :=
  Quot.mk _ (fun _ => r)

private theorem coordinate_eq (r s : Dimension d) :
    coordinate r = coordinate s ↔ CCHMGeometry.dimEqual r.erase s.erase = true := by
  rw [CCHMGeometry.dimEqual_iff]
  constructor
  · intro same valuation
    exact congrArg (Quot.lift (fun sub : CubeSub 1 d => (sub 0).erase.eval valuation)
      (fun _ _ eq => eq 0 valuation)) same
  · intro same
    exact Quot.sound (fun _ valuation => same valuation)

/-- Finite code equality is equality in the free De Morgan cube
category, with the signs still independent. -/
abbrev interval : Language where
  family := stage
  Code := Dimension
  denote := coordinate
  rename r sub := r.subst sub
  rename_denote _ _ := rfl
  equal r s := CCHMGeometry.dimEqual r.erase s.erase
  equal_iff r s := (coordinate_eq r s).symm
  derivation r := .given (coordinate r)

abbrev inner := (Extent.newest 0 true).asFace

def faceTest : inner.Test :=
  (Extent.newest 0 true).faceTest (fun sub => Extent.newestDecidable true sub)

theorem facePresentation (parameter : stage.At d) :
    ∃ guard : Dimension d, Extent.atParameter inner parameter = Extent.formula guard :=
  (Extent.newest 0 true).original_presentation (Extent.newest_allowed 0 true) parameter

private def toTerminal (parameter : Presheaf.{0}) : Map parameter terminalLanguage.family :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private noncomputable abbrev labelled (parameter : Presheaf.{0}) (label : Type) :=
  (VertexLabelKernel.family label).reindex (toTerminal parameter)

noncomputable abbrev base := labelled stage Bool
noncomputable abbrev part := labelled inner.context (Fin 2)

private def forward (value : Fin 2) : Bool := value.val == 0
private def backward (value : Bool) : Fin 2 := if value then 0 else 1

private theorem back (value : Fin 2) : backward (forward value) = value :=
  Fin.cases rfl (fun i => Fin.cases rfl (fun j => j.elim0) i) value

private theorem forth (value : Bool) : forward (backward value) = value := by cases value <;> rfl

noncomputable def data : Data.{0,0} stage inner where
  Base := base.family.total
  Part := part.family.total
  baseOver := base.family.projection
  partOver := part.family.projection.thenMap ⟨Subtype.val, fun _ _ => rfl⟩
  supported value := value.1.property
  forward := ⟨fun value => ⟨value.1.val, forward ∘ value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

noncomputable def inverse : Inverse data where
  restore value active := ⟨⟨value.1, active⟩, backward ∘ value.2⟩
  roundtrip value _ := Sigma.ext rfl (heq_of_eq (funext fun v => forth (value.2 v)))
  injective {d first next} same := by
    let over : first.1 = next.1 := Subtype.ext (congrArg Sigma.fst same)
    apply Sigma.ext over
    exact heq_of_eq (funext fun v => (back (first.2 v)).symm.trans
      ((congrArg (fun point : data.Base.At d => backward (point.2 v)) same).trans (back (next.2 v))))

private theorem keeps (parameter : Presheaf.{0}) (label : Type) :
    EmptyKeepsCap (labelled parameter label).kan := by
  intro box allowed quiet same
  have index : ((labelled parameter label).kan.compose box allowed).1 = box.cap.1 :=
    ((labelled parameter label).kan.atUpper box allowed).trans same.symm
  apply Sigma.ext index
  apply heq_of_eq
  let erased := ((VertexLabelKernel.family label).family.reindexFamilyMap (toTerminal parameter)).mapBox box
  funext v
  classical
  change (if h : box.extent.holds (vertexSub v) then
    ((erased.side.endpoint true).value (vertexSub v) h).2 Fin.elim0 else box.cap.2 v) = box.cap.2 v
  have name : vertexSub v = CubeSub.identity := funext fun i => i.elim0
  exact dite_eq_right (fun active => quiet (name ▸ active))

private theorem closed_vertex (v : Vertex d) : pre (vertexSub v) Fin.elim0 = v := by
  funext i
  change VertexLabelKernel.evaluate Fin.elim0 (if v i then Dimension.top else Dimension.bottom) = v i
  cases v i <;> rfl

private theorem separates : VertexSeparates data := by
  intro d first next same atVertices
  have site : first.1 = next.1 := same
  apply Sigma.ext site
  apply heq_of_eq
  funext v
  have here := congrArg (fun (value : data.Base.At 0) => value.2 Fin.elim0) (atVertices v)
  change first.2 (pre (vertexSub v) Fin.elim0) = next.2 (pre (vertexSub v) Fin.elim0) at here
  rwa [closed_vertex] at here

private theorem same_endpoints (line : stage.At 1) (whole : inner.holds line) :
    stage.restrict line (CubeSub.close false) = stage.restrict line (CubeSub.close true) := by
  induction line using Quot.ind with
  | mk sub =>
    have active : (Extent.newest 0 true).holds sub := whole
    apply Quot.sound
    intro i valuation
    have index : i = 0 := Fin.cases rfl (fun impossible => impossible.elim0) i
    subst i
    change ((sub 0).subst (CubeSub.close false)).erase.eval valuation =
      ((sub 0).subst (CubeSub.close true)).erase.eval valuation
    simp only [Dimension.erase_subst, CCHMGeometry.eval_subst]
    exact (Extent.newest_evaluates true sub active _).trans
      (Extent.newest_evaluates true sub active _).symm

private theorem fixed : FixedEndOnFace data := by
  intro box whole
  have moved : inner.holds (stage.restrict box.parameter (CubeSub.identity : CubeSub 0 0).lift) := whole
  rw [cube_lift_identity, stage.identity] at moved
  exact same_endpoints box.parameter moved

noncomputable def glueDisplay : Displayed stage where
  fibre := data.Value
  restrict member sub := member.restrict sub
  identity member := member.restrict_identity
  compose member first next := member.restrict_compose first next
  congruent {_ _ _} member {_ _} same := member.restrict_congruent same

noncomputable def glueType : Small stage :=
  ⟨glueDisplay, Data.cchmGlueKan base.kan part.kan faceTest facePresentation
    (ProperFaceGlueKernel.fibreExtension inverse base.kan)⟩

theorem gluing_is_packing (box : Box glueType.family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    glueType.kan.compose box allowed = (pack inverse).apply (Data.approximation base.kan box allowed) :=
  ProperFaceGlueKernel.composite_exact inverse base.kan part.kan faceTest facePresentation
    separates (keeps stage Bool) (keeps inner.context (Fin 2)) fixed box allowed


/-- Keep the parameter expression together with the table. Equality
compares the signed expression before comparing the labels. -/
abbrev TableCode (d : Nat) := Dimension d × (Vertex d → Bool)

private def rename (code : TableCode d) (sub : CubeSub d e) : TableCode e :=
  (code.1.subst sub, fun v => code.2 (pre sub v))

private def eqCode (first next : TableCode d) : Bool :=
  interval.equal first.1 next.1 && (VertexLabelKernel.language Bool).equal first.2 next.2

private abbrev writtenDisplay : Displayed stage := (display Bool).reindex (toTerminal stage)

private def denote (code : TableCode d) : writtenDisplay.total.At d :=
  ⟨coordinate code.1, code.2⟩

private theorem eqCode_iff (first next : TableCode d) :
    eqCode first next = true ↔ denote first = denote next := by
  change (interval.equal first.1 next.1 && (VertexLabelKernel.language Bool).equal first.2 next.2) = true ↔ _
  rw [Bool.and_eq_true, interval.equal_iff, (VertexLabelKernel.language Bool).equal_iff]
  constructor
  · rintro ⟨same, table⟩
    apply Sigma.ext same
    exact heq_of_eq (congrArg (fun value : (display Bool).total.At d => value.2) table)
  · intro same
    exact ⟨congrArg Sigma.fst same, congrArg (fun value : base.family.total.At d =>
      (⟨(), value.2⟩ : (display Bool).total.At d)) same⟩

abbrev baseCodes : Codes interval base where
  Code := TableCode
  denote := denote
  rename := rename
  rename_denote _ _ := rfl
  equal := eqCode
  equal_iff := eqCode_iff
  encode := Prod.fst
  sound _ := rfl

noncomputable abbrev glueCodes : Codes interval glueType where
  Code := TableCode
  denote code := (pack inverse).apply (denote code)
  rename := rename
  rename_denote code sub := ((pack inverse).natural (denote code) sub).symm
  equal := eqCode
  equal_iff first next := (eqCode_iff first next).trans
    ⟨congrArg (pack inverse).apply, congrArg data.unglue.apply⟩
  encode := Prod.fst
  sound _ := rfl

private noncomputable def eraseBase :
    FamilyMap base.family.projection (display Bool).projection (toTerminal stage) :=
  (VertexLabelKernel.family Bool).family.reindexFamilyMap (toTerminal stage)

private noncomputable def reveal : FamilyMap glueType.family.projection base.family.projection (Map.identityMap stage) :=
  ⟨data.unglue, fun value => value.2.base_at⟩

section Scan

variable {source : Language} {coded : AnnotatedJudgementCheck.CodedMap source interval}
variable (labels : {d : Nat} → source.Code d → Vertex d → Bool)

private def exposes (v : Vertex d) (row : Row source d) : Bool :=
  (GeneratedGuard.face row.guard).check (vertexSub v)

private def scan (raw : RawBox source interval d) (v : Vertex d) : Bool :=
  match raw.rows.find? (exposes v) with
  | none => labels raw.cap v
  | some row => labels row.line (Fin.cases true v)

private theorem upper_vertex (v : Vertex d) :
    pre (vertexSub v).lift (pre (CubeSub.close true) Fin.elim0) = Fin.cases true v := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change VertexLabelKernel.evaluate _ ((vertexSub v old).subst CubeSub.weaken) = v old
  cases h : v old <;> simp [vertexSub, DependentVectors.RecursiveCircle.booleanVertexSub,
    CubeSub.fromBasic, h, Dimension.subst, VertexLabelKernel.evaluate]

private theorem scan_exact {raw : RawBox source interval d}
    (model : FamilyMap coded.map (display Bool).projection (toTerminal stage))
    (read_exact : ∀ {n} (code : source.Code n),
      model.value.apply (source.denote code) = ⟨(), labels code⟩)
    (checked : RawBox.Checked coded raw) :
    ((chosenKan Bool).compose (model.mapBox checked.box) checked.allowed).2 = scan labels raw := by
  funext v
  unfold scan
  cases found : raw.rows.find? (exposes v) with
  | none =>
    have quiet : ¬ checked.box.extent.holds (vertexSub v) := by
      intro active
      obtain ⟨row, listed, visible⟩ := (checked.extent_exact (vertexSub v)).mp active
      exact (List.find?_eq_none.mp found row listed) ((GeneratedGuard.check_iff _ _).mpr visible)
    let flat := model.mapBox checked.box
    classical
    change (if h : checked.box.extent.holds (vertexSub v) then
      ((flat.side.endpoint true).value (vertexSub v) h).2 Fin.elim0 else flat.cap.2 v) = labels raw.cap v
    rw [dite_eq_right quiet]
    exact congrArg (fun value : (display Bool).total.At d => value.2 v)
      ((congrArg model.value.apply checked.cap_exact).trans (read_exact raw.cap))
  | some row =>
    have listed := List.mem_of_find?_eq_some found
    have chosen : exposes v row = true := List.find?_some (p := exposes v) found
    have visible := (GeneratedGuard.check_iff (.face row.guard) (vertexSub v)).mp chosen
    have active := (checked.extent_exact (vertexSub v)).mpr ⟨row, listed, visible⟩
    let flat := model.mapBox checked.box
    have selected := congrArg (fun value : (display Bool).total.At 0 => value.2 Fin.elim0)
      ((chosenKan Bool).onSide flat checked.allowed (vertexSub v) active)
    change ((chosenKan Bool).compose flat checked.allowed).2 (pre (vertexSub v) Fin.elim0) =
      ((flat.side.endpoint true).value (vertexSub v) active).2 Fin.elim0 at selected
    rw [closed_vertex] at selected
    refine selected.trans ?_
    have rowEq := (congrArg model.value.apply (checked.row_exact (vertexSub v) active row listed visible)).trans
      (((model.value.natural _ (vertexSub v).lift).symm).trans
        (congrArg (fun table => (display Bool).total.restrict table (vertexSub v).lift) (read_exact row.line)))
    exact (congrArg (fun value : (display Bool).total.At 1 =>
      ((display Bool).total.restrict value (CubeSub.close true)).2 Fin.elim0) rowEq).trans
      (congrArg (labels row.line) (upper_vertex v))

end Scan

private def outputCode {source : Language} (labels : {d : Nat} → source.Code d → Vertex d → Bool)
    (raw : RawBox source interval d) : TableCode d :=
  (raw.parameter.subst (CubeSub.close true), scan labels raw)

private def tableOf (code : TableCode d) : Vertex d → Bool := code.2

noncomputable def baseKernel : Kernel baseCodes where
  result raw _ := outputCode (source := baseCodes.language) tableOf raw
  result_exact raw _ := by
    intro checked
    have bound := congrArg (fun parameter => stage.restrict parameter (CubeSub.close true)) checked.parameter_exact.symm
    have names := bound.trans (base.kan.atUpper checked.box checked.allowed).symm
    have labels := scan_exact (source := baseCodes.language) tableOf eraseBase (fun _ => rfl) checked
    exact Sigma.ext names (heq_of_eq labels.symm)

noncomputable def glueKernel : Kernel glueCodes where
  result raw _ := outputCode (source := glueCodes.language) tableOf raw
  result_exact raw _ := by
    intro checked
    have upper := congrArg (fun parameter => stage.restrict parameter (CubeSub.close true)) checked.parameter_exact.symm
    let erased := Data.unglueBox checked.box
    have names := upper.trans (base.kan.atUpper erased checked.allowed).symm
    have table := scan_exact (source := glueCodes.language) tableOf (reveal.thenFamily eraseBase) (fun _ => rfl) checked
    have out : denote (outputCode (source := glueCodes.language) tableOf raw) =
        Data.approximation base.kan checked.box checked.allowed :=
      Sigma.ext names (heq_of_eq table.symm)
    exact (congrArg (pack inverse).apply out).trans (gluing_is_packing checked.box checked.allowed).symm

noncomputable abbrev glueFamily : Family :=
  ⟨interval, glueType, .given _, glueCodes, glueKernel⟩

noncomputable abbrev baseFamily : Family :=
  ⟨interval, base, .given _, baseCodes, baseKernel⟩

/-- Read the actual unglued base member at the same interval parameter.
Its unchanged literal code carries that parameter into later boxes. -/
noncomputable def unglueRule : Unary glueFamily baseFamily where
  value := data.unglue
  code := id
  sound _ := rfl


namespace Example

private def movingParameter : Dimension 2 := .literal 0 true
private def movingCap : TableCode 1 := (.bottom, fun _ => false)
private def movingRow : TableCode 2 := (movingParameter, fun v => v 0)
private def upperRow : TableCode 2 := (.top, fun v => v 0 || v 1)

private noncomputable def moving : Term glueFamily 1 :=
  .compose movingParameter (.given movingCap) (.cons (.literal 0 true) (.given movingRow) .nil)

private noncomputable def unglued : Term baseFamily 1 :=
  .unary unglueRule moving

/-- The bound axis changes the inner face from false to true. On one
exterior vertex an explicit Glue side is used. The unglued table then
feeds the cap of a second, independent checked Boolean composition. -/
noncomputable def nested : Term baseFamily 1 :=
  .compose .top unglued (.cons (.literal 0 false) (.given upperRow) .nil)

private noncomputable def movedField : baseFamily.Field 1 := unglued.infer.get (by rfl)
private noncomputable def resultField : baseFamily.Field 1 := nested.infer.get (by rfl)

private theorem vertex_one (v : Vertex 1) : v = fun _ => v 0 :=
  funext fun i => Fin.cases rfl (fun impossible => impossible.elim0) i

theorem moved_labels (v : Vertex 1) : movedField.code.1 = .top ∧ movedField.code.2 v = v 0 := by
  refine ⟨rfl, ?_⟩
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

private def expected : TableCode 1 := (.top, fun _ => true)

private theorem result_code : resultField.code = expected := by
  have index : resultField.code.1 = expected.1 := rfl
  apply Prod.ext index
  funext v
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

theorem nested_inferCode : nested.inferCode = some expected := congrArg some result_code

/-- The base index of the preceding result is checked at the next box.
Changing that next parameter line from top to bottom is rejected. -/
theorem wrong_parameter_rejected :
    (Term.compose (family := baseFamily) .bottom unglued .nil).inferCode = none := rfl

theorem nested_terminal
    {state : ReadyCuts.State resultField.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial resultField.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values resultField.derive.compile.root).map (cast resultField.derive.compile.resultType)).map
        Subtype.val = some (denote expected) := by
  rw [resultField.derive.terminal reached terminal]
  exact congrArg (fun written => some (denote written)) result_code

private abbrev writtenLanguage : Language where
  family := writtenDisplay.total
  Code := TableCode
  denote := denote
  rename := rename
  rename_denote _ _ := rfl
  equal := eqCode
  equal_iff := eqCode_iff
  derivation code := .given (family := writtenDisplay.total) (denote code)

private def writtenProjection : AnnotatedJudgementCheck.CodedMap writtenLanguage interval :=
  ⟨writtenDisplay.projection, Prod.fst, fun _ => rfl⟩

private def runBox (parameter : Dimension (d+1)) (cap : TableCode d)
    (rows : List (Row writtenLanguage d)) : Option (TableCode d) :=
  let raw : RawBox writtenLanguage interval d := ⟨parameter, cap, rows⟩
  if raw.check writtenProjection then some (outputCode (source := writtenLanguage) tableOf raw) else none

/-- The erased program uses only the common code interface of the two
families. The intermediate unglue is the identity on that interface. -/
def run : Option (TableCode 1) := do
  let selected ← runBox movingParameter movingCap [⟨.literal 0 true, movingRow⟩]
  runBox .top selected [⟨.literal 0 false, upperRow⟩]

private def executed : TableCode 1 := run.get (by rfl)

private theorem executed_exact : executed = expected := by
  have index : executed.1 = expected.1 := rfl
  apply Prod.ext index
  funext v
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

theorem run_exact : run = nested.inferCode :=
  (show run = some executed from rfl).trans ((congrArg some executed_exact).trans nested_inferCode.symm)

#guard run.map (fun result => (result.1.erase.eval (fun _ => false),
  result.2 (fun _ => false), result.2 (fun _ => true))) == some (true, true, true)

end Example

end NatCubical.Glue.Sections.MovingFaceGlueInference
