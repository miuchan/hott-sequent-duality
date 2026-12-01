import CubicalFibrantIsoEquivalence
import CubicalVertexLabelPiKernel

namespace NatCubical.Glue.Sections.FullFaceGlueKernel

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {part base : Small context} (iso : FibrantIso part base)

abbrev data := Data.fullFibreData iso.forward

private def test : (Face.full context).Test :=
  ⟨fun _ => true, fun _ => ⟨fun _ => True.intro, fun _ => rfl⟩⟩

private theorem presented {d : Nat} (parameter : context.At d) :
    ∃ guard : Dimension d, Extent.atParameter (Face.full context) parameter = Extent.formula guard := by
  refine ⟨.top, Extent.ext_holds ?_⟩
  intro e sub
  exact ⟨fun _ => rfl, fun _ => True.intro⟩

/-- The whole-face Glue display, retaining the actual compatible parts. -/
def displayed : Displayed context where
  fibre := (data iso).Value
  restrict member sub := member.restrict sub
  identity member := member.restrict_identity
  compose member first next := member.restrict_compose first next
  congruent {_ _ _} member {_ _} same := member.restrict_congruent same

private def forgetFace : Map (Face.full context).context context :=
  ⟨Subtype.val, fun _ _ => rfl⟩

private def partOverFace : FamilyMap (data iso).partFaceOver part.family.projection forgetFace :=
  ⟨Map.identityMap _, fun _ => rfl⟩

private def partLift : (partOverFace iso).Lift where
  lift _ value _ := value
  lift_parameter _ _ over := Subtype.ext over
  lift_value _ _ _ := rfl
  ext _ values := values

private abbrev partKan := (partLift iso).liftKan part.kan

/-- The selected CCHM operation with the actual extension of the
relative isomorphism, including the usual correction box. -/
def glueType : Small context :=
  ⟨displayed iso, Data.cchmGlueKan (data := data iso) base.kan (partKan iso) test
    presented iso.fibreExtension⟩

def openPart : Map (displayed iso).total part.family.total where
  apply value := (value.2.openAt True.intro).val
  natural value sub :=
    (value.2.natural CubeSub.identity sub _ True.intro).trans
      ((value.2.pieces_congr (cube_left_identity sub) True.intro True.intro).trans
        (value.2.openAt_restrict sub True.intro).symm)

def pack : Map part.family.total (displayed iso).total where
  apply value := ⟨value.1, (data iso).fromPart ⟨value, rfl⟩⟩
  natural value sub := by
    change (⟨context.restrict value.1 sub, ((data iso).fromPart ⟨value, rfl⟩).restrict sub⟩ :
      (displayed iso).total.At _) = _
    have same : context.restrict value.1 sub = (part.family.total.restrict value sub).1 := rfl
    apply Sigma.ext same
    apply heq_of_eq
    apply Data.Value.ext_components
    · exact iso.forward.value.natural value sub
    · intro e next active
      exact (part.family.total.compose value sub next).symm

theorem open_pack (value : part.family.total.At d) : (openPart iso).apply ((pack iso).apply value) = value :=
  congrArg Subtype.val ((data iso).openAt_fromPart ⟨value, rfl⟩ True.intro)

theorem pack_open (value : (displayed iso).total.At d) : (pack iso).apply ((openPart iso).apply value) = value := by
  have parameter := (value.2.openAt True.intro).property
  change ((openPart iso).apply value).1 = value.1 at parameter
  apply Sigma.ext parameter
  apply Data.Value.heq_components parameter
  · exact (value.2.agrees CubeSub.identity _).trans (base.family.total.identity value.2.base)
  · intro e sub before after
    exact value.2.natural CubeSub.identity sub _ _

def partMap : FamilyMap (displayed iso).projection part.family.projection (Map.identityMap context) :=
  ⟨openPart iso, fun value => (value.2.openAt True.intro).property⟩

private theorem box_pull_identity {box : Box (data iso).contextMap d} : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change context.restrict box.parameter CubeSub.identity.lift = box.parameter
    rw [cube_lift_identity, context.identity]
  · apply Extent.ext_holds
    intro e sub
    exact Iff.rfl
  · exact (data iso).glued.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

/-- On the whole inner face, opening the chosen Glue composite returns
the chosen partial composite of the opened box. -/
theorem open_preserves : (partMap iso).Preserves (glueType iso).kan part.kan := by
  intro d box allowed
  let raw : Box (data iso).contextMap d := box
  have whole : (Data.wholeExtent raw).holds CubeSub.identity := True.intro
  let output := (glueType iso).kan.compose box allowed
  have selected := Data.cchmGlueKan_on_whole (data := data iso) base.kan (partKan iso) test presented
    iso.fibreExtension raw allowed CubeSub.identity whole
  have readAt : (openPart iso).apply ((data iso).glued.restrict output CubeSub.identity) =
      (openPart iso).apply output :=
    congrArg (openPart iso).apply ((data iso).glued.identity output)
  change (openPart iso).apply ((data iso).glued.restrict output CubeSub.identity) =
    part.kan.compose ((partOverFace iso).mapBox (Data.projectPart (raw.pull CubeSub.identity) whole)) _ at selected
  have projectEq (first next : Box (data iso).contextMap d) (same : first = next) :
      Data.projectPart first True.intro = Data.projectPart next True.intro := by cases same; rfl
  have boxes : (partOverFace iso).mapBox (Data.projectPart (raw.pull CubeSub.identity) whole) =
      (partMap iso).mapBox box := by
    rw [projectEq _ _ (box_pull_identity iso)]
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  exact readAt.symm.trans (selected.trans (part.kan.compose_equal boxes _ allowed))

/-- The actual ungluing of packed partial data applies the prescribed
forward equivalence. -/
theorem unglue_pack (value : part.family.total.At d) :
    (data iso).unglue.apply ((pack iso).apply value) = iso.forward.value.apply value := rfl

theorem unglue_open (value : (displayed iso).total.At d) :
    (data iso).unglue.apply value = iso.forward.value.apply ((openPart iso).apply value) := by
  conv => lhs; rw [← pack_open iso value]
  exact unglue_pack iso _

section Codes

variable {ctx : Language} {part base : Small ctx.family} (iso : FibrantIso part base)
variable (codes : Codes ctx part)

/-- The literal codes and finite tests are those of the partial family.
Their interpretation packs the actual compatible Glue record. -/
abbrev glueCodes : Codes ctx (glueType iso) where
  Code := codes.Code
  denote value := (pack iso).apply (codes.denote value)
  rename := codes.rename
  rename_denote value sub := ((congrArg (pack iso).apply (codes.rename_denote value sub))).trans
    ((pack iso).natural (codes.denote value) sub).symm
  equal := codes.equal
  equal_iff first next := by
    rw [codes.equal_iff]
    exact ⟨congrArg (pack iso).apply, fun same => (open_pack iso _).symm.trans
      ((congrArg (openPart iso).apply same).trans (open_pack iso _))⟩
  encode := codes.encode
  sound := codes.sound

private def copyRow {d} (row : Row (glueCodes iso codes).language d) : Row codes.language d :=
  ⟨row.guard, row.line⟩

def openRaw (raw : RawBox (glueCodes iso codes).language ctx d) : RawBox codes.language ctx d :=
  ⟨raw.parameter, raw.cap, raw.rows.map (copyRow iso codes)⟩

private theorem open_line (table : codes.Code d) (sub : CubeSub d e) :
    (openPart iso).apply ((displayed iso).total.restrict ((pack iso).apply (codes.denote table)) sub) =
      part.family.total.restrict (codes.denote table) sub :=
  (((openPart iso).natural _ sub).symm.trans
    (congrArg (fun value => part.family.total.restrict value sub) (open_pack iso _)))

private theorem open_valid (raw : RawBox (glueCodes iso codes).language ctx d)
    (valid : RawBox.Valid (glueCodes iso codes).projection raw) :
    RawBox.Valid codes.projection (openRaw iso codes raw) := by
  constructor
  · exact valid.capAt
  · intro row member f sub active
    obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
    have same := congrArg (openPart iso).apply (valid.lower written listed sub active)
    change (openPart iso).apply ((displayed iso).total.restrict
      ((displayed iso).total.restrict ((pack iso).apply (codes.denote written.line)) sub.lift)
      (CubeSub.close false)) = _ at same
    exact (congrArg (fun value => part.family.total.restrict value (CubeSub.close false))
      (open_line iso codes written.line sub.lift)).symm.trans
      (((openPart iso).natural _ _).trans (same.trans (open_line iso codes raw.cap sub)))
  · intro row member f sub active
    obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
    exact valid.overLine written listed sub active
  · apply List.pairwise_map.mpr
    apply valid.agrees.imp
    intro first next agree f sub onFirst onNext
    exact (open_line iso codes first.line sub.lift).symm.trans
      ((congrArg (openPart iso).apply (agree sub onFirst onNext)).trans
        (open_line iso codes next.line sub.lift))

private theorem opened_box (raw : RawBox (glueCodes iso codes).language ctx d)
    (glued : RawBox.Checked (glueCodes iso codes).projection raw)
    (opened : RawBox.Checked codes.projection (openRaw iso codes raw)) :
    (partMap iso).mapBox glued.box = opened.box := by
  apply Box.ext_components
  · exact glued.parameter_exact.trans opened.parameter_exact.symm
  · apply Extent.ext_holds
    intro e sub
    change glued.box.extent.holds sub ↔ opened.box.extent.holds sub
    rw [glued.extent_exact, opened.extent_exact]
    constructor
    · rintro ⟨row, member, active⟩
      exact ⟨copyRow iso codes row, List.mem_map.mpr ⟨row, member, rfl⟩, active⟩
    · rintro ⟨row, member, active⟩
      obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
      exact ⟨written, listed, active⟩
  · exact (congrArg (openPart iso).apply glued.cap_exact).trans
      ((open_pack iso _).trans opened.cap_exact.symm)
  · intro e sub first next
    obtain ⟨row, member, active⟩ := (glued.extent_exact sub).mp first
    have listed : copyRow iso codes row ∈ (openRaw iso codes raw).rows := List.mem_map.mpr ⟨row, member, rfl⟩
    exact (congrArg (openPart iso).apply (glued.row_exact sub first row member active)).trans
      ((open_line iso codes row.line sub.lift).trans
        (opened.row_exact sub next (copyRow iso codes row) listed active).symm)

/-- Finite kernel closure for whole-face Glue reuses the partial kernel.
The proof compares the actual certified boxes and chosen compositions. -/
def glueKernel (kernel : Kernel codes) : Kernel (glueCodes iso codes) where
  result raw valid := kernel.result (openRaw iso codes raw) (open_valid iso codes raw valid)
  result_exact raw valid := by
    intro glued
    let written := openRaw iso codes raw
    let accepted := open_valid iso codes raw valid
    let opened := written.certify codes.projection ((written.check_iff codes.projection).mpr accepted)
    have same := (kernel.result_exact written accepted).trans
      ((part.kan.compose_equal (opened_box iso codes raw glued opened).symm _ _).trans
        (open_preserves iso glued.box glued.allowed).symm)
    exact (congrArg (pack iso).apply same).trans (pack_open iso _)

end Codes

namespace Vertex

open VertexLabelKernel (Vertex display vertexSub chosenKan)
open ComposedKanInference (Family Unary Term)

private def labelsMap {a b : Type} (convert : a → b) :
    FamilyMap (display a).projection (display b).projection (Map.identityMap terminalLanguage.family) :=
  ⟨⟨fun value => ⟨(), convert ∘ value.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem labels_preserves {a b : Type} (convert : a → b) :
    (labelsMap convert).Preserves (chosenKan a) (chosenKan b) := by
  intro d box allowed
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  classical
  change convert (if present : box.extent.holds (vertexSub v) then
      ((box.side.endpoint true).value (vertexSub v) present).2 Fin.elim0 else box.cap.2 v) =
    (if present : box.extent.holds (vertexSub v) then
      convert (((box.side.endpoint true).value (vertexSub v) present).2 Fin.elim0) else convert (box.cap.2 v))
  split <;> rfl

/-- A bijection of label types preserves the actual chosen uniform
vertex compositions in both directions. -/
noncomputable def labelIso {a b : Type} (forward : a → b) (backward : b → a)
    (back : ∀ x, backward (forward x) = x) (forth : ∀ x, forward (backward x) = x) :
    FibrantIso (VertexLabelKernel.family a) (VertexLabelKernel.family b) where
  forward := labelsMap forward
  backward := labelsMap backward
  backward_forward member := Sigma.ext (Unit.ext _ _) (heq_of_eq (funext fun v => back (member.2 v)))
  forward_backward member := Sigma.ext (Unit.ext _ _) (heq_of_eq (funext fun v => forth (member.2 v)))
  forward_preserves := labels_preserves forward
  backward_preserves := labels_preserves backward

section Composition

variable {a b : Type} [BEq a] [LawfulBEq a] [BEq b] [LawfulBEq b]
variable (forward : a → b) (backward : b → a)
variable (back : ∀ x, backward (forward x) = x) (forth : ∀ x, forward (backward x) = x)

noncomputable abbrev glueFamily : Family where
  context := terminalLanguage
  type := glueType (labelIso forward backward back forth)
  formation := .given _
  codes := glueCodes (labelIso forward backward back forth) (VertexLabelKernel.codes a)
  kernel := glueKernel (labelIso forward backward back forth) (VertexLabelKernel.codes a) (VertexLabelKernel.kernel a)

/-- An actual Glue result unglues into the base kernel, with the label
conversion reflected in the code and the scheduled graph. -/
noncomputable def unglueRule : Unary (glueFamily forward backward back forth)
    (VertexLabelPiKernel.domainFamily b) where
  value := (data (labelIso forward backward back forth)).unglue
  code table v := forward (table v)
  sound _ := rfl

end Composition

namespace Example

private def forward (value : Fin 2) : Bool := value.val == 0

private def backward (value : Bool) : Fin 2 := if value then 0 else 1

private theorem back (value : Fin 2) : backward (forward value) = value := by
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => j.elim0) i) value

private theorem forth (value : Bool) : forward (backward value) = value := by
  cases value <;> rfl

private noncomputable abbrev glued := glueFamily forward backward back forth
private noncomputable abbrev labels := VertexLabelPiKernel.domainFamily Bool

private noncomputable def glueBox : Term glued 1 :=
  .compose () (.given fun _ => 1) (.cons (.literal 0 true) (.given fun v => if v 0 then 0 else 1) .nil)

noncomputable def nested : Term labels 1 :=
  .compose () (.unary (unglueRule forward backward back forth) glueBox) .nil

private noncomputable def result : labels.Field 1 := nested.infer.get (by rfl)

private theorem result_labels (v : Vertex 1) : result.code v = v 0 := by
  have point : v = fun _ => v 0 := funext fun i => Fin.cases rfl (fun last => last.elim0) i
  conv => lhs; rw [point]
  cases v 0 <;> rfl

/-- The finite two-label Glue output unglues through the nonidentity
presentation and then supplies the actual cap of a new Boolean box. -/
theorem nested_inferCode : nested.inferCode = some (fun v => v 0) :=
  congrArg some (funext result_labels)

theorem nested_terminal
    {state : ReadyCuts.State result.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial result.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values result.derive.compile.root).map (cast result.derive.compile.resultType)).map Subtype.val =
      some (⟨(), fun v => v 0⟩ : (display Bool).total.At 1) := by
  rw [result.derive.terminal reached terminal]
  exact congrArg (fun (code : Vertex 1 → Bool) => some (⟨(), code⟩ : (display Bool).total.At 1))
    (funext result_labels)

end Example
end Vertex

end NatCubical.Glue.Sections.FullFaceGlueKernel
