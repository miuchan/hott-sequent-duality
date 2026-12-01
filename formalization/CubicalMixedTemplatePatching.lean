import CubicalRussellMemberPatching

namespace NatCubical.Glue.Sections.MixedTemplatePatching

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Row)
open ComposedKanInference (Family Unary Term)
open RussellMemberPatching (Packet Payload)
open ReadyCuts (Rooted)

variable (target : Family)

/-- A row can be inferred in its own presented family. The written
universe line uses the common presentation, and the unary rule
certifies the translation of the computed field into it. -/
structure RowJob (d : Nat) where
  line : Row target.context d
  origin : Family
  translate : Unary origin target
  term : Term origin d

structure CompiledRow (d : Nat) where
  line : Row target.context d
  field : target.Field d

namespace CompiledRow

variable {target}

def payload (row : CompiledRow target d) : Payload target d :=
  ⟨row.line, row.field.code⟩

end CompiledRow

namespace RowJob

variable {target}

def infer (row : RowJob target d) : Option (CompiledRow target d) :=
  row.term.infer.map fun value => ⟨row.line, row.translate.finish value⟩

def inferPayload (row : RowJob target d) : Option (Payload target d) :=
  row.term.inferCode.map fun code => ⟨row.line, row.translate.code code⟩

theorem inferPayload_exact (row : RowJob target d) :
    row.inferPayload = row.infer.map CompiledRow.payload := by
  rw [inferPayload, Term.inferCode_exact, infer]
  cases row.term.infer <;> rfl

theorem infer_sound (row : RowJob target d) (first : row.origin.Field d) (read : row.term.infer = some first) :
    row.infer = some ⟨row.line, row.translate.finish first⟩ := by
  simp [infer, read]

def reindex (row : RowJob target d) (sub : CubeSub d e) : RowJob target e :=
  ⟨row.line.reindex sub, row.origin, row.translate, row.term.reindex sub⟩

/-- Rechecking after a signed change of chart transports the actual
row value through its own origin and the registered translation. -/
theorem inferPayload_reindex (row : RowJob target d) (sub : CubeSub d e)
    {entry : Payload target d} (accepted : row.inferPayload = some entry) :
    ∃ pulled, (row.reindex sub).inferPayload = some pulled ∧ pulled.row = entry.row.reindex sub ∧
      target.codes.denote pulled.code = target.restrict (target.codes.denote entry.code) sub := by
  obtain ⟨code, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨moved, read, same⟩ := row.term.inferCode_reindex sub found
  refine ⟨⟨row.line.reindex sub, row.translate.code moved⟩, ?_, rfl, ?_⟩
  · change ((row.term.reindex sub).inferCode.map fun next =>
      (⟨row.line.reindex sub, row.translate.code next⟩ : Payload target e)) = _
    rw [read]
    exact Option.map_some _ _
  · exact (row.translate.sound moved).trans
      ((congrArg row.translate.value.apply same).trans
        ((row.translate.value.natural (row.origin.codes.denote code) sub).symm.trans
          (congrArg (fun value => target.restrict value sub) (row.translate.sound code).symm)))

end RowJob

private def packetOf (cap : target.context.Code d) (rows : List (CompiledRow target d)) : Packet target d :=
  ⟨cap, rows.map CompiledRow.payload⟩

/-- Keep the actual row derivations alongside the finite verified
packet. The row scan can select the graph without a proof search. -/
structure Prepared (d : Nat) where
  cap : target.context.Code d
  rows : List (CompiledRow target d)
  verified : (packetOf target cap rows).Verified

def prepare (cap : target.context.Code d) (rows : List (RowJob target d)) : Option (Prepared target d) := do
  let compiled ← rows.mapM RowJob.infer
  let verified ← (packetOf target cap compiled).verify
  pure ⟨cap, compiled, verified⟩

namespace Prepared

variable {target} (prepared : Prepared target d)

abbrev packet := packetOf target prepared.cap prepared.rows
abbrev checked := prepared.verified.coded
abbrev memberChecks := prepared.verified.members

private def tests (sub : CubeSub d e) (entry : CompiledRow target d) : Bool :=
  (GeneratedGuard.face entry.line.guard).check sub

private def choose (sub : CubeSub d e) : Option (CompiledRow target d) :=
  prepared.rows.find? (tests sub)

private theorem payload_selected (sub : CubeSub d e) :
    prepared.packet.choose sub = (prepared.choose sub).map CompiledRow.payload := by
  change List.find? (fun row : Payload target d => (GeneratedGuard.face row.row.guard).check sub)
    (prepared.rows.map CompiledRow.payload) = _
  exact List.find?_map

private theorem exists_selected (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    (prepared.choose sub).isSome = true := by
  have present := (prepared.packet.code_support prepared.checked sub).mpr active
  change ((prepared.packet.choose sub).map _).isSome = true at present
  rw [prepared.payload_selected, Option.isSome_map, Option.isSome_map] at present
  exact present

private def selected (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    CompiledRow target d :=
  (prepared.choose sub).get (prepared.exists_selected sub active)

private theorem selected_found (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    prepared.choose sub = some (prepared.selected sub active) :=
  (Option.some_get (prepared.exists_selected sub active)).symm

private theorem selected_payload (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    (prepared.selected sub active).payload ∈ prepared.packet.rows :=
  List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some (prepared.selected_found sub active), rfl⟩

private theorem selected_active (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    (Extent.formula (prepared.selected sub active).line.guard).holds sub :=
  (GeneratedGuard.check_iff _ _).mp (List.find?_some (p := tests sub)
    (prepared.selected_found sub active))

private abbrev classify := (Russell.classifyTotal target.type).value

private def toDecoded (sub : CubeSub d e) (member : target.At d) : Russell.decoded.{0}.total.At e :=
  classify.apply (target.restrict member sub)

private theorem selected_denotes (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    toDecoded sub (target.codes.denote (prepared.selected sub active).field.code) =
      (prepared.packet.assembled prepared.memberChecks prepared.checked).value sub active :=
  (prepared.packet.assembled_on_row prepared.memberChecks prepared.checked _
    (prepared.selected_payload sub active) sub (prepared.selected_active sub active) active).symm

/-- The scheduled row is the actual field graph from its own source
family followed by the certified translation, not a fresh literal. -/
def compileAt (stored : RussellChartKernel.Stored target prepared.checked) (sub : CubeSub d e)
    (active : prepared.checked.box.extent.holds sub) :
    Rooted (Packet.AtStored prepared.packet prepared.checked stored sub) :=
  let field := (prepared.selected sub active).field
  field.derive.compile.lift.{1,0}.map fun value =>
    let actual := toDecoded sub value.down.val
    have same := (congrArg (toDecoded sub) value.down.property).trans (prepared.selected_denotes sub active)
    ⟨actual, (congrArg Sigma.fst same).trans
      (prepared.packet.assembled_at prepared.memberChecks prepared.checked stored sub active)⟩

def runAt (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :=
  ReadyCuts.DynamicCut.run (RussellChartKernel.graph target prepared.checked)
    (fun stored => prepared.compileAt stored sub active)

theorem terminal_value (sub : CubeSub d e) (active : prepared.checked.box.extent.holds sub) :
    (prepared.runAt sub active).value.2.val =
      (prepared.packet.assembled prepared.memberChecks prepared.checked).value sub active := by
  rw [(prepared.runAt sub active).value_exact]
  change (prepared.compileAt (RussellChartKernel.graph target prepared.checked).canonical sub active).canonical.val = _
  unfold compileAt
  rw [Rooted.canonical_map, Rooted.canonical_lift]
  exact (congrArg (toDecoded sub) (prepared.selected sub active).field.derive.compile.canonical.property).trans
    (prepared.selected_denotes sub active)

end Prepared

private theorem codeRows_exact (rows : List (RowJob target d)) :
    rows.mapM RowJob.inferPayload = (rows.mapM RowJob.infer).map (List.map CompiledRow.payload) := by
  induction rows with
  | nil => rfl
  | cons first rest inductionHypothesis =>
    simp only [List.mapM_cons, RowJob.inferPayload_exact, inductionHypothesis]
    cases first.infer <;> cases rest.mapM RowJob.infer <;> rfl

/-- The common packet can also be checked without allocating any
translation or computation graph. -/
def prepareCode (cap : target.context.Code d) (rows : List (RowJob target d)) : Option (Packet target d) := do
  let encoded ← rows.mapM RowJob.inferPayload
  let packet : Packet target d := ⟨cap, encoded⟩
  if packet.check then some packet else none

theorem prepareCode_exact (cap : target.context.Code d) (rows : List (RowJob target d)) :
    prepareCode target cap rows = (prepare target cap rows).map Prepared.packet := by
  unfold prepareCode prepare
  rw [codeRows_exact]
  cases rows.mapM RowJob.infer with
  | none => rfl
  | some compiled =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    by_cases valid : (packetOf target cap compiled).check = true <;>
      simp only [packetOf] at valid <;>
      simp [Packet.verify, Prepared.packet, packetOf, valid]


namespace Moving

open MovingFaceGlueInference (stage base baseFamily glueType glueFamily data inverse interval)

private noncomputable def openMap :
    FamilyMap glueType.family.projection base.family.projection (Map.identityMap stage) :=
  ⟨data.unglue, fun member => member.2.base_at⟩

private noncomputable def packMap :
    FamilyMap base.family.projection glueType.family.projection (Map.identityMap stage) :=
  ⟨ProperFaceGlueKernel.pack inverse, fun _ => rfl⟩

private theorem open_preserves : openMap.Preserves glueType.kan base.kan := by
  intro d box allowed
  exact congrArg data.unglue.apply (MovingFaceGlueInference.gluing_is_packing box allowed)

private theorem opened_box (box : Box base.family.projection d) :
    openMap.mapBox (packMap.mapBox box) = box := by
  apply Box.ext_components rfl rfl rfl
  intros
  rfl

/-- The moving retained Glue display and its nonterminal Boolean base
are strictly isomorphic with their actual selected Kan structures. -/
noncomputable def presentationIso : FibrantIso glueType base where
  forward := openMap
  backward := packMap
  backward_forward := ProperFaceGlueKernel.pack_unglue inverse
  forward_backward := ProperFaceGlueKernel.unglue_pack inverse
  forward_preserves := open_preserves
  backward_preserves box allowed := by
    have opened := (open_preserves (packMap.mapBox box) allowed).trans
      (base.kan.compose_equal (opened_box box) _ allowed)
    exact (congrArg packMap.value.apply opened).symm.trans
      (ProperFaceGlueKernel.pack_unglue inverse _)

/-- Use the exact inverse presentation as an actual recursive unary
rule on the previously computed Boolean field. -/
noncomputable def packRule : Unary baseFamily glueFamily where
  value := presentationIso.backward.value
  code := id
  sound _ := rfl

namespace Example

private def leftParameter : Dimension 3 := .literal 2 true
private def rightParameter : Dimension 3 := .join (.literal 2 true) (.literal 0 false)

private def leftLine : Row interval 3 :=
  ⟨.literal 0 true, .meet (.literal 0 true) (leftParameter.subst CubeSub.weaken)⟩

private def rightLine : Row interval 3 :=
  ⟨.literal 1 true, .meet (.literal 0 true) (rightParameter.subst CubeSub.weaken)⟩

private noncomputable def leftJob : RowJob glueFamily 3 where
  line := leftLine
  origin := glueFamily
  translate := ⟨Map.identityMap _, id, fun _ => rfl⟩
  term := .compose leftLine.line (.given (.bottom, fun v => v 2)) .nil

private noncomputable def rightJob : RowJob glueFamily 3 where
  line := rightLine
  origin := baseFamily
  translate := packRule
  term := .compose rightLine.line (.given (.bottom, fun v => v 2 || !v 0)) .nil

private noncomputable def program : Option (Prepared glueFamily 3) :=
  prepare glueFamily .bottom [leftJob, rightJob]

private noncomputable def prepared : Prepared glueFamily 3 := program.get (by rfl)

theorem prepared_code : prepareCode glueFamily .bottom [leftJob, rightJob] = some prepared.packet := by
  rw [prepareCode_exact]
  rfl

private def leftName : CubeSub 3 0 := Fin.cases .top (fun _ => .bottom)
private def rightName : CubeSub 3 0 := Fin.cases .bottom (Fin.cases .top (fun _ => .bottom))
private def outside : CubeSub 3 0 := fun _ => .bottom

private def chart (chooseRight : Bool) : CubeSub 3 0 := if chooseRight then rightName else leftName
private def expected (chooseRight : Bool) : MovingFaceGlueInference.TableCode 0 :=
  (if chooseRight then .top else .bottom, fun _ => chooseRight)

private theorem covered (chooseRight : Bool) : prepared.checked.box.extent.holds (chart chooseRight) :=
  (prepared.packet.code_support prepared.checked (chart chooseRight)).mp (by cases chooseRight <;> rfl)

theorem proper_support : (prepared.packet.codeAt leftName).isSome = true ∧
    (prepared.packet.codeAt rightName).isSome = true ∧ (prepared.packet.codeAt outside).isNone = true :=
  ⟨rfl, rfl, rfl⟩

private theorem read_selected (chooseRight : Bool) :
    ((prepared.packet.codeAt (chart chooseRight)).map fun code =>
      (Russell.classifyTotal glueType).value.apply (glueFamily.codes.denote code)) =
      some ((Russell.classifyTotal glueType).value.apply (glueFamily.codes.denote (expected chooseRight))) := by
  let code := (prepared.packet.codeAt (chart chooseRight)).get (by cases chooseRight <;> rfl)
  have same : glueFamily.codes.denote code = glueFamily.codes.denote (expected chooseRight) :=
    (glueFamily.codes.equal_iff _ _).mp (by cases chooseRight <;> rfl)
  have atChart : prepared.packet.codeAt (chart chooseRight) = some code := by cases chooseRight <;> rfl
  rw [atChart]
  exact congrArg (fun read => some ((Russell.classifyTotal glueType).value.apply read)) same

/-- The two exclusive charts select different computations. One
starts in the moving Glue display, the other in the Boolean display
and is packed only after reading its actual computed value. -/
theorem scheduled_members (chooseRight : Bool) :
    (prepared.runAt (chart chooseRight) (covered chooseRight)).value.2.val =
      (Russell.classifyTotal glueType).value.apply (glueFamily.codes.denote (expected chooseRight)) := by
  rw [prepared.terminal_value]
  exact Option.some.inj ((prepared.packet.code_denotes prepared.memberChecks prepared.checked
    _ (covered chooseRight)).symm.trans (read_selected chooseRight))

end Example

end Moving

end NatCubical.Glue.Sections.MixedTemplatePatching
