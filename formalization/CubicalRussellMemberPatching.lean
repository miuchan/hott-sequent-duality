import CubicalRussellChartOverlap

namespace NatCubical.Glue.Sections.RussellMemberPatching

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (RawBox Row terminalLanguage)
open ComposedKanInference (Family Term)
open RussellChartKernel (terminalMap writtenUpper)

variable (template : Family)

/-- Attach a reified upper member to a written type line. Its typing
and agreement are checked only where the line's row is active. -/
structure Payload (d : Nat) where
  row : Row template.context d
  code : template.Code d

structure Packet (d : Nat) where
  cap : template.context.Code d
  rows : List (Payload template d)

private def findOn {row : Type} (guard : row → Dimension d) (rows : List row)
    (sub : CubeSub d e) : Option row :=
  rows.find? fun entry => (GeneratedGuard.face (guard entry)).check sub

namespace Packet

variable {template} (packet : Packet template d)

def raw : RawBox template.context terminalLanguage d :=
  ⟨(), packet.cap, packet.rows.map Payload.row⟩

private def site (entry : Payload template d) : template.context.Code d :=
  template.context.rename entry.row.line (CubeSub.close true)

/-- Check incidence with the upper type and equality of actual member
codes on every overlap, without comparing arbitrary Russell codes. -/
def checkMembers : Bool :=
  packet.rows.all fun left =>
    template.context.equalOn (template.codes.encode left.code) (site left) left.row.guard &&
    packet.rows.all fun right =>
      template.codes.language.equalOn left.code right.code (.meet left.row.guard right.row.guard)

def check : Bool := packet.raw.check (terminalMap template.context) && packet.checkMembers

variable (members : packet.checkMembers = true)

private theorem overlaps (members : packet.checkMembers = true)
    (left right : Payload template d) (inLeft : left ∈ packet.rows)
    (inRight : right ∈ packet.rows) (sub : CubeSub d e)
    (first : (Extent.formula left.row.guard).holds sub)
    (second : (Extent.formula right.row.guard).holds sub) :
    template.restrict (template.codes.denote left.code) sub =
      template.restrict (template.codes.denote right.code) sub := by
  have both : (Extent.formula (.meet left.row.guard right.row.guard)).holds sub := by
    rw [← Extent.formula_intersection]
    exact ⟨first, second⟩
  have pass := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp members left inLeft)).2
  exact (template.codes.language.equalOn_iff _ _ _).mp (List.all_eq_true.mp pass right inRight) sub both

private theorem index_on (members : packet.checkMembers = true)
    (entry : Payload template d) (listed : entry ∈ packet.rows)
    (sub : CubeSub d e) (active : (Extent.formula entry.row.guard).holds sub) :
    template.type.family.projection.apply (template.restrict (template.codes.denote entry.code) sub) =
      template.context.denote (writtenUpper template entry.row sub) := by
  have pass := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp members entry listed)).1
  have index := (template.context.equalOn_iff _ _ _).mp pass sub active
  calc
    _ = template.context.family.restrict (template.context.denote (template.codes.encode entry.code)) sub :=
      (template.type.family.projection.natural _ _).symm.trans
        (congrArg (fun name => template.context.family.restrict name sub) (template.codes.sound _).symm)
    _ = template.context.family.restrict (template.context.denote (site entry)) sub := index
    _ = _ := by
      unfold site writtenUpper
      rw [template.context.rename_denote, template.context.rename_denote, template.context.rename_denote,
        Box.end_restrict]

private def tests (sub : CubeSub d e) (row : Payload template d) : Bool :=
  (GeneratedGuard.face row.row.guard).check sub

/-- The only computation required at a generalized point of the
declared face is the finite row scan and code restriction. -/
def choose (sub : CubeSub d e) : Option (Payload template d) :=
  findOn (fun entry => entry.row.guard) packet.rows sub

def codeAt (sub : CubeSub d e) : Option (template.Code e) :=
  (packet.choose sub).map fun entry => template.codes.rename entry.code sub

variable (checked : RawBox.Checked (terminalMap template.context) packet.raw)

private theorem choose_exact (sub : CubeSub d e) :
    (packet.choose sub).isSome = true ↔ checked.box.extent.holds sub := by
  rw [choose, findOn, List.find?_isSome, checked.extent_exact]
  constructor
  · rintro ⟨entry, listed, onFace⟩
    exact ⟨entry.row, List.mem_map.mpr ⟨entry, listed, rfl⟩, (GeneratedGuard.check_iff _ _).mp onFace⟩
  · rintro ⟨row, listed, onFace⟩
    obtain ⟨entry, included, rfl⟩ := List.mem_map.mp listed
    exact ⟨entry, included, (GeneratedGuard.check_iff _ _).mpr onFace⟩

theorem code_support (sub : CubeSub d e) :
    (packet.codeAt sub).isSome = true ↔ checked.box.extent.holds sub := by
  rw [codeAt, Option.isSome_map]
  exact choose_exact packet checked sub

private def hit (sub : CubeSub d e) (active : checked.box.extent.holds sub) : Payload template d :=
  (packet.choose sub).get ((choose_exact packet checked sub).mpr active)

private theorem hit_found (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    packet.choose sub = some (hit packet checked sub active) :=
  (Option.some_get ((choose_exact packet checked sub).mpr active)).symm

private theorem hit_member (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    hit packet checked sub active ∈ packet.rows :=
  List.mem_of_find?_eq_some (hit_found packet checked sub active)

private theorem hit_active (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    (Extent.formula (hit packet checked sub active).row.guard).holds sub :=
  (GeneratedGuard.check_iff _ _).mp (List.find?_some (p := tests sub) (hit_found packet checked sub active))

private abbrev classify := (Russell.classifyTotal template.type).value

def rowMember (entry : Payload template d) (sub : CubeSub d e) : Russell.decoded.{0}.total.At e :=
  classify.apply (template.restrict (template.codes.denote entry.code) sub)

/-- One partial section of the actual universal decoded-member family,
with support precisely the certified union of the universe rows. -/
def assembled : Partial Russell.decoded.{0}.total checked.box.extent where
  value sub active := rowMember (hit packet checked sub active) sub
  natural sub next active after := by
    let first := hit packet checked sub active
    let second := hit packet checked (sub.thenDo next) after
    refine (classify.natural _ next).trans (congrArg classify.apply ?_)
    refine (template.type.family.total.compose _ sub next).trans ?_
    exact overlaps packet members first second (hit_member packet checked sub active)
      (hit_member packet checked (sub.thenDo next) after) (sub.thenDo next)
      ((Extent.formula first.row.guard).stable (hit_active packet checked sub active) next)
      (hit_active packet checked (sub.thenDo next) after)
  congruent same active after := by
    rename_i e sub next
    let first := hit packet checked sub active
    let second := hit packet checked next after
    apply congrArg classify.apply
    refine (template.type.family.total.congruent _ same).trans ?_
    exact overlaps packet members first second (hit_member packet checked sub active)
      (hit_member packet checked next after) next
      (((Extent.formula first.row.guard).congruent same).mp (hit_active packet checked sub active))
      (hit_active packet checked next after)

theorem assembled_on_row (entry : Payload template d) (listed : entry ∈ packet.rows) (sub : CubeSub d e)
    (visible : (Extent.formula entry.row.guard).holds sub) (active : checked.box.extent.holds sub) :
    (assembled packet members checked).value sub active = rowMember entry sub :=
  congrArg classify.apply (overlaps packet members _ entry (hit_member packet checked sub active)
    listed sub (hit_active packet checked sub active) visible)

/-- Agreement with the declared rows characterizes the assembled
section on the entire support. -/
theorem assembled_unique (other : Partial Russell.decoded.{0}.total checked.box.extent)
    (agrees : ∀ {e} (entry : Payload template d), entry ∈ packet.rows →
      ∀ (sub : CubeSub d e), (Extent.formula entry.row.guard).holds sub →
      ∀ (active : checked.box.extent.holds sub), other.value sub active = rowMember entry sub) :
    other = assembled packet members checked := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro e sub before after
  exact agrees _ (hit_member packet checked sub after) sub (hit_active packet checked sub after) before

theorem code_denotes (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    (packet.codeAt sub).map (fun code => classify.apply (template.codes.denote code)) =
      some ((assembled packet members checked).value sub active) := by
  rw [codeAt, hit_found packet checked sub active]
  exact congrArg (fun read => some (classify.apply read)) (template.codes.rename_denote _ sub)

/-- The partial member is in the literal restriction of the universe
code actually stored by the first graph, including its chosen Kan. -/
theorem assembled_at (stored : RussellChartKernel.Stored template checked)
    (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    ((assembled packet members checked).value sub active).1 = russellUniverse.restrict stored.decoded sub := by
  let entry := hit packet checked sub active
  let value := template.restrict (template.codes.denote entry.code) sub
  have listed : entry.row ∈ packet.raw.rows := List.mem_map.mpr ⟨entry, hit_member packet checked sub active, rfl⟩
  have read := (Russell.classifyTotal template.type).over value
  have atUpper := congrArg template.type.classify.apply
    (index_on packet members entry (hit_member packet checked sub active) sub (hit_active packet checked sub active))
  exact read.trans (atUpper.trans
    (RussellChartKernel.chart_exact template checked entry.row sub listed (hit_active packet checked sub active) stored).symm)


structure Verified where
  coded : RawBox.Checked (terminalMap template.context) packet.raw
  members : packet.checkMembers = true

def verify : Option packet.Verified :=
  if accepted : packet.check = true then
    let tests := Bool.and_eq_true_iff.mp accepted
    some ⟨packet.raw.certify (terminalMap template.context) tests.1, tests.2⟩
  else none

theorem verify_accepted : packet.verify.isSome = true ↔ packet.check = true := by
  unfold verify
  split <;> simp_all

abbrev AtStored (stored : RussellChartKernel.Stored template checked) (sub : CubeSub d e) :=
  {value : Russell.decoded.{0}.total.At e // value.1 = russellUniverse.restrict stored.decoded sub}

variable (fields : ∀ (entry : Payload template d), entry ∈ packet.rows →
  JudgementCompiler.Value template.type.family.total (template.codes.denote entry.code))

/-- Read the actual stored continuation member chosen by the scan.
Its equality certificate assigns the indexed type of the universe result just read. -/
def compileMemberAt (stored : RussellChartKernel.Stored template checked)
    (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    ReadyCuts.Rooted (AtStored packet checked stored sub) :=
  let graph := fields (hit packet checked sub active) (hit_member packet checked sub active)
  graph.compile.lift.{1,0}.map fun computed =>
    let member := classify.apply (template.restrict computed.down.val sub)
    have exactMember := congrArg (fun read => classify.apply (template.restrict read sub)) computed.down.property
    ⟨member, (congrArg Sigma.fst exactMember).trans (assembled_at packet members checked stored sub active)⟩

def executeAt (sub : CubeSub d e) (active : checked.box.extent.holds sub) :=
  ReadyCuts.DynamicCut.run (RussellChartKernel.graph template checked)
    (fun stored => compileMemberAt packet members checked fields stored sub active)

theorem executeAt_exact (sub : CubeSub d e) (active : checked.box.extent.holds sub) :
    (executeAt packet members checked fields sub active).value.2.val =
      (assembled packet members checked).value sub active := by
  rw [(executeAt packet members checked fields sub active).value_exact]
  change (compileMemberAt packet members checked fields (RussellChartKernel.graph template checked).canonical
    sub active).canonical.val = _
  unfold compileMemberAt
  rw [ReadyCuts.Rooted.canonical_map, ReadyCuts.Rooted.canonical_lift]
  exact congrArg (fun read => classify.apply (template.restrict read sub))
    (fields (hit packet checked sub active) (hit_member packet checked sub active)).compile.canonical.property

end Packet


namespace Example

open VertexLabelKernel (Vertex)

private noncomputable abbrev model := MovingFaceGlueInference.glueFamily
private abbrev interval := MovingFaceGlueInference.interval

private def leftParameter : Dimension 3 := .literal 2 true
private def rightParameter : Dimension 3 := .join (.literal 2 true) (.literal 0 false)

private noncomputable def leftTerm : Term model 3 :=
  .compose (leftParameter.subst CubeSub.weaken) (.given (leftParameter, fun v => v 2)) .nil

private noncomputable def rightTerm : Term model 3 :=
  .compose (rightParameter.subst CubeSub.weaken) (.given (rightParameter, fun v => v 2 || !v 0)) .nil

private noncomputable def leftField : model.Field 3 := leftTerm.infer.get (by rfl)
private noncomputable def rightField : model.Field 3 := rightTerm.infer.get (by rfl)

private noncomputable def leftRow : Payload model 3 :=
  ⟨⟨.literal 0 true, .meet (.literal 0 true) (leftParameter.subst CubeSub.weaken)⟩, leftField.code⟩

private noncomputable def rightRow : Payload model 3 :=
  ⟨⟨.literal 1 true, .meet (.literal 0 true) (rightParameter.subst CubeSub.weaken)⟩, rightField.code⟩

private noncomputable def packet : Packet model 3 := ⟨.bottom, [leftRow, rightRow]⟩

private noncomputable def verified : packet.Verified := packet.verify.get (by rfl)

private noncomputable def fields (entry : Payload model 3) (member : entry ∈ packet.rows) :
    JudgementCompiler.Value model.type.family.total (model.codes.denote entry.code) := by
  classical
  have row : entry ∈ [leftRow, rightRow] := member
  have listed : entry = leftRow ∨ entry = rightRow := by
    simpa using row
  by_cases first : entry = leftRow
  · subst entry
    exact leftField.derive
  · have second := listed.resolve_left first
    subst entry
    exact rightField.derive

private def leftName : CubeSub 3 0 := Fin.cases .top (fun _ => .bottom)
private def rightName : CubeSub 3 0 := Fin.cases .bottom (Fin.cases .top (fun _ => .bottom))
private def outside : CubeSub 3 0 := fun _ => .bottom

private def chart (chooseRight : Bool) : CubeSub 3 0 := if chooseRight then rightName else leftName

private theorem covered (chooseRight : Bool) : verified.coded.box.extent.holds (chart chooseRight) :=
  (packet.code_support verified.coded (chart chooseRight)).mp (by cases chooseRight <;> rfl)

private def wanted (chooseRight : Bool) : MovingFaceGlueInference.TableCode 0 :=
  (if chooseRight then .top else .bottom, fun _ => chooseRight)

/-- Each exclusive chart of the union reads its own effective member.
The exterior face is proper, so no value is invented outside it. -/
theorem proper_support : (packet.codeAt leftName).isSome = true ∧
    (packet.codeAt rightName).isSome = true ∧ (packet.codeAt outside).isNone = true := by
  exact ⟨rfl, rfl, rfl⟩

private def writtenLabels : List (Dimension 3 × (Vertex 3 → Bool)) :=
  [(.literal 0 true, fun v => v 2), (.literal 1 true, fun v => v 2 || !v 0)]

def scanLabels (sub : CubeSub 3 0) : Option Bool :=
  (findOn Prod.fst writtenLabels sub).map fun selected =>
    selected.2 (VertexLabelKernel.pre sub Fin.elim0)

#guard scanLabels leftName == some false
#guard scanLabels rightName == some true
#guard (scanLabels outside).isNone

theorem scanLabels_exact (chooseRight : Bool) :
    scanLabels (chart chooseRight) =
      (packet.codeAt (chart chooseRight)).map (fun code => code.2 Fin.elim0) := by
  cases chooseRight <;> rfl

private noncomputable def conflicting : Packet model 3 :=
  ⟨.bottom, [leftRow, { rightRow with code := (rightParameter, fun _ => false) }]⟩

/-- The type lines still agree. Altering a computed label at their
intersection makes the member test reject the packet. -/
theorem overlap_rejected : conflicting.verify = none := rfl

private theorem read_selected (chooseRight : Bool) :
    ((packet.codeAt (chart chooseRight)).map
      (fun code => (Russell.classifyTotal model.type).value.apply (model.codes.denote code))) =
      some ((Russell.classifyTotal model.type).value.apply (model.codes.denote (wanted chooseRight))) := by
  let code := (packet.codeAt (chart chooseRight)).get (by cases chooseRight <;> rfl)
  have same : model.codes.denote code = model.codes.denote (wanted chooseRight) :=
    (model.codes.equal_iff _ _).mp (by cases chooseRight <;> rfl)
  have stored : packet.codeAt (chart chooseRight) = some code := by cases chooseRight <;> rfl
  rw [stored]
  exact congrArg (fun read => some ((Russell.classifyTotal model.type).value.apply read)) same

/-- The actual universe code is stored first. On each exclusive chart
the chosen continuation runs its real Glue composition and returns
a member in the corresponding restricted decoded fibre. -/
theorem scheduled_members (chooseRight : Bool) :
    (packet.executeAt verified.members verified.coded fields (chart chooseRight)
      (covered chooseRight)).value.2.val =
    (Russell.classifyTotal model.type).value.apply (model.codes.denote (wanted chooseRight)) := by
  rw [Packet.executeAt_exact]
  exact Option.some.inj ((packet.code_denotes verified.members verified.coded _ (covered chooseRight)).symm.trans
    (read_selected chooseRight))

end Example

end NatCubical.Glue.Sections.RussellMemberPatching
