import CubicalOpenNamedElimination
import CubicalFinitePartialSystems

namespace NatCubical.Glue.Sections.OpenGlueIntroduction

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap)
open JudgementCompiler (ValueAt)
open ReadyCuts (Process)

/-- A finite presentation of the actual Glue data. The inner face is
computed from the base code and is reflected on every generalized cube. -/
structure Model (context : Presheaf.{0}) (face : Face context) where
  base : Language
  part : Language
  baseOver : Map base.family context
  partOver : Map part.family context
  supported : ∀ {d} (value : part.family.At d), face.holds (partOver.apply value)
  forward : CodedMap part base
  over : ∀ {d} (value : part.family.At d), baseOver.apply (forward.map.apply value) = partOver.apply value
  guard : ∀ {d}, base.Code d → Dimension d
  guard_exact : ∀ {d} (code : base.Code d),
    Extent.atParameter face (baseOver.apply (base.denote code)) = Extent.formula (guard code)

variable {context : Presheaf.{0}} {face : Face context}

abbrev Model.data (model : Model context face) : Data context face :=
  ⟨model.base.family, model.part.family, model.baseOver, model.partOver, model.supported, model.forward.map, model.over⟩

structure Row (part : Language) (d : Nat) where
  guard : Dimension d
  piece : part.Code d

structure Packet (model : Model context face) (d : Nat) where
  base : model.base.Code d
  rows : List (Row model.part d)

namespace Packet

variable {model : Model context face} (packet : Packet model d)

def unionGuard (rows : List (Row model.part d)) : Dimension d :=
  rows.foldr (fun row rest => .join row.guard rest) .bottom

theorem unionGuard_iff (rows : List (Row model.part d)) (sub : CubeSub d e) :
    (Extent.formula (unionGuard rows)).holds sub ↔ ∃ row ∈ rows, (Extent.formula row.guard).holds sub := by
  induction rows with
  | nil =>
    exact ⟨fun invalid => False.elim (Bool.noConfusion invalid), by simp⟩
  | cons row rest ih =>
    change (Extent.formula (.join row.guard (unionGuard rest))).holds sub ↔ _
    rw [← Extent.formula_union]
    change ((Extent.formula row.guard).holds sub ∨ (Extent.formula (unionGuard rest)).holds sub) ↔ _
    simp only [ih, List.mem_cons]
    constructor
    · rintro (here | ⟨other, listed, active⟩)
      · exact ⟨row, Or.inl rfl, here⟩
      · exact ⟨other, Or.inr listed, active⟩
    · rintro ⟨other, rfl | listed, active⟩
      · exact Or.inl active
      · exact Or.inr ⟨other, listed, active⟩

structure Valid : Prop where
  covers : Extent.formula (unionGuard packet.rows) =
    Extent.atParameter face (model.baseOver.apply (model.base.denote packet.base))
  forward : ∀ row ∈ packet.rows, ∀ {e} (sub : CubeSub d e),
    (Extent.formula row.guard).holds sub →
    model.forward.map.apply (model.part.family.restrict (model.part.denote row.piece) sub) =
      model.base.family.restrict (model.base.denote packet.base) sub
  overlap : ∀ first ∈ packet.rows, ∀ next ∈ packet.rows, ∀ {e} (sub : CubeSub d e),
    (Extent.formula first.guard).holds sub → (Extent.formula next.guard).holds sub →
    model.part.family.restrict (model.part.denote first.piece) sub =
      model.part.family.restrict (model.part.denote next.piece) sub

def check : Bool :=
  decide (FaceCharts.canonical (unionGuard packet.rows) = FaceCharts.canonical (model.guard packet.base)) &&
    packet.rows.all (fun row => model.base.equalOn (model.forward.encode row.piece) packet.base row.guard) &&
    packet.rows.all (fun first => packet.rows.all (fun next =>
      model.part.equalOn first.piece next.piece (.meet first.guard next.guard)))

private theorem meet_iff (a b : Dimension d) (sub : CubeSub d e) :
    (Extent.formula (.meet a b)).holds sub ↔ (Extent.formula a).holds sub ∧ (Extent.formula b).holds sub := by
  rw [Extent.formula_holds, Extent.formula_holds, Extent.formula_holds]
  exact iff_of_eq (Bool.and_eq_true _ _)

theorem check_iff : packet.check = true ↔ packet.Valid := by
  unfold check
  simp only [Bool.and_eq_true, decide_eq_true_eq, FaceCharts.canonical_eq_iff, List.all_eq_true,
    Language.equalOn_iff]
  constructor
  · rintro ⟨⟨covers, forward⟩, overlap⟩
    refine ⟨covers.trans (model.guard_exact packet.base).symm, ?_, ?_⟩
    · intro row listed e sub active
      have read := forward row listed sub active
      rw [model.forward.sound, model.forward.map.natural] at read
      exact read
    · intro first inFirst next inNext e sub active after
      exact overlap first inFirst next inNext sub ((meet_iff _ _ sub).mpr ⟨active, after⟩)
  · intro valid
    refine ⟨⟨valid.covers.trans (model.guard_exact packet.base), ?_⟩, ?_⟩
    · intro row listed e sub active
      rw [model.forward.sound, model.forward.map.natural]
      exact valid.forward row listed sub active
    · intro first inFirst next inNext e sub active
      exact valid.overlap first inFirst next inNext sub ((meet_iff _ _ sub).mp active).1 ((meet_iff _ _ sub).mp active).2

theorem Valid.replaceBase {packet : Packet model d} (valid : packet.Valid) {next : model.base.Code d}
    (same : model.base.denote next = model.base.denote packet.base) :
    (Packet.mk next packet.rows : Packet model d).Valid where
  covers := valid.covers.trans (congrArg (fun point => Extent.atParameter face (model.baseOver.apply point)) same.symm)
  forward row listed := by
    intro e sub active
    exact (valid.forward row listed sub active).trans
      (congrArg (fun point => model.base.family.restrict point sub) same.symm)
  overlap := valid.overlap

/-- Each written row is a partial section of the actual native part. -/
def presented (valid : packet.Valid) (actual : ValueAt (model.base.denote packet.base)) :
    FinitePartialSystems.Presentation model.part.family (Extent.atParameter face (model.baseOver.apply actual.val)) where
  count := packet.rows.length
  branch index := Extent.formula (packet.rows.get index).guard
  test index := (GeneratedGuard.face (packet.rows.get index).guard).check
  test_iff index sub := GeneratedGuard.check_iff (.face (packet.rows.get index).guard) sub
  part index :=
    { value := fun sub _ => model.part.family.restrict (model.part.denote (packet.rows.get index).piece) sub
      natural := fun sub after _ _ => model.part.family.compose _ sub after
      congruent := fun same _ _ => model.part.family.congruent _ same }
  covers sub := by
    rw [actual.property, ← valid.covers, unionGuard_iff]
    constructor
    · rintro ⟨row, listed, active⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem listed
      exact ⟨i, active⟩
    · rintro ⟨i, active⟩
      exact ⟨packet.rows.get i, List.get_mem .., active⟩
  agrees sub first next onFirst onNext :=
    valid.overlap _ (List.get_mem ..) _ (List.get_mem ..) sub onFirst onNext

/-- The native Glue introduction retains the actual read as its base
and assembles the separately supplied pieces on the exact inner face. -/
def assemble (valid : packet.Valid) (actual : ValueAt (model.base.denote packet.base)) : model.data.glued.At d :=
  let presentation := packet.presented valid actual
  let wall := presentation.assemble
  ⟨model.baseOver.apply actual.val, {
    base := actual.val
    base_at := rfl
    pieces := wall.value
    natural := wall.natural
    congruent := wall.congruent
    agrees := fun sub active => by
      let row := presentation.pick sub active
      rw [presentation.assemble_on sub active row.val row.property]
      exact (valid.forward _ (List.get_mem ..) sub row.property).trans
        (congrArg (fun value => model.base.family.restrict value sub) actual.property.symm) }⟩

theorem unglue_beta (valid : packet.Valid) (actual : ValueAt (model.base.denote packet.base)) :
    model.data.unglue.apply (packet.assemble valid actual) = actual.val := rfl

theorem piece_beta (valid : packet.Valid) (actual : ValueAt (model.base.denote packet.base))
    (index : Fin packet.rows.length) (sub : CubeSub d e)
    (active : face.holds (context.restrict (model.baseOver.apply actual.val) sub))
    (onRow : (Extent.formula (packet.rows.get index).guard).holds sub) :
    (packet.assemble valid actual).2.pieces sub active =
      model.part.family.restrict (model.part.denote (packet.rows.get index).piece) sub :=
  (packet.presented valid actual).assemble_on sub active index onRow

private def pullRow (row : Row model.part d) (sub : CubeSub d e) : Row model.part e :=
  ⟨row.guard.subst sub, model.part.rename row.piece sub⟩

def reindex (sub : CubeSub d e) : Packet model e :=
  ⟨model.base.rename packet.base sub, packet.rows.map (pullRow · sub)⟩

private theorem pullRow_active (row : Row model.part d) (sub : CubeSub d e) (probe : CubeSub e f) :
    (Extent.formula (pullRow row sub).guard).holds probe ↔ (Extent.formula row.guard).holds (sub.thenDo probe) := by
  change (Extent.formula (row.guard.subst sub)).holds probe ↔ _
  rw [← Extent.formula_pull]

private theorem pullRow_piece (row : Row model.part d) (sub : CubeSub d e) (probe : CubeSub e f) :
    model.part.family.restrict (model.part.denote (pullRow row sub).piece) probe =
      model.part.family.restrict (model.part.denote row.piece) (sub.thenDo probe) :=
  (congrArg (fun value => model.part.family.restrict value probe) (model.part.rename_denote row.piece sub)).trans
    (model.part.family.compose _ _ _)

theorem Valid.reindex {packet : Packet model d} (valid : packet.Valid) (sub : CubeSub d e) :
    (packet.reindex sub).Valid := by
  constructor
  · apply Extent.ext_holds
    intro f probe
    change (Extent.formula (unionGuard (packet.rows.map (pullRow · sub)))).holds probe ↔
      (Extent.atParameter face (model.baseOver.apply (model.base.denote (model.base.rename packet.base sub)))).holds probe
    rw [model.base.rename_denote, ← model.baseOver.natural, Extent.at_restrict, ← valid.covers]
    change _ ↔ (Extent.formula (unionGuard packet.rows)).holds (sub.thenDo probe)
    rw [unionGuard_iff, unionGuard_iff]
    constructor
    · rintro ⟨row, listed, active⟩
      obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
      exact ⟨old, mem, (pullRow_active old sub probe).mp active⟩
    · rintro ⟨old, listed, active⟩
      exact ⟨pullRow old sub, List.mem_map.mpr ⟨old, listed, rfl⟩, (pullRow_active old sub probe).mpr active⟩
  · intro row listed f probe active
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
    change model.forward.map.apply (model.part.family.restrict
      (model.part.denote (pullRow old sub).piece) probe) =
      model.base.family.restrict (model.base.denote (model.base.rename packet.base sub)) probe
    rw [pullRow_piece, model.base.rename_denote, model.base.family.compose]
    exact valid.forward old mem _ ((pullRow_active old sub probe).mp active)
  · intro first listedFirst next listedNext f probe onFirst onNext
    obtain ⟨first, memFirst, rfl⟩ := List.mem_map.mp listedFirst
    obtain ⟨next, memNext, rfl⟩ := List.mem_map.mp listedNext
    rw [pullRow_piece, pullRow_piece]
    exact valid.overlap first memFirst next memNext _
      ((pullRow_active first sub probe).mp onFirst) ((pullRow_active next sub probe).mp onNext)

/-- Rechecking may use another base code for the restricted member.
The assembled native Glue member is unchanged by that recoding. -/
theorem assemble_reindex (sub : CubeSub d e) {next : model.base.Code e}
    (valid : packet.Valid) (actual : ValueAt (model.base.denote packet.base))
    (fresh : ValueAt (model.base.denote next))
    (same : fresh.val = model.base.family.restrict actual.val sub)
    (newValid : (Packet.mk next (packet.reindex sub).rows : Packet model e).Valid) :
    (Packet.mk next (packet.reindex sub).rows : Packet model e).assemble newValid fresh =
      model.data.glued.restrict (packet.assemble valid actual) sub := by
  let rebuilt : Packet model e := ⟨next, (packet.reindex sub).rows⟩
  have sameSite : model.baseOver.apply fresh.val = context.restrict (model.baseOver.apply actual.val) sub :=
    (congrArg model.baseOver.apply same).trans (model.baseOver.natural _ _).symm
  refine Sigma.ext sameSite (Data.Value.heq_components sameSite same ?_)
  intro f probe opened restricted
  let chosen := (rebuilt.presented newValid fresh).pick probe opened
  have enumerated : rebuilt.rows.get chosen.val ∈ (packet.reindex sub).rows := List.get_mem ..
  obtain ⟨row, listed, equal⟩ := List.mem_map.mp enumerated
  obtain ⟨old, rfl⟩ := List.get_of_mem listed
  have onNew : (Extent.formula (pullRow (packet.rows.get old) sub).guard).holds probe :=
    equal.symm ▸ chosen.property
  have onOld := (pullRow_active (packet.rows.get old) sub probe).mp onNew
  change (rebuilt.assemble newValid fresh).2.pieces probe opened =
    (packet.assemble valid actual).2.pieces (sub.thenDo probe) _
  rw [rebuilt.piece_beta newValid fresh chosen.val probe opened chosen.property, ← equal, pullRow_piece]
  exact (packet.piece_beta valid actual old _ _ onOld).symm

end Packet

/-- A base observation is taken from an actual earlier computation. -/
abbrev Stored (model : Model context face) (d : Nat) :=
  (code : model.base.Code d) × ValueAt (model.base.denote code)

def execute {model : Model context face} (producer : Process.{0,0} (Option (Stored model d)))
    (rows : List (Row model.part d)) : Process.{0,0} (Option (model.data.glued.At d)) :=
  producer.checkedBind fun observed =>
    let packet : Packet model d := ⟨observed.1, rows⟩
    if accepted : packet.check = true then
      .done (some (packet.assemble (packet.check_iff.mp accepted) observed.2))
    else .done none

theorem execute_exact {model : Model context face} (producer : Process.{0,0} (Option (Stored model d)))
    (rows : List (Row model.part d)) {observed : Stored model d} (read : producer.run = some observed)
    (valid : (Packet.mk observed.1 rows : Packet model d).Valid) :
    (execute producer rows).run = some ((Packet.mk observed.1 rows : Packet model d).assemble valid observed.2) := by
  let packet : Packet model d := ⟨observed.1, rows⟩
  have ok := packet.check_iff.mpr valid
  rw [Process.run_exact, execute, Process.result_checkedBind, ← Process.run_exact, read]
  change (if ok : packet.check = true then _ else _ : Process (Option (model.data.glued.At d))).result = _
  rw [dite_eq_left ok]
  rfl

theorem execute_beta {model : Model context face} (producer : Process.{0,0} (Option (Stored model d)))
    (rows : List (Row model.part d)) {observed : Stored model d} (read : producer.run = some observed)
    (valid : (Packet.mk observed.1 rows : Packet model d).Valid) :
    ∃ value, (execute producer rows).run = some value ∧ model.data.unglue.apply value = observed.2.val :=
  ⟨_, execute_exact producer rows read valid, rfl⟩

/-- If the ordinary producer is rechecked with the restricted actual
reading, Glue introduction returns the restriction of its entire
native member, including the assembled partial section. -/
theorem execute_recheck {model : Model context face}
    (first : Process.{0,0} (Option (Stored model d))) (next : Process.{0,0} (Option (Stored model e)))
    (sub : CubeSub d e) (rows : List (Row model.part d)) {old : Stored model d} {fresh : Stored model e}
    (read : first.run = some old) (readNext : next.run = some fresh)
    (same : fresh.2.val = model.base.family.restrict old.2.val sub)
    (valid : (Packet.mk old.1 rows : Packet model d).Valid) :
    ∃ value : model.data.glued.At d, (execute first rows).run = some value ∧
      (execute next ((Packet.mk old.1 rows : Packet model d).reindex sub).rows).run =
        some (model.data.glued.restrict value sub) := by
  let packet : Packet model d := ⟨old.1, rows⟩
  have recoded : model.base.denote fresh.1 = model.base.denote (model.base.rename old.1 sub) :=
    fresh.2.property.symm.trans (same.trans
      ((congrArg (fun value => model.base.family.restrict value sub) old.2.property).trans
        (model.base.rename_denote _ _).symm))
  let rebuilt := (valid.reindex sub).replaceBase recoded
  refine ⟨packet.assemble valid old.2, execute_exact first rows read valid, ?_⟩
  exact (execute_exact next (packet.reindex sub).rows readNext rebuilt).trans
    (congrArg some (packet.assemble_reindex sub valid old.2 fresh.2 same rebuilt))

namespace MovingGlue

open MovingFaceGlueInference (stage inner interval data part base baseCodes glueCodes glueFamily inverse)
open VertexLabelKernel (Vertex)
open OpenDependentResult (Motive)
open OpenNamedElimination (Result)
open OpenNamedElimination.MovingGlue (targetMotive native native_returns_actual_base)

structure PartCode (d : Nat) where
  site : Dimension d
  supported : inner.holds (interval.denote site)
  labels : Vertex d → Fin 2

private noncomputable def partDenote (code : PartCode d) : part.family.total.At d :=
  ⟨⟨interval.denote code.site, code.supported⟩, code.labels⟩

private def partRename (code : PartCode d) (sub : CubeSub d e) : PartCode e :=
  ⟨code.site.subst sub, inner.stable code.supported sub, (VertexLabelKernel.language (Fin 2)).rename code.labels sub⟩

private def partEqual (left right : PartCode d) : Bool :=
  interval.equal left.site right.site &&
    (VertexLabelKernel.language (Fin 2)).equal left.labels right.labels

private theorem partEqual_iff (left right : PartCode d) :
    partEqual left right = true ↔ partDenote left = partDenote right := by
  unfold partEqual
  rw [Bool.and_eq_true, interval.equal_iff, (VertexLabelKernel.language (Fin 2)).equal_iff]
  constructor
  · rintro ⟨site, labels⟩
    exact Sigma.ext (Subtype.ext site) (heq_of_eq (congrArg Sigma.snd labels))
  · intro same
    exact ⟨congrArg (fun point : part.family.total.At d => point.1.val) same,
      Sigma.ext rfl (heq_of_eq (congrArg (fun point : part.family.total.At d => point.2) same))⟩

noncomputable abbrev partLanguage : Language where
  family := part.family.total
  Code := PartCode
  denote := partDenote
  rename := partRename
  rename_denote _ _ := rfl
  equal := partEqual
  equal_iff := partEqual_iff
  derivation code := .given (partDenote code)

noncomputable def model : Model stage inner where
  base := baseCodes.language
  part := partLanguage
  baseOver := data.baseOver
  partOver := data.partOver
  supported := data.supported
  forward :=
    { map := data.forward
      encode := fun code => (code.site, fun vertex => (code.labels vertex).val == 0)
      sound := fun _ => rfl }
  over := data.over
  guard := Prod.fst
  guard_exact code := by
    apply Extent.ext_holds
    intro e sub
    rfl

private def positive : Dimension 1 := .literal 0 true
private def negative : Dimension 1 := .literal 0 false

private def rows : List (Row model.part 1) :=
  [⟨negative, ⟨.top, rfl, fun _ => 1⟩⟩, ⟨positive, ⟨.top, rfl, fun _ => 0⟩⟩]

private def wrongRows : List (Row model.part 1) :=
  [⟨negative, ⟨.top, rfl, fun _ => 0⟩⟩, ⟨positive, ⟨.top, rfl, fun _ => 0⟩⟩]

open OpenNamedComposition.MovingGlue (selectedMotive environment written)

private noncomputable def actual
    (result : Result selectedMotive targetMotive d) : Stored model d := by
  let endpoint := (base.family.reindexFamilyMap glueCodes.projection.map).value
  refine ⟨result.code.source.source, ⟨endpoint.apply result.project, ?_⟩⟩
  have lift := NamedKernelPullback.denotesSource (Motive.named result.input.upperStored) targetMotive.codes result.code
  have atCode : targetMotive.codes.denote result.code.source = result.project :=
    lift.symm.trans (congrArg
      (targetMotive.type.family.reindexFamilyMap (nameMap result.input.upperStored.val)).value.apply
      result.member.property.symm)
  exact (congrArg endpoint.apply atCode).symm.trans
    (NamedKernelPullback.denotesSource glueCodes.projection baseCodes result.code.source)

noncomputable def producer : Process.{0,0} (Option (Stored model 1)) :=
  (OpenNamedElimination.execute native OpenNamedComposition.MovingGlue.source environment CubeSub.identity).checkedBind
    fun result => .done (some (actual result))

private noncomputable def writtenPacket : Packet model 1 := ⟨written.2.source.source, rows⟩

theorem written_accepts : writtenPacket.check = true := rfl

theorem incomplete_rejected : (Packet.mk writtenPacket.base [rows[0]] : Packet model 1).check = false := rfl

theorem wrong_piece_rejected : (Packet.mk writtenPacket.base wrongRows : Packet model 1).check = false := rfl

theorem proper_inner_face : ¬ inner.holds (model.baseOver.apply (model.base.denote writtenPacket.base)) := by
  intro held
  have atId : (Extent.atParameter inner (model.baseOver.apply (model.base.denote writtenPacket.base))).holds
      CubeSub.identity := inner.stable held CubeSub.identity
  rw [model.guard_exact] at atId
  exact Bool.noConfusion atId

private theorem producer_observed :
    ∃ observed : Stored model 1, producer.run = some observed ∧ observed.2.val = baseCodes.denote writtenPacket.base := by
  obtain ⟨result, ran, exactBase⟩ := Option.map_eq_some_iff.mp native_returns_actual_base
  refine ⟨actual result, ?_, exactBase⟩
  rw [Process.run_exact, producer, Process.result_checkedBind, ← Process.run_exact, ran]
  rfl

private theorem checked_observation (observed : Stored model 1)
    (read : observed.2.val = baseCodes.denote writtenPacket.base) :
    (Packet.mk observed.1 rows : Packet model 1).Valid :=
  (writtenPacket.check_iff.mp written_accepts).replaceBase (observed.2.property.symm.trans read)

theorem native_introduction :
    ∃ output : model.data.glued.At 1,
      (execute producer rows).run = some output ∧
      model.data.unglue.apply output = baseCodes.denote writtenPacket.base ∧
      output = glueCodes.denote writtenPacket.base := by
  obtain ⟨observed, ran, exactBase⟩ := producer_observed
  obtain ⟨output, checked, returned⟩ := execute_beta producer rows ran (checked_observation observed exactBase)
  exact ⟨output, checked, returned.trans exactBase,
    ProperFaceGlueKernel.unglue_injective inverse (returned.trans exactBase)⟩

/-- The written pieces read back both on the negative and positive
closed faces of the proper inner face. -/
theorem native_partial_values :
    ∃ output : model.data.glued.At 1, (execute producer rows).run = some output ∧
      ∃ (negativeOpen : inner.holds (stage.restrict output.1 (CubeSub.close false)))
        (positiveOpen : inner.holds (stage.restrict output.1 (CubeSub.close true))),
        (output.2.pieces (CubeSub.close false) negativeOpen).2 Fin.elim0 = (1 : Fin 2) ∧
        (output.2.pieces (CubeSub.close true) positiveOpen).2 Fin.elim0 = (0 : Fin 2) := by
  obtain ⟨observed, ran, exactBase⟩ := producer_observed
  let packet : Packet model 1 := ⟨observed.1, rows⟩
  let valid := checked_observation observed exactBase
  let presentation := packet.presented valid observed.2
  let left : Fin packet.rows.length := ⟨0, by change 0 < 2; decide⟩
  let right : Fin packet.rows.length := ⟨1, by change 1 < 2; decide⟩
  have onLeft := (presentation.covers (CubeSub.close false)).mpr ⟨left, rfl⟩
  have onRight := (presentation.covers (CubeSub.close true)).mpr ⟨right, rfl⟩
  exact ⟨packet.assemble valid observed.2, execute_exact producer rows ran valid, onLeft, onRight,
    congrArg (fun value : model.part.family.At 0 => value.2 Fin.elim0)
      (packet.piece_beta valid observed.2 left (CubeSub.close false) onLeft rfl),
    congrArg (fun value : model.part.family.At 0 => value.2 Fin.elim0)
      (packet.piece_beta valid observed.2 right (CubeSub.close true) onRight rfl)⟩

private def reverse : CubeSub 1 1 := fun name => .literal name false

private noncomputable def reversedProducer : Process.{0,0} (Option (Stored model 1)) :=
  let source := OpenNamedComposition.MovingGlue.source.reindex (CubeSub.identity : CubeSub 1 1)
  let context : ComposedKanInference.NestedSystems.OpenPrograms.Environment [glueFamily] 2 :=
    environment.reindex (CubeSub.identity : CubeSub 1 1).lift
  (OpenNamedElimination.execute native source context reverse).checkedBind fun result => .done (some (actual result))

theorem native_reversal :
    ∃ output : model.data.glued.At 1,
      (execute producer rows).run = some output ∧
      (execute reversedProducer (writtenPacket.reindex reverse).rows).run =
        some (model.data.glued.restrict output reverse) := by
  obtain ⟨observed, ran, exactBase⟩ := producer_observed
  obtain ⟨_, reversed, _, ranNext, _, exactNext⟩ := OpenNamedElimination.MovingGlue.native_reversal
  have prepared : reversedProducer.run = some (actual reversed) := by
    rw [Process.run_exact, reversedProducer, Process.result_checkedBind, ← Process.run_exact]
    erw [ranNext]
    rfl
  have same : (actual reversed).2.val = model.base.family.restrict observed.2.val reverse :=
    exactNext.trans (congrArg (fun member => model.base.family.restrict member reverse) exactBase.symm)
  exact execute_recheck producer reversedProducer reverse rows ran prepared same (checked_observation observed exactBase)

/-- The existing moving Glue kernel can consume the introduced member.
Here the forward map is injective, so the verified base code also
reifies the whole Glue member after checking the written pieces. -/
abbrev Reified (d : Nat) := (code : glueFamily.Code d) × ValueAt (glueCodes.denote code)

noncomputable def executeReified (baseTerm : Process.{0,0} (Option (Stored model d)))
    (pieces : List (Row model.part d)) : Process.{0,0} (Option (Reified d)) :=
  baseTerm.checkedBind fun observed =>
    let packet : Packet model d := ⟨observed.1, pieces⟩
    if accepted : packet.check = true then
      let introduced := packet.assemble (packet.check_iff.mp accepted) observed.2
      .done (some ⟨observed.1, ⟨introduced,
        ProperFaceGlueKernel.unglue_injective inverse observed.2.property⟩⟩)
    else .done none

theorem executeReified_exact (baseTerm : Process.{0,0} (Option (Stored model d)))
    (pieces : List (Row model.part d)) :
    (executeReified baseTerm pieces).run.map (fun output => output.2.val) =
      (execute baseTerm pieces).run := by
  rw [Process.run_exact, Process.run_exact, executeReified, execute,
    Process.result_checkedBind, Process.result_checkedBind]
  cases baseTerm.result with
  | none => rfl
  | some observed =>
    let packet : Packet model d := ⟨observed.1, pieces⟩
    by_cases accepted : packet.check = true
    · change ((if h : packet.check = true then _ else _ : Process (Option (Reified d))).result.map _) =
        (if h : packet.check = true then _ else _ : Process (Option (model.data.glued.At d))).result
      rw [dite_eq_left accepted, dite_eq_left accepted]
      rfl
    · change ((if h : packet.check = true then _ else _ : Process (Option (Reified d))).result.map _) =
        (if h : packet.check = true then _ else _ : Process (Option (model.data.glued.At d))).result
      rw [dite_eq_right accepted, dite_eq_right accepted]
      rfl

theorem runtime_reified :
    ∃ output : Reified 1, (executeReified producer rows).run = some output ∧
      output.2.val = glueCodes.denote writtenPacket.base := by
  obtain ⟨nativeValue, ran, _, represented⟩ := native_introduction
  obtain ⟨output, read, same⟩ := Option.map_eq_some_iff.mp
    ((executeReified_exact producer rows).trans ran)
  exact ⟨output, read, same.trans represented⟩

end MovingGlue

end NatCubical.Glue.Sections.OpenGlueIntroduction
