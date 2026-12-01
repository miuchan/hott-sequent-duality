import CubicalRussellChartKernel
import CubicalRussellIsoPathReindex

namespace NatCubical.Glue.Sections.RussellChartOverlap

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (RawBox Row CodedMap Language terminalLanguage)
open ComposedKanInference (Family Term)
open ScheduledRussellProducts (Small)
open RussellChartKernel (terminalMap familyAt writtenUpper predicted)

structure Chart {template : Family} (raw : RawBox template.context terminalLanguage d) (e : Nat) where
  row : Row template.context d
  name : CubeSub d e
  listed : row ∈ raw.rows
  active : (Extent.formula row.guard).holds name

namespace Chart

variable {template : Family} {raw : RawBox template.context terminalLanguage d}

def restrict (chart : Chart raw e) (sub : CubeSub e f) : Chart raw f :=
  ⟨chart.row, chart.name.thenDo sub, chart.listed, (Extent.formula chart.row.guard).stable chart.active sub⟩

variable (checked : RawBox.Checked (terminalMap template.context) raw)

def family (chart : Chart raw e) (stored : RussellChartKernel.Stored template checked) : Family :=
  familyAt template checked chart.row chart.name chart.listed chart.active stored

/-- Successive chart restrictions retain the whole selected code, with
its actual restrictions and chosen Kan structure. -/
theorem family_restrict (chart : Chart raw e) (sub : CubeSub e f)
    (stored : RussellChartKernel.Stored template checked) :
    (chart.family checked stored).type.reindex (cubeMap sub) = ((chart.restrict sub).family checked stored).type := by
  change (stored.decoded.reindex (cubeMap chart.name)).reindex (cubeMap sub) =
    stored.decoded.reindex (cubeMap (chart.name.thenDo sub))
  exact (stored.decoded.reindex_compose (cubeMap chart.name) (cubeMap sub)).trans
    (congrArg stored.decoded.reindex (cubeMap_compose chart.name sub).symm)

/-- Two independently obtained chart codes agree on a common
restriction, even if the composite signed maps are only equivalent. -/
theorem overlap (left : Chart raw e) (right : Chart raw f)
    (first : CubeSub e g) (next : CubeSub f g)
    (same : CubeEquivalent (left.name.thenDo first) (right.name.thenDo next))
    (stored : RussellChartKernel.Stored template checked) :
    (left.family checked stored).type.reindex (cubeMap first) =
      (right.family checked stored).type.reindex (cubeMap next) := by
  refine (family_restrict checked left first stored).trans ?_
  refine Eq.trans ?_ (family_restrict checked right next stored).symm
  exact congrArg stored.decoded.reindex (cubeMap_congruent same)

/-- The overlap identification can be used as an explicit relative
isomorphism, preserving both directions of the chosen composition. -/
def overlapIso (left : Chart raw e) (right : Chart raw f)
    (first : CubeSub e g) (next : CubeSub f g)
    (same : CubeEquivalent (left.name.thenDo first) (right.name.thenDo next))
    (stored : RussellChartKernel.Stored template checked) :
    FibrantIso ((left.family checked stored).type.reindex (cubeMap first))
      ((right.family checked stored).type.reindex (cubeMap next)) :=
  let before := (left.family checked stored).type.reindex (cubeMap first)
  cast (congrArg (fun after => FibrantIso before after) (overlap checked left right first next same stored))
    (FibrantIso.identity before)

def upper (chart : Chart raw e) : template.context.Code e := writtenUpper template chart.row chart.name

private theorem upper_reads (chart : Chart raw e) :
    template.context.denote chart.upper =
      template.context.family.restrict (checked.box.side.value chart.name
        ((checked.extent_exact chart.name).mpr ⟨chart.row, chart.listed, chart.active⟩)) (CubeSub.close true) := by
  change template.context.denote (writtenUpper template chart.row chart.name) = _
  unfold writtenUpper
  rw [template.context.rename_denote, template.context.rename_denote]
  exact congrArg (fun member => template.context.family.restrict member (CubeSub.close true))
    (checked.row_exact chart.name _ chart.row chart.listed chart.active).symm

/-- The written upper names already agree in the input language on an
overlap. The comparison uses coherence of the entire written lines. -/
theorem upper_agrees (checked : RawBox.Checked (terminalMap template.context) raw)
    (left right : Chart raw e) (same : CubeEquivalent left.name right.name) :
    template.context.denote left.upper = template.context.denote right.upper := by
  exact (upper_reads checked left).trans
    ((congrArg (fun value => template.context.family.restrict value (CubeSub.close true))
        (checked.box.side.congruent same _ _)).trans (upper_reads checked right).symm)

def nameMap (chart : Chart raw e) : CodedMap (NamedKernelPullback.cubeLanguage e) template.context :=
  NamedKernelPullback.namedMap chart.upper (template.context.denote chart.upper) rfl

/-- Check an old pair in the other chart's presentation. Its parameter
and old member codes are retained, and the incidence test succeeds. -/
def recheck (left right : Chart raw e)
    (code : NamedKernelPullback.PullCode left.nameMap template.codes f) :
    Option (NamedKernelPullback.PullCode right.nameMap template.codes f) :=
  NamedKernelPullback.checkPair right.nameMap template.codes code.site code.source

theorem recheck_accepts (checked : RawBox.Checked (terminalMap template.context) raw)
    (left right : Chart raw e) (same : CubeEquivalent left.name right.name)
    (code : NamedKernelPullback.PullCode left.nameMap template.codes f) :
    ∃ next, recheck left right code = some next ∧ next.site = code.site ∧ next.source = code.source := by
  have named : left.nameMap.map = right.nameMap.map :=
    congrArg NatCubical.Glue.Sections.nameMap (upper_agrees checked left right same)
  have rightAt : template.type.family.projection.apply (template.codes.denote code.source) =
      right.nameMap.map.apply ((NamedKernelPullback.cubeLanguage e).denote code.site) :=
    code.over.trans (congrArg (fun map => map.apply ((NamedKernelPullback.cubeLanguage e).denote code.site)) named)
  have passes : template.context.equal (template.codes.encode code.source) (right.nameMap.encode code.site) = true :=
    (template.context.equal_iff _ _).mpr
      ((template.codes.sound _).trans (rightAt.trans (right.nameMap.sound _).symm))
  refine ⟨⟨code.site, code.source, rightAt⟩, ?_, rfl, rfl⟩
  change NamedKernelPullback.checkPair right.nameMap template.codes code.site code.source = _
  unfold NamedKernelPullback.checkPair
  rw [dite_eq_left passes]

/-- A successful recheck preserves the actual member projected from
either presentation to the template. -/
theorem recheck_projects (checked : RawBox.Checked (terminalMap template.context) raw)
    (left right : Chart raw e) (same : CubeEquivalent left.name right.name)
    (code : NamedKernelPullback.PullCode left.nameMap template.codes f)
    (result : NamedKernelPullback.PullCode right.nameMap template.codes f)
    (accepted : recheck left right code = some result) :
    (template.type.family.reindexFamilyMap left.nameMap.map).value.apply
        ((NamedKernelPullback.pullCodes left.nameMap template.codes).denote code) =
      (template.type.family.reindexFamilyMap right.nameMap.map).value.apply
        ((NamedKernelPullback.pullCodes right.nameMap template.codes).denote result) := by
  obtain ⟨returned, found, _, retained⟩ := recheck_accepts checked left right same code
  have identify : returned = result := Option.some.inj (found.symm.trans accepted)
  subst result
  have original := (template.type.family.reindexLift left.nameMap.map).lift_value
    ((NamedKernelPullback.cubeLanguage e).denote code.site) (template.codes.denote code.source) code.over
  have corresponding := (template.type.family.reindexLift right.nameMap.map).lift_value
    ((NamedKernelPullback.cubeLanguage e).denote returned.site) (template.codes.denote returned.source) returned.over
  exact original.trans ((congrArg template.codes.denote retained.symm).trans corresponding.symm)

end Chart


namespace Example

open VertexLabelKernel (Vertex pre)
open NamedKernelPullback (pullFamily)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 2

private abbrev interval := MovingFaceGlueInference.interval

private def grading : CodedMap interval (VertexLabelKernel.language Bool) where
  map :=
    { apply := fun shape =>
        ⟨(), Quot.lift (fun sub : CubeSub 1 _ => fun v => VertexLabelKernel.evaluate v (sub 0))
          (fun _ _ same => funext fun v => congrFun (VertexLabelKernel.pre_congruent same v) 0) shape⟩
      natural := by
        intro d e parameter sub
        induction parameter using Quot.ind with
        | mk name =>
          apply Sigma.ext (Unit.ext _ _)
          exact heq_of_eq (funext fun v => (VertexLabelKernel.evaluate_subst (name 0) sub v).symm) }
  encode code v := VertexLabelKernel.evaluate v code
  sound _ := rfl

private noncomputable abbrev model := pullFamily (VertexLabelPathKernel.tailFamily fallback) grading

private def leftRow : Row interval 3 :=
  ⟨.literal 0 true, .meet (.literal 0 true) (.literal 3 true)⟩

private def rightRow : Row interval 3 :=
  ⟨.literal 1 true, .meet (.literal 0 true) (.join (.literal 3 true) (.literal 1 false))⟩

private def program : RawBox interval terminalLanguage 3 := ⟨(), .bottom, [leftRow, rightRow]⟩

#guard program.check (terminalMap interval)

private def checked : RawBox.Checked (terminalMap interval) program :=
  program.certify (terminalMap interval) (by rfl)

private def leftName : CubeSub 3 2 := Fin.cases .top (fun first => .literal first true)
private def rightName : CubeSub 3 2 := Fin.cases (.literal 0 true) (Fin.cases .top (fun _ => .literal 1 true))
private def common : CubeSub 2 1 := Fin.cases .top (fun _ => .literal 0 true)

private def left : Chart (template := model) program 2 :=
  ⟨leftRow, leftName, List.Mem.head _, (Extent.formula_holds _ _).mpr rfl⟩

private def right : Chart (template := model) program 2 :=
  ⟨rightRow, rightName, List.Mem.tail _ (List.Mem.head _), (Extent.formula_holds _ _).mpr rfl⟩

private theorem sameChart : CubeEquivalent (left.name.thenDo common) (right.name.thenDo common) := by
  intro i valuation
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

/-- The charts overlap in a free coordinate. The two whole decoded
kernels restrict to the same selected Russell type there. -/
theorem moving_overlap (stored : RussellChartKernel.Stored model checked) :
    (left.family checked stored).type.reindex (cubeMap common) =
      (right.family checked stored).type.reindex (cubeMap common) :=
  Chart.overlap checked left right common common sameChart stored

private def leftOnly : Chart (template := model) program 0 :=
  ⟨leftRow, Fin.cases .top (fun _ => .bottom), List.Mem.head _, (Extent.formula_holds _ _).mpr rfl⟩

private def rightOnly : Chart (template := model) program 0 :=
  ⟨rightRow, Fin.cases .bottom (Fin.cases .top (fun _ => .bottom)),
    List.Mem.tail _ (List.Mem.head _), (Extent.formula_holds _ _).mpr rfl⟩

/-- Away from the overlap the actual universe output varies: one
closed chart has a subsingleton fibre, and the other has distinct members. -/
theorem distinct_closed_fibres (stored : RussellChartKernel.Stored model checked) :
    ((leftOnly.family checked stored).type).family.fibre (genericCube 0) ≠
      ((rightOnly.family checked stored).type).family.fibre (genericCube 0) := by
  have leftEq := RussellChartKernel.chart_exact model checked leftOnly.row leftOnly.name
    leftOnly.listed leftOnly.active stored
  have rightEq := RussellChartKernel.chart_exact model checked rightOnly.row rightOnly.name
    rightOnly.listed rightOnly.active stored
  change (stored.decoded.reindex (cubeMap leftOnly.name)).family.fibre (genericCube 0) ≠
    (stored.decoded.reindex (cubeMap rightOnly.name)).family.fibre (genericCube 0)
  rw [leftEq, rightEq]
  change (Vertex 0 → Fin 1) ≠ (Vertex 0 → Fin 3)
  intro same
  have one : Subsingleton (Vertex 0 → Fin 1) := ⟨fun first next =>
    funext fun v => Fin.eq_of_val_eq (by
      have a := (first v).isLt
      have b := (next v).isLt
      omega)⟩
  letI : Subsingleton (Vertex 0 → Fin 3) := same ▸ one
  have collapse := Subsingleton.elim (fun _ : Vertex 0 => (0 : Fin 3)) (fun _ => (1 : Fin 3))
  have impossible := congrFun collapse Fin.elim0
  exact (by decide : (0 : Fin 3) ≠ 1) impossible


private noncomputable abbrev labels := VertexLabelSigmaKernel.tail Grade fallback
private abbrev labelCodes := VertexLabelSigmaKernel.tailCodes Grade fallback

private noncomputable def commonChart (chooseRight : Bool) : Chart (template := model) program 1 :=
  if chooseRight then right.restrict common else left.restrict common

private noncomputable abbrev localFamily (chooseRight : Bool) : Family :=
  predicted model (commonChart chooseRight).row (commonChart chooseRight).name

private def line : CubeSub 1 2 := fun _ => .literal 0 true

private def label (grade : Bool) : Sigma Grade :=
  match grade with
  | false => ⟨false, 0⟩
  | true => ⟨true, 1⟩

private noncomputable def written (chooseRight : Bool) : Option (Term (localFamily chooseRight) 1) :=
  let chart := commonChart chooseRight
  (NamedKernelPullback.checkPair grading labelCodes .bottom (fun _ => label false)).bind fun oldCap =>
  (NamedKernelPullback.checkPair grading labelCodes (.literal 0 true) (fun v => label (v 0))).bind fun oldSide =>
  (NamedKernelPullback.checkPair chart.nameMap model.codes (fun _ => .bottom) oldCap).bind fun cap =>
  (NamedKernelPullback.checkPair chart.nameMap model.codes line oldSide).map fun side =>
    .compose line (.given cap) (.cons (.literal 0 true) (.given side) .nil)

private noncomputable def continuation (chooseRight : Bool) : Term (localFamily chooseRight) 1 :=
  (written chooseRight).get (by cases chooseRight <;> rfl)

private noncomputable def field (chooseRight : Bool) : (localFamily chooseRight).Field 1 :=
  (continuation chooseRight).infer.get (by cases chooseRight <;> rfl)

private def expected (v : Vertex 1) : Sigma Grade := ⟨true, if v 0 then 1 else 2⟩

private theorem field_labels (chooseRight : Bool) (v : Vertex 1) :
    (field chooseRight).code.source.source v = expected v := by
  have position : v = (fun _ => v 0) := funext (fun i => Fin.cases rfl (fun rest => rest.elim0) i)
  conv => lhs; rw [position]
  unfold expected
  cases chooseRight <;> cases v 0 <;> rfl

private noncomputable def executed (chooseRight : Bool) :=
  let chart := commonChart chooseRight
  RussellChartKernel.execute model checked chart.row chart.name chart.listed chart.active (continuation chooseRight)

private noncomputable def projected (chooseRight : Bool) (stored : RussellChartKernel.Stored model checked)
    (output : ((commonChart chooseRight).family checked stored).At 1) : labels.family.total.At 1 :=
  let chart := commonChart chooseRight
  let member := RussellChartKernel.project model checked chart.row chart.name chart.listed chart.active stored output
  (labels.family.reindexFamilyMap grading.map).value.apply member

private theorem packed_output (chooseRight : Bool) :
    let chart := commonChart chooseRight
    let piece := (localFamily chooseRight).codes.denote (field chooseRight).code
    let member := (model.type.family.reindexFamilyMap
      (nameMap (model.context.denote chart.upper))).value.apply piece
    (labels.family.reindexFamilyMap grading.map).value.apply member =
      (VertexLabelSigmaKernel.decode Grade).apply ⟨(), expected⟩ := by
  let chart := commonChart chooseRight
  let code : NamedKernelPullback.PullCode chart.nameMap model.codes 1 := (field chooseRight).code
  let original : NamedKernelPullback.PullCode grading labelCodes 1 := code.source
  have outer := (model.type.family.reindexLift chart.nameMap.map).lift_value
    ((NamedKernelPullback.cubeLanguage 1).denote code.site) (model.codes.denote code.source) code.over
  have inner := (labels.family.reindexLift grading.map).lift_value
    (interval.denote original.site) (labelCodes.denote original.source) original.over
  exact (congrArg (labels.family.reindexFamilyMap grading.map).value.apply outer).trans
    (inner.trans (congrArg (fun table => (VertexLabelSigmaKernel.decode Grade).apply ⟨(), table⟩)
      (funext (field_labels chooseRight))))

/-- Either accepted row can supply the dependent continuation. After
reindexing to the common free chart both executions read the same
indexed vertex labels in the three-element fibre. -/
theorem continued_overlap (chooseRight : Bool) :
    let result := (executed chooseRight).value
    result.2.down.map (projected chooseRight result.1) =
      some ((VertexLabelSigmaKernel.decode Grade).apply ⟨(), expected⟩) := by
  rw [(executed chooseRight).value_exact]
  let chart := commonChart chooseRight
  let stored := (RussellChartKernel.graph model checked).canonical
  change (RussellChartKernel.continueAt model checked chart.row chart.name chart.listed chart.active
    (continuation chooseRight) stored).canonical.down.map (projected chooseRight stored) = _
  have projectedExact := RussellChartKernel.continuation_projects model checked chart.row chart.name
    chart.listed chart.active (continuation chooseRight) stored
  let finish : model.At 1 → labels.family.total.At 1 := (labels.family.reindexFamilyMap grading.map).value.apply
  refine (Option.map_map finish
    (RussellChartKernel.project model checked chart.row chart.name chart.listed chart.active stored) _).symm.trans ?_
  refine (congrArg (Option.map finish) projectedExact).trans ?_
  have accepted : (continuation chooseRight).infer = some (field chooseRight) := by cases chooseRight <;> rfl
  rw [accepted]
  exact congrArg some (packed_output chooseRight)

end Example

end NatCubical.Glue.Sections.RussellChartOverlap
