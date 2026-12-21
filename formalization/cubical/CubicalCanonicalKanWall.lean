import CubicalFaithfulQuotientKernel
import CubicalOpenBoxCoverReplacement
import CubicalCanonicalFaceFactorization
import CubicalOpenNativeFilling

namespace NatCubical.Glue.Sections.CanonicalKanWall

open BoundSides (CubeSub Dimension Profile profileDimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open CheckedBoxComparison (cover cover_iff)
open GeneratedGuard (clampClause)
open FaithfulCodeQuotient (quote quoteBox)

variable {source target : Language} {over : CodedMap source target}

structure ActiveRow (raw : RawBox source target d) (sub : CubeSub d e) where
  row : Row source d
  listed : row ∈ raw.rows
  active : (Extent.formula row.guard).holds sub

def select (raw : RawBox source target d) (sub : CubeSub d e) : Option (ActiveRow raw sub) :=
  match chosen : raw.rows.find? (fun row => (GeneratedGuard.face row.guard).check sub) with
  | none => none
  | some row => some ⟨row, List.mem_of_find?_eq_some chosen,
      (GeneratedGuard.check_iff (GeneratedGuard.face row.guard) sub).mp
        (List.find?_some (p := fun row : Row source d => (GeneratedGuard.face row.guard).check sub) chosen)⟩

theorem select_iff (raw : RawBox source target d) (sub : CubeSub d e) :
    (select raw sub).isSome = true ↔ raw.Covered sub := by
  have detects : (raw.rows.find? (fun row => (GeneratedGuard.face row.guard).check sub)).isSome = true ↔
      raw.Covered sub := by
    rw [List.find?_isSome]
    exact exists_congr (fun _ => and_congr_right fun _ => GeneratedGuard.check_iff _ _)
  unfold select
  split
  · rename_i chosen
    simpa only [chosen, Option.isSome_none] using detects
  · rename_i row chosen
    simpa only [chosen, Option.isSome_some] using detects

abbrev charts (raw : RawBox source target d) : List (Profile d) :=
  FaceCharts.canonical (cover raw.rows)

private def picked (raw : RawBox source target d) (chart : {profile // profile ∈ charts raw}) :
    ActiveRow raw (clampClause chart.val) :=
  (select raw (clampClause chart.val)).get
    ((select_iff raw _).mpr ((cover_iff _ _).mp (FaceCharts.canonical_active chart.property)))

/-- Each canonical chart of the *whole union* retains exactly one
whole line. The line is restricted by the chart clamp, not by a vertex. -/
private def chartRow (raw : RawBox source target d) (chart : {profile // profile ∈ charts raw}) :
    Row source d :=
  ⟨profileDimension chart.val, source.rename (picked raw chart).row.line (clampClause chart.val).lift⟩

def normalized (raw : RawBox source target d) : RawBox source target d :=
  ⟨raw.parameter, raw.cap, (charts raw).attach.map (chartRow raw)⟩

private theorem covered_iff (raw : RawBox source target d) (sub : CubeSub d e) :
    raw.Covered sub ↔ (normalized raw).Covered sub := by
  refine (cover_iff raw.rows sub).symm.trans ((FaceCharts.covers_iff _ sub).trans ?_)
  constructor
  · rintro ⟨chart, listed, active⟩
    exact ⟨chartRow raw ⟨chart, listed⟩,
      List.mem_map.mpr ⟨⟨chart, listed⟩, List.mem_attach _ _, rfl⟩, active⟩
  · rintro ⟨row, listed, active⟩
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    exact ⟨chart.val, chart.property, active⟩

private theorem row_restrict (raw : RawBox source target d) (chart : {profile // profile ∈ charts raw})
    (sub : CubeSub d e) (onChart : (Extent.formula (profileDimension chart.val)).holds sub) :
    (Extent.formula (picked raw chart).row.guard).holds sub ∧
      RawBox.rowAt (picked raw chart).row sub = RawBox.rowAt (chartRow raw chart) sub := by
  let chosen := picked raw chart
  let clamp := clampClause chart.val
  have absorbs := FaceCharts.chart_absorbs onChart
  refine ⟨((Extent.formula chosen.row.guard).congruent absorbs).mp
    ((Extent.formula chosen.row.guard).stable chosen.active sub), ?_⟩
  change source.family.restrict (source.denote chosen.row.line) sub.lift =
    source.family.restrict (source.denote (source.rename chosen.row.line clamp.lift)) sub.lift
  rw [source.rename_denote, source.family.compose, clamp.lift_compose]
  exact source.family.congruent _ absorbs.lift.symm

/-- Certified chart compression preserves the whole box. Its proof
uses overlaps in the original box, so an invalid original cannot be
accepted merely because compression drops a conflicting row. -/
theorem replace (checked : RawBox.Checked over raw) : raw.CoverReplacement (normalized raw) := by
  apply RawBox.CoverReplacement.of_matches (next := normalized raw) checked rfl rfl
  · intro e sub active
    exact (covered_iff raw sub).mp active
  · intro e sub row listed active
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    have origin := row_restrict raw chart sub active
    exact ⟨(picked raw chart).row, (picked raw chart).listed, origin⟩

def checked (raw : RawBox source target d) (valid : raw.Valid over) : RawBox.Checked over raw :=
  raw.certify over ((raw.check_iff over).mpr valid)

theorem normalized_valid {raw : RawBox source target d} (valid : raw.Valid over) :
    (normalized raw).Valid over :=
  (replace (checked raw valid)).valid (checked raw valid)

theorem normalized_box {raw : RawBox source target d} (valid : raw.Valid over) :
    (checked (normalized raw) (normalized_valid valid)).box = (checked raw valid).box :=
  ((replace (checked raw valid)).box_eq (checked raw valid) (checked (normalized raw) (normalized_valid valid))).symm

/-- Faithfully quote the compressed chart table, so different raw
codes for a whole side are identified exactly by that actual line. -/
def canonical (raw : RawBox source target d) :
    RawBox (FaithfulCodeQuotient.language source) (FaithfulCodeQuotient.language target) d :=
  quoteBox (normalized raw)

theorem canonical_valid {raw : RawBox source target d} (valid : raw.Valid over) :
    (canonical raw).Valid (FaithfulCodeQuotient.reifyMap over) :=
  (FaithfulCodeQuotient.valid_quote_iff over _).mpr (normalized_valid valid)

theorem canonical_box {raw : RawBox source target d} (valid : raw.Valid over) :
    (checked (canonical raw) (canonical_valid valid)).box = (checked raw valid).box := by
  exact (FaithfulCodeQuotient.checked_box_quote (checked _ (normalized_valid valid))
    (checked _ (canonical_valid valid))).symm.trans (normalized_box valid)

/-- The check concerns the original presentation. Invalid discarded
rows therefore cannot be hidden by canonical chart selection. -/
def checkCanonical (over : CodedMap source target) (raw : RawBox source target d) :
    Option (RawBox (FaithfulCodeQuotient.language source) (FaithfulCodeQuotient.language target) d) :=
  if raw.check over then some (canonical raw) else none

theorem checkCanonical_iff (over : CodedMap source target) (raw : RawBox source target d) :
    (checkCanonical over raw).isSome = true ↔ raw.Valid over := by
  rw [← raw.check_iff over, checkCanonical]
  cases raw.check over <;> rfl

private theorem charts_congr {left right : RawBox source target d}
    (first : RawBox.Checked over left) (next : RawBox.Checked over right) (same : first.box = next.box) :
    charts left = charts right := by
  apply (FaceCharts.canonical_eq_iff _ _).mpr
  apply Extent.ext_holds
  intro e sub
  exact (cover_iff _ _).trans ((first.extent_exact sub).symm.trans
    ((Iff.of_eq (congrArg (fun box => box.extent.holds sub) same)).trans
      ((next.extent_exact sub).trans (cover_iff _ _).symm)))

private theorem row_reads (first : RawBox.Checked over raw)
    (chart : {profile // profile ∈ charts raw})
    (active : first.box.extent.holds (clampClause chart.val)) :
    source.denote (chartRow raw chart).line = first.box.side.value (clampClause chart.val) active :=
  (source.rename_denote _ _).trans
    (first.row_exact _ active _ (picked raw chart).listed (picked raw chart).active).symm

private theorem table_congr {α β : Type} {left right : List α} (same : left = right)
    (first : {a // a ∈ left} → β) (next : {a // a ∈ right} → β)
    (agrees : ∀ (a : α) (listed : a ∈ left), first ⟨a, listed⟩ = next ⟨a, same ▸ listed⟩) :
    left.attach.map first = right.attach.map next := by
  subst right
  exact List.map_congr_left fun entry _ => agrees entry.val entry.property

private theorem side_congr {left right : Box over.map d} (same : left = right) (sub : CubeSub d e)
    (first : left.extent.holds sub) (next : right.extent.holds sub) :
    left.side.value sub first = right.side.value sub next := by
  subst right
  rfl

private theorem checked_congr {left right : RawBox source target d}
    (same : left = right) (old : left.Valid over) (new : right.Valid over) :
    (checked left old).box = (checked right new).box := by
  subst right
  rfl

/-- The canonical data decide exactly the equality of the original
accepted boxes, retaining the original cap, line and every whole wall. -/
theorem canonical_eq_iff {left right : RawBox source target d} (first : left.Valid over) (next : right.Valid over) :
    canonical left = canonical right ↔ (checked left first).box = (checked right next).box := by
  constructor
  · intro equal
    have same := checked_congr equal (canonical_valid first) (canonical_valid next)
    exact (canonical_box first).symm.trans (same.trans (canonical_box next))
  · intro same
    let old := checked left first
    let new := checked right next
    have chartsEq := charts_congr old new same
    have sameRows : (charts left).attach.map (fun chart => FaithfulCodeQuotient.quoteRow (chartRow left chart)) =
        (charts right).attach.map (fun chart => FaithfulCodeQuotient.quoteRow (chartRow right chart)) := by
      apply table_congr chartsEq
      intro profile listed
      let a : {profile // profile ∈ charts left} := ⟨profile, listed⟩
      let b : {profile // profile ∈ charts right} := ⟨profile, chartsEq ▸ listed⟩
      let probe := clampClause profile
      have exposedOld := (old.extent_exact probe).mpr
        ⟨(picked left a).row, (picked left a).listed, (picked left a).active⟩
      have exposedNew := (new.extent_exact probe).mpr
        ⟨(picked right b).row, (picked right b).listed, (picked right b).active⟩
      have lineEq : source.denote (chartRow left a).line = source.denote (chartRow right b).line :=
        (row_reads old a exposedOld).trans
          ((side_congr same probe exposedOld exposedNew).trans (row_reads new b exposedNew).symm)
      exact congrArg (fun line => (⟨profileDimension profile, line⟩ : Row (FaithfulCodeQuotient.language source) d))
        (Quotient.sound lineEq)
    have baseEq := old.parameter_exact.symm.trans ((congrArg Box.parameter same).trans new.parameter_exact)
    have capEq := old.cap_exact.symm.trans ((congrArg Box.cap same).trans new.cap_exact)
    unfold canonical quoteBox normalized
    simp only [List.map_map]
    let make := fun base cap rows => (⟨base, cap, rows⟩ :
      RawBox (FaithfulCodeQuotient.language source) (FaithfulCodeQuotient.language target) d)
    let leftRows := (charts left).attach.map (fun chart => FaithfulCodeQuotient.quoteRow (chartRow left chart))
    exact (congrArg (fun base => make base (quote source left.cap) leftRows) (Quotient.sound baseEq)).trans
      ((congrArg (fun cap => make (quote target right.parameter) cap leftRows) (Quotient.sound capEq)).trans
        (congrArg (make (quote target right.parameter) (quote source right.cap)) sameRows))

theorem canonical_pull {raw : RawBox source target d} (valid : raw.Valid over) (sub : CubeSub d e) :
    canonical ((normalized raw).reindex sub) = canonical (raw.reindex sub) := by
  let left := (normalized_valid valid).reindex sub
  let right := valid.reindex sub
  apply (canonical_eq_iff left right).mpr
  rw [(checked (normalized raw) (normalized_valid valid)).reindex_box sub (checked _ left),
    (checked raw valid).reindex_box sub (checked _ right), normalized_box valid]

section SemanticBoxes

open NativeCircleFilling.WrittenBox (Represents)

private abbrev chartActive (box : Box over.map d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent)
    (chart : {profile // profile ∈ FaceCharts.canonical guard}) : box.extent.holds (clampClause chart.val) :=
  named ▸ FaceCharts.canonical_active chart.property

/-- A semantic wall needs reification only at its finite collection of
whole chart lines. These are in dimension d+1, including the binder
for the composition coordinate. -/
structure Representation (box : Box over.map d) (guard : Dimension d)
    (named : Extent.formula guard = box.extent) where
  parameter : target.Code (d+1)
  cap : source.Code d
  line : {profile // profile ∈ FaceCharts.canonical guard} → source.Code (d+1)
  parameter_exact : target.denote parameter = box.parameter
  cap_exact : source.denote cap = box.cap
  line_exact (chart : {profile // profile ∈ FaceCharts.canonical guard}) :
    source.denote (line chart) = box.side.value (clampClause chart.val) (chartActive box named chart)

namespace Representation

variable {box : Box over.map d} {guard : Dimension d} {named : Extent.formula guard = box.extent}

def raw (representation : Representation box guard named) : RawBox source target d :=
  ⟨representation.parameter, representation.cap, (FaceCharts.canonical guard).attach.map fun chart =>
    ⟨profileDimension chart.val, representation.line chart⟩⟩

theorem represents (representation : Representation box guard named) :
    Represents (over := over) representation.raw box := by
  refine ⟨representation.parameter_exact, representation.cap_exact, ?_, ?_⟩
  · intro e sub
    rw [← named, FaceCharts.covers_iff]
    constructor
    · rintro ⟨profile, listed, onChart⟩
      let chart : {profile // profile ∈ FaceCharts.canonical guard} := ⟨profile, listed⟩
      exact ⟨⟨profileDimension profile, representation.line chart⟩,
        List.mem_map.mpr ⟨chart, List.mem_attach _ _, rfl⟩, onChart⟩
    · rintro ⟨row, present, active⟩
      obtain ⟨chart, _, rfl⟩ := List.mem_map.mp present
      exact ⟨chart.val, chart.property, active⟩
  · intro row present e sub active onBox
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp present
    have whole := chartActive box named chart
    have later := box.extent.stable whole sub
    have line := representation.line_exact chart
    exact (congrArg (fun value => source.family.restrict value sub.lift) line).trans
      ((box.side.natural (clampClause chart.val) sub whole later).trans
        (box.side.congruent (FaceCharts.chart_absorbs active) later onBox))

theorem valid (representation : Representation box guard named) : representation.raw.Valid over :=
  representation.represents.valid

theorem box_exact (representation : Representation box guard named) :
    (checked representation.raw representation.valid).box = box :=
  representation.represents.exact (checked representation.raw representation.valid)

end Representation

/-- A semantic box has a finite written presentation exactly when its
parameter, cap and canonical whole chart lines have codes. -/
theorem represented_iff (box : Box over.map d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) :
    (∃ raw : RawBox source target d, ∃ valid : raw.Valid over, (checked raw valid).box = box) ↔
      (∃ code, target.denote code = box.parameter) ∧
      (∃ code, source.denote code = box.cap) ∧
      (∀ chart : {profile // profile ∈ FaceCharts.canonical guard},
        ∃ code, source.denote code = box.side.value (clampClause chart.val) (chartActive box named chart)) := by
  constructor
  · rintro ⟨raw, valid, same⟩
    let old := checked raw valid
    refine ⟨⟨raw.parameter, old.parameter_exact.symm.trans (congrArg Box.parameter same)⟩,
      ⟨raw.cap, old.cap_exact.symm.trans (congrArg Box.cap same)⟩, ?_⟩
    intro chart
    let probe := clampClause chart.val
    have onNew := chartActive box named chart
    have onOld : old.box.extent.holds probe := same.symm ▸ onNew
    obtain ⟨row, listed, active⟩ := (old.extent_exact probe).mp onOld
    exact ⟨source.rename row.line probe.lift, (source.rename_denote _ _).trans
      ((old.row_exact probe onOld row listed active).symm.trans (side_congr same probe onOld onNew))⟩
  · rintro ⟨⟨parameter, parameterExact⟩, ⟨cap, capExact⟩, lines⟩
    let presentation : Representation box guard named :=
      ⟨parameter, cap, (fun chart => Classical.choose (lines chart)), parameterExact, capExact,
        fun chart => Classical.choose_spec (lines chart)⟩
    exact ⟨presentation.raw, presentation.valid, presentation.box_exact⟩

end SemanticBoxes

section Execution

open ComposedKanInference (Family)

variable {family : Family} {raw : RawBox family.codes.language family.context d}

def upperCode {sub : CubeSub d e} (selected : ActiveRow raw sub) : family.Code e :=
  family.codes.rename selected.row.line (sub.lift.thenDo (CubeSub.close true))

theorem upper_exact (valid : raw.Valid family.codes.projection) (sub : CubeSub d e)
    (selected : ActiveRow raw sub) :
    family.codes.denote (upperCode selected) =
      family.restrict (family.codes.denote (family.kernel.result raw valid)) sub := by
  let sealed := checked raw valid
  have active := (sealed.extent_exact sub).mpr ⟨selected.row, selected.listed, selected.active⟩
  have chosen := family.type.kan.onSide sealed.box sealed.allowed sub active
  have fromRow := sealed.row_exact sub active selected.row selected.listed selected.active
  have quoteUpper : family.codes.denote (upperCode selected) =
      family.restrict (family.restrict (family.codes.denote selected.row.line) sub.lift) (CubeSub.close true) :=
    (family.codes.rename_denote _ _).trans (family.type.family.total.compose _ _ _).symm
  exact quoteUpper.trans
    ((congrArg (fun member => family.restrict member (CubeSub.close true)) fromRow.symm).trans
      (chosen.symm.trans
        (congrArg (fun member => family.restrict member sub) (family.kernel.result_exact raw valid).symm)))

/-- Every active branch reduces to the same faithful code as the
native composition at that probe, including ties between different
literal codes and branches newly activated by restriction. -/
theorem upper_independent (valid : raw.Valid family.codes.projection) (sub : CubeSub d e)
    (first next : ActiveRow raw sub) :
    quote family.codes.language (upperCode first) = quote family.codes.language (upperCode next) :=
  Quotient.sound ((upper_exact valid sub first).trans (upper_exact valid sub next).symm)

private theorem pull_result (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) :
    family.codes.denote (family.kernel.result (raw.reindex sub) (valid.reindex sub)) =
      family.restrict (family.codes.denote (family.kernel.result raw valid)) sub := by
  let original := checked raw valid
  let pulled := checked (raw.reindex sub) (valid.reindex sub)
  exact (family.kernel.result_exact _ _).trans
    ((family.type.kan.compose_equal (original.reindex_box sub pulled) _ _).trans
      ((family.type.kan.natural original.box original.allowed sub).symm.trans
        (congrArg (fun member => family.restrict member sub) (family.kernel.result_exact raw valid).symm)))

/-- Dispatch to a selected upper wall on the current face. Outside the
extent, the same registered kernel computes the pulled native box. -/
def run (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) : family.Code e :=
  match select raw sub with
  | some selected => upperCode selected
  | none => family.kernel.result (raw.reindex sub) (valid.reindex sub)

theorem run_exact (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) :
    family.codes.denote (run valid sub) =
      family.restrict (family.codes.denote (family.kernel.result raw valid)) sub := by
  unfold run
  split
  · exact upper_exact valid sub _
  · exact pull_result valid sub

theorem run_natural (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) (next : CubeSub e f) :
    quote family.codes.language (run valid (sub.thenDo next)) =
      FaithfulCodeQuotient.rename family.codes.language (quote family.codes.language (run valid sub)) next := by
  apply FaithfulCodeQuotient.denote_injective
  change family.codes.denote (run valid (sub.thenDo next)) =
    family.codes.denote (family.codes.rename (run valid sub) next)
  rw [run_exact, family.codes.rename_denote, run_exact]
  exact (family.type.family.total.compose _ _ _).symm

theorem run_cover {alternative : RawBox family.codes.language family.context d}
    (valid : raw.Valid family.codes.projection) (replacement : raw.CoverReplacement alternative) (sub : CubeSub d e) :
    ∃ nextValid : alternative.Valid family.codes.projection,
      quote family.codes.language (run valid sub) = quote family.codes.language (run nextValid sub) := by
  obtain ⟨nextValid, composed⟩ := family.kernel.result_cover valid replacement
  exact ⟨nextValid, Quotient.sound ((run_exact valid sub).trans
    ((congrArg (fun member => family.restrict member sub) composed.symm).trans (run_exact nextValid sub).symm))⟩

/-- A resolved head stores only its member. A remaining head stores
the compressed, still applicable box and its checking certificate. -/
inductive Head (family : Family) (d : Nat) : Type
  | member : family.Code d → Head family d
  | box (raw : RawBox family.codes.language family.context d) :
      raw.Valid family.codes.projection → Head family d

def Head.observe : Head family d →
    FaithfulCodeQuotient.Code family.codes.language d ⊕
      RawBox (FaithfulCodeQuotient.language family.codes.language)
        (FaithfulCodeQuotient.language family.context) d
  | .member code => .inl (quote family.codes.language code)
  | .box pending _ => .inr (canonical pending)

def Head.normalize (valid : raw.Valid family.codes.projection) : Head family d :=
  match select raw CubeSub.identity with
  | some row => .member (upperCode row)
  | none => .box (normalized raw) (normalized_valid valid)

def Head.recheck (head : Head family d) (sub : CubeSub d e) : Head family e :=
  match head with
  | .member code => .member (family.codes.rename code sub)
  | .box _pending valid => normalize (valid.reindex sub)

private theorem selected_isSome (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) :
    (select raw sub).isSome = true ↔ (checked raw valid).box.extent.holds sub :=
  (select_iff _ _).trans ((checked raw valid).extent_exact sub).symm

private theorem selected_congr {other : RawBox family.codes.language family.context d}
    (valid : raw.Valid family.codes.projection) (newValid : other.Valid family.codes.projection)
    (same : (checked raw valid).box = (checked other newValid).box) :
    (select raw CubeSub.identity).isSome = true ↔ (select other CubeSub.identity).isSome = true := by
  rw [selected_isSome valid, selected_isSome newValid, same]

private theorem same_composite {other : RawBox family.codes.language family.context d}
    (valid : raw.Valid family.codes.projection) (newValid : other.Valid family.codes.projection)
    (same : (checked raw valid).box = (checked other newValid).box) :
    family.codes.denote (family.kernel.result raw valid) =
      family.codes.denote (family.kernel.result other newValid) :=
  (family.kernel.result_exact _ _).trans
    ((family.type.kan.compose_equal same _ _).trans (family.kernel.result_exact _ _).symm)

theorem Head.normalize_congr {other : RawBox family.codes.language family.context d}
    (valid : raw.Valid family.codes.projection) (newValid : other.Valid family.codes.projection)
    (same : (checked raw valid).box = (checked other newValid).box) :
    (normalize valid).observe = (normalize newValid).observe := by
  have relevant := selected_congr valid newValid same
  unfold normalize
  cases chosen : select raw CubeSub.identity with
  | none =>
    cases otherChosen : select other CubeSub.identity with
    | none =>
      exact congrArg Sum.inr ((canonical_eq_iff (normalized_valid valid) (normalized_valid newValid)).mpr
        ((normalized_box valid).trans (same.trans (normalized_box newValid).symm)))
    | some _ => simp [chosen, otherChosen] at relevant
  | some first =>
    cases otherChosen : select other CubeSub.identity with
    | none => simp [chosen, otherChosen] at relevant
    | some next =>
      apply congrArg Sum.inl
      apply Quotient.sound
      exact (upper_exact valid _ first).trans
        ((congrArg (fun member => family.restrict member CubeSub.identity)
          (same_composite valid newValid same)).trans (upper_exact newValid _ next).symm)

/-- A saved head is enough to resume after restriction. A partial box
may expose a new full face. A resolved box need never be rebuilt. Both
ways produce literally equal faithful canonical observations. -/
theorem Head.recheck_exact (valid : raw.Valid family.codes.projection) (sub : CubeSub d e) :
    ((normalize valid).recheck sub).observe = (normalize (valid.reindex sub)).observe := by
  cases chosen : select raw CubeSub.identity with
  | none =>
    have boxEq : (checked ((normalized raw).reindex sub) ((normalized_valid valid).reindex sub)).box =
        (checked (raw.reindex sub) (valid.reindex sub)).box := by
      rw [(checked (normalized raw) (normalized_valid valid)).reindex_box sub (checked _ _),
        (checked raw valid).reindex_box sub (checked _ _), normalized_box valid]
    simpa only [Head.normalize, chosen, Head.recheck] using
      (normalize_congr ((normalized_valid valid).reindex sub) (valid.reindex sub) boxEq)
  | some first =>
    have full := (selected_isSome valid CubeSub.identity).mp (by rw [chosen]; rfl)
    have pulled := (checked raw valid).box.extent.stable full sub
    rw [cube_left_identity] at pulled
    have newExtent := (checked raw valid).reindex_box sub (checked (raw.reindex sub) (valid.reindex sub))
    have active : (checked (raw.reindex sub) (valid.reindex sub)).box.extent.holds CubeSub.identity := by
      rw [newExtent]
      change (checked raw valid).box.extent.holds (sub.thenDo CubeSub.identity)
      rw [cube_right_identity]
      exact pulled
    have detected := (selected_isSome (valid.reindex sub) CubeSub.identity).mpr active
    obtain ⟨next, selected⟩ := Option.isSome_iff_exists.mp detected
    simp only [normalize, chosen, selected, Head.recheck, observe]
    apply congrArg Sum.inl
    apply Quotient.sound
    change family.codes.denote (family.codes.rename (upperCode first) sub) =
      family.codes.denote (upperCode next)
    exact (family.codes.rename_denote _ sub).trans
      ((congrArg (fun value => family.restrict value sub)
        ((upper_exact valid _ first).trans (family.type.family.total.identity _))).trans
        ((pull_result valid sub).symm.trans
          ((upper_exact (valid.reindex sub) _ next).trans (family.type.family.total.identity _)).symm))

theorem Head.recheck_congr {first next : Head family d} (same : first.observe = next.observe)
    (sub : CubeSub d e) : (first.recheck sub).observe = (next.recheck sub).observe := by
  cases first with
  | member code =>
    cases next with
    | member replacement =>
      have equal := Sum.inl.inj same
      exact congrArg Sum.inl (congrArg (fun value => FaithfulCodeQuotient.rename family.codes.language value sub) equal)
    | box _ _ => cases same
  | box old valid =>
    cases next with
    | member _ => cases same
    | box new accepted =>
      have matched := (canonical_eq_iff valid accepted).mp (Sum.inr.inj same)
      apply normalize_congr (valid.reindex sub) (accepted.reindex sub)
      rw [(checked old valid).reindex_box sub (checked _ _),
        (checked new accepted).reindex_box sub (checked _ _), matched]

theorem Head.recheck_compose (valid : raw.Valid family.codes.projection)
    (first : CubeSub d e) (next : CubeSub e f) :
    (((normalize valid).recheck first).recheck next).observe =
      ((normalize valid).recheck (first.thenDo next)).observe := by
  refine (recheck_congr (recheck_exact valid first) next).trans ((recheck_exact (valid.reindex first) next).trans ?_)
  refine (normalize_congr ((valid.reindex first).reindex next) (valid.reindex (first.thenDo next)) ?_).trans
    (recheck_exact valid (first.thenDo next)).symm
  rw [(checked (raw.reindex first) (valid.reindex first)).reindex_box next (checked _ _),
    (checked raw valid).reindex_box first (checked _ _),
    (checked raw valid).reindex_box (first.thenDo next) (checked _ _)]
  exact (checked raw valid).box.pull_compose first next

open ComposedKanInference.NestedSystems.OpenPrograms (Environment)

/-- The active-wall dispatch works on arbitrary typed open cap and side
programs using the shared boundary compiler. Failure is reflected. -/
def openRun (written : OpenNativeFilling.Source Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (family.Code e) :=
  (written.fields.lexical env sub).bind fun fields =>
    let raw := fields.rawFor (family.context.rename written.base sub.lift)
    if accepted : raw.check family.codes.projection = true then
      some (run ((raw.check_iff _).mp accepted) CubeSub.identity)
    else none

theorem openRun_exact (written : OpenNativeFilling.Source Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    (openRun written env sub).map family.codes.denote =
      ((written.execute env sub).run).map (fun filler => family.restrict filler (CubeSub.close true)) := by
  rw [OpenNativeFilling.Source.execute_lexical]
  unfold openRun
  cases observed : written.fields.lexical env sub with
  | none => rfl
  | some fields =>
    let base := family.context.rename written.base sub.lift
    let raw := fields.rawFor base
    by_cases ready : (fields.rawFor (family.context.rename written.base sub.lift)).check family.codes.projection = true
    · let valid := (raw.check_iff _).mp ready
      let computed := OpenNativeFilling.certify fields base valid
      let plain := checked raw valid
      have equal := (CheckedBoxComparison.compare_iff_box plain computed).mp
        ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
      have sameWord := (run_exact valid CubeSub.identity).trans (family.type.family.total.identity _)
      have result := (family.kernel.result_exact raw valid).trans
        ((family.type.kan.compose_equal equal _ _).trans
          (family.type.kan.cchmFilling.upper computed.box computed.allowed).symm)
      simp only [Option.bind_some, OpenNativeFilling.Source.readFields, OpenNativeFilling.box,
        dite_eq_left ready, Option.map_some]
      exact congrArg some (sameWord.trans result)
    · simp only [Option.bind_some, OpenNativeFilling.Source.readFields, OpenNativeFilling.box,
        dite_eq_right ready, Option.map_none]

theorem openRun_recheck (written : OpenNativeFilling.Source Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) (next : CubeSub e f) {code : family.Code e}
    (accepted : openRun written env sub = some code) :
    ∃ result, openRun written env (sub.thenDo next) = some result ∧
      quote family.codes.language result =
        FaithfulCodeQuotient.rename family.codes.language (quote family.codes.language code) next := by
  have reads := openRun_exact written env sub
  rw [accepted, Option.map_some] at reads
  obtain ⟨old, computed, result⟩ := Option.map_eq_some_iff.mp reads.symm
  have pulled := written.execute_pull env sub next computed
  have ready := openRun_exact written env (sub.thenDo next)
  rw [pulled, Option.map_some] at ready
  obtain ⟨fresh, checked, new⟩ := Option.map_eq_some_iff.mp ready
  refine ⟨fresh, checked, Quotient.sound ?_⟩
  change family.codes.denote fresh = family.codes.denote (family.codes.rename code next)
  rw [family.codes.rename_denote, new, ← result]
  exact (Box.end_restrict old next true).symm

end Execution

namespace Example

open AnnotatedJudgementCheck (natLanguage terminalLanguage natOver)

private def early : Row natLanguage 1 := ⟨.literal 0 true, .next (.numeral 6)⟩
private def always : Row natLanguage 1 := ⟨.top, .numeral 7⟩
private def multi : RawBox natLanguage terminalLanguage 1 := ⟨(), .numeral 7, [early, always, always]⟩
private def single : RawBox natLanguage terminalLanguage 1 := ⟨(), .next (.numeral 6), [always]⟩
private def conflicting : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 7, [always, ⟨.top, .numeral 9⟩]⟩

#guard multi.check natOver
#guard single.check natOver
#guard (normalized multi).rows.length == 1
#guard ((select multi CubeSub.identity).map (fun r => (natLanguage.denote r.row.line).2)) == some 7
#guard (CheckedBoxComparison.compare multi single)
#guard (normalized conflicting).check natOver
#guard (checkCanonical natOver conflicting).isNone

theorem first_wall_changes :
    (select multi CubeSub.identity).map ActiveRow.row = some always ∧
      (select multi (CubeSub.close true)).map ActiveRow.row = some early :=
  ⟨rfl, rfl⟩

theorem canonical_agreement :
    canonical multi = canonical single := by
  have accepted := (multi.check_iff natOver).mp (by rfl)
  have targetAccepted := (single.check_iff natOver).mp (by rfl)
  exact (canonical_eq_iff accepted targetAccepted).mpr
    ((CheckedBoxComparison.compare_iff_box (checked multi accepted) (checked single targetAccepted)).mp (by rfl))

end Example

end NatCubical.Glue.Sections.CanonicalKanWall
