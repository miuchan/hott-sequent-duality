import CubicalRecursiveMaskedPreservation
import CubicalCanonicalFaceFactorization

namespace NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks

open BoundSides (CubeSub Dimension Profile profileDimension)
open GeneratedGuard (clampClause)
open AnnotatedJudgementCheck (RawBox Row)
open MaskedWalls (Side)

variable {family : Family} {d e f : Nat}

private theorem compare_checked {before : Term family e} {after : Term family f}
    (next : CubeSub e f) {code : family.Code e} (accepted : before.inferCode = some code)
    (shape : after.SemanticShape (before.reindex next)) :
    ∃ result, after.inferCode = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next := by
  obtain ⟨rechecked, found, value⟩ := before.inferCode_reindex next accepted
  have same := shape.inferCode_eq
  rw [found, Option.map_some] at same
  obtain ⟨result, checked, equal⟩ := Option.map_eq_some_iff.mp same
  exact ⟨result, checked, equal.trans value⟩

private theorem operand_agreement (term : Term family d) (first : CubeSub d e) (next : CubeSub e f)
    {code : family.Code e} (accepted : inferAt term first = some code)
    (transported : ∃ result, inferAt term (first.thenDo next) = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next) :
    (lower term (first.thenDo next)).SemanticShape ((lower term first).reindex next) := by
  obtain ⟨result, passed, value⟩ := transported
  obtain ⟨checked, found, intended⟩ := (lower term first).inferCode_reindex next accepted
  apply Term.SemanticShape.interpreted
  change (inferAt term (first.thenDo next)).map family.codes.denote = _
  rw [passed, found, Option.map_some, Option.map_some, value, intended]

private structure ContinuedLine (side : Side family d) (first : CubeSub d e) (next : CubeSub e f)
    (chart : Profile f) (before : List (Row family.codes.language e)) where
  factor : FaceCharts.ChartFactor (side.guard.subst first) next (clampClause chart)
  oldCode : family.Code (e+1)
  oldListed : (⟨profileDimension factor.chart, oldCode⟩ : Row family.codes.language e) ∈ before
  code : family.Code (f+1)
  accepted : inferAt side.line ((first.thenDo next).thenDo (clampClause chart)).lift = some code
  fromOld : family.codes.denote code =
    family.restrict (family.codes.denote oldCode) (next.thenDo (clampClause chart)).lift

private theorem ContinuedLine.old_active {side : Side family d} {first : CubeSub d e} {next : CubeSub e f}
    {chart : Profile f} {before : List (Row family.codes.language e)}
    (line : ContinuedLine side first next chart before) (probe : CubeSub f g)
    (active : (Extent.formula (profileDimension chart)).holds probe) :
    (Extent.formula ((profileDimension line.factor.chart).subst next)).holds probe := by
  have onOld := FaceCharts.chart_holds_of_absorbs (FaceCharts.canonical_consistent line.factor.listed)
    line.factor.absorbs
  have held := (Extent.formula (profileDimension line.factor.chart)).stable onOld probe
  rw [cube_compose] at held
  rw [← Extent.formula_pull]
  exact ((Extent.formula (profileDimension line.factor.chart)).congruent
    ((FaceCharts.chart_absorbs active).before next)).mp held

private theorem chart_route {guard : Dimension d} {first : CubeSub d e} {next : CubeSub e f}
    {chart : Profile f} (factor : FaceCharts.ChartFactor (guard.subst first) next (clampClause chart)) :
    CubeEquivalent
      (((first.thenDo (clampClause factor.chart)).lift).thenDo (next.thenDo (clampClause chart)).lift)
      (((first.thenDo next).thenDo (clampClause chart)).lift) := by
  rw [CubeSub.lift_compose, cube_compose, cube_compose first next]
  exact (factor.absorbs.before first).lift

/-- A term accepted by recursive checking at a signed cube can be
rechecked directly from its original syntax after further restriction.
The chart lists in the two checks may change independently. -/
theorem inferAt_stable : {family : Family} → {d e f : Nat} → (term : Term family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    {code : family.Code e} → inferAt term first = some code →
    ∃ result, inferAt term (first.thenDo next) = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next
  | _, _, _, _, .given value, first, next, _, accepted => by
    exact compare_checked next accepted (.interpreted ((Term.given value).inferCode_reindex_compose first next).symm)
  | _, _, _, _, .known field, first, next, _, accepted => by
    exact compare_checked next accepted (.interpreted ((Term.known field).inferCode_reindex_compose first next).symm)
  | _, _, _, _, .unary rule inside, first, next, _, accepted => by
    cases read : inferAt inside first with
    | none => simp [inferAt, lower, Term.inferCode, show (lower inside first).inferCode = none from read] at accepted
    | some code =>
      exact compare_checked next accepted
        (.unary rule (operand_agreement inside first next read (inferAt_stable inside first next read)))
  | _, _, _, _, .binary rule left right, first, next, _, accepted => by
    cases leftRead : inferAt left first with
    | none => simp [inferAt, lower, Term.inferCode, show (lower left first).inferCode = none from leftRead] at accepted
    | some leftCode =>
      cases rightRead : inferAt right first with
      | none => simp [inferAt, lower, Term.inferCode,
          show (lower left first).inferCode = some leftCode from leftRead,
          show (lower right first).inferCode = none from rightRead] at accepted
      | some rightCode =>
        exact compare_checked next accepted
          (.binary rule (operand_agreement left first next leftRead (inferAt_stable left first next leftRead))
            (operand_agreement right first next rightRead (inferAt_stable right first next rightRead)))
  | family, d, e, f, .compose base cap sides, first, next, code, accepted => by
    obtain ⟨prior⟩ := (compose_exact base cap sides first code).mp accepted
    obtain ⟨capCode, capRead, capValue⟩ := inferAt_stable cap first next prior.capReady
    have each (side : Side family d) (listed : side ∈ sourceSides sides) (chart : Profile f)
        (newChart : chart ∈ FaceCharts.canonical (side.guard.subst (first.thenDo next))) :
        Nonempty (ContinuedLine side first next chart prior.rows) := by
      have onPull := FaceCharts.canonical_active newChart
      rw [← Dimension.subst_compose] at onPull
      let factor := FaceCharts.factorOfActive (side.guard.subst first) next (clampClause chart) onPull
      have available := (all_charts_checked sides first).mp (by simp [prior.wallReady])
        side listed factor.chart factor.listed
      obtain ⟨oldCode, foundOld⟩ := Option.isSome_iff_exists.mp available
      have smaller := listed_size sides listed
      obtain ⟨refined, read, meaning⟩ := inferAt_stable side.line
        (first.thenDo (clampClause factor.chart)).lift (next.thenDo (clampClause chart)).lift foundOld
      have agree := inferAt_equivalent side.line (chart_route (first := first) factor)
      rw [read, Option.map_some] at agree
      obtain ⟨newCode, found, same⟩ := Option.map_eq_some_iff.mp agree.symm
      let oldRow : Row family.codes.language e := ⟨profileDimension factor.chart, oldCode⟩
      have oldListed := (chartCodes_mem sides first prior.wallReady oldRow).mpr
        ⟨side, listed, factor.chart, factor.listed, rfl, foundOld⟩
      exact ⟨⟨factor, oldCode, oldListed, newCode, found, same.trans meaning⟩⟩
    have all := (all_charts_checked sides (first.thenDo next)).mpr (by
      intro side listed chart newChart
      obtain ⟨line⟩ := each side listed chart newChart
      simp [line.accepted])
    obtain ⟨newRows, rowsRead⟩ := Option.isSome_iff_exists.mp all
    let pulled := prior.raw.reindex next
    let before := pulled.certify family.codes.projection
      ((pulled.check_iff family.codes.projection).mpr (prior.valid.reindex next))
    let new : RawBox family.codes.language family.context f :=
      ⟨family.context.rename base ((first.thenDo next).lift), capCode, newRows⟩
    have coverage {g : Nat} (probe : CubeSub f g) : pulled.Covered probe → new.Covered probe := by
      intro active
      have old := (raw_covered_pull prior.raw next probe).mp active
      have source := (chartCodes_extent sides first prior.wallReady (next.thenDo probe)).mp old
      rw [← cube_compose] at source
      exact (chartCodes_extent sides (first.thenDo next) rowsRead probe).mpr source
    have matchRows {g : Nat} (probe : CubeSub f g) (row : Row family.codes.language f)
        (listed : row ∈ new.rows) (active : (Extent.formula row.guard).holds probe) :
        ∃ prev ∈ pulled.rows, (Extent.formula prev.guard).holds probe ∧
          RawBox.rowAt prev probe = RawBox.rowAt row probe := by
      obtain ⟨side, original, chart, available, guard, checked⟩ :=
        (chartCodes_mem sides (first.thenDo next) rowsRead row).mp listed
      obtain ⟨line⟩ := each side original chart available
      let old : Row family.codes.language e := ⟨profileDimension line.factor.chart, line.oldCode⟩
      have onChart : (Extent.formula (profileDimension chart)).holds probe := guard ▸ active
      refine ⟨old.reindex next, List.mem_map.mpr ⟨old, line.oldListed, rfl⟩, line.old_active probe onChart, ?_⟩
      have value := congrArg family.codes.denote (Option.some.inj (checked.symm.trans line.accepted))
      change family.restrict (family.codes.denote (family.codes.rename line.oldCode next.lift)) probe.lift =
        family.restrict (family.codes.denote row.line) probe.lift
      rw [family.codes.rename_denote, value, line.fromOld]
      exact (restrict_chart (family.codes.denote line.oldCode) next chart probe onChart).symm
    have baseEq : family.context.denote pulled.parameter = family.context.denote new.parameter := by
      change family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift)
      rw [family.context.rename_denote, family.context.rename_denote, family.context.rename_denote,
        family.context.family.compose, CubeSub.lift_compose]
    have capEq : family.codes.denote pulled.cap = family.codes.denote new.cap :=
      (family.codes.rename_denote prior.capCode next).trans capValue.symm
    let compare := RawBox.CoverReplacement.of_matches (next := new) before baseEq capEq coverage matchRows
    let valid := compare.valid before
    let compiled := new.certify family.codes.projection ((new.check_iff family.codes.projection).mpr valid)
    let result := family.kernel.result new valid
    have newAccepted := (compose_exact base cap sides (first.thenDo next) result).mpr
      ⟨⟨capCode, newRows, capRead, rowsRead, valid, rfl⟩⟩
    have sameBox : prior.box.box.pull next = compiled.box :=
      (prior.box.reindex_box next before).symm.trans (compare.box_eq before compiled)
    refine ⟨result, newAccepted, ?_⟩
    calc
      family.codes.denote result = family.type.kan.compose compiled.box compiled.allowed :=
        family.kernel.result_exact new valid
      _ = family.type.kan.compose (prior.box.box.pull next) (Cofibrations.original.pull prior.box.allowed next) :=
        family.type.kan.compose_equal sameBox.symm _ _
      _ = family.restrict (family.type.kan.compose prior.box.box prior.box.allowed) next :=
        (family.type.kan.natural prior.box.box prior.box.allowed next).symm
      _ = family.restrict (family.codes.denote code) next := congrArg (fun value => family.restrict value next)
        prior.value.symm
termination_by _family _d _e _f term => sizeOf term
decreasing_by
  all_goals simp_wf
  all_goals omega


/-- The successful cubes of a raw term form a decidable sieve, even
when the unrestricted cube itself is rejected. -/
def acceptedExtent (term : Term family d) : Extent d where
  holds sub := (inferAt term sub).isSome = true
  stable accepted next := by
    obtain ⟨code, ready⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨result, checked, _⟩ := inferAt_stable term _ next ready
    simp [checked]
  congruent equal := by
    have check := congrArg Option.isSome (inferAt_equivalent term equal)
    simp only [Option.isSome_map] at check
    rw [check]

def acceptedSection (term : Term family d) :
    Partial family.type.family.total (acceptedExtent term) where
  value sub active := family.codes.denote ((inferAt term sub).get active)
  natural sub next active after := by
    let code := (inferAt term sub).get active
    have read : inferAt term sub = some code := Option.eq_some_of_isSome active
    obtain ⟨result, checked, meaning⟩ := inferAt_stable term sub next read
    change family.restrict (family.codes.denote code) next = family.codes.denote ((inferAt term _).get after)
    rw [Option.get_of_eq_some after checked]
    exact meaning.symm
  congruent {e} {before next} equal first second := by
    have agrees := inferAt_equivalent term equal
    rw [Option.eq_some_of_isSome first, Option.eq_some_of_isSome second,
      Option.map_some, Option.map_some] at agrees
    exact Option.some.inj agrees

/-- Total checking on an original face needs only its canonical
charts. All signed cubes lying in the face are then accepted. -/
def checkOn (term : Term family d) (face : Dimension d) : Bool :=
  (FaceCharts.canonical face).all (fun chart => (inferAt term (clampClause chart)).isSome)

theorem checkOn_iff (term : Term family d) (face : Dimension d) :
    checkOn term face = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula face).holds sub → (acceptedExtent term).holds sub := by
  simp only [checkOn, List.all_eq_true]
  constructor
  · intro checks e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff face sub).mp active
    have check : (acceptedExtent term).holds (clampClause chart) := checks chart listed
    exact ((acceptedExtent term).congruent (FaceCharts.chart_absorbs onChart)).mp
      ((acceptedExtent term).stable check sub)
  · intro supported chart listed
    exact supported _ (FaceCharts.canonical_active listed)

def checkedSection (term : Term family d) (face : Dimension d) (checked : checkOn term face = true) :
    Partial family.type.family.total (Extent.formula face) where
  value sub active := (acceptedSection term).value sub ((checkOn_iff term face).mp checked sub active)
  natural sub next _active _after := (acceptedSection term).natural sub next _ _
  congruent equal _active _after := (acceptedSection term).congruent equal _ _

private def agreeAt (left right : Term family d) (sub : CubeSub d e) : Bool :=
  match inferAt left sub, inferAt right sub with
  | some first, some next => family.codes.equal first next
  | _, _ => false

private def AgreeAt (left right : Term family d) (sub : CubeSub d e) : Prop :=
  ∃ first next, inferAt left sub = some first ∧ inferAt right sub = some next ∧
    family.codes.denote first = family.codes.denote next

private theorem agreeAt_iff (left right : Term family d) (sub : CubeSub d e) :
    agreeAt left right sub = true ↔ AgreeAt left right sub := by
  cases readL : inferAt left sub <;> cases readR : inferAt right sub <;>
    simp [agreeAt, AgreeAt, readL, readR, family.codes.equal_iff]

private theorem agreeAt_stable {left right : Term family d} {first : CubeSub d e}
    (agrees : AgreeAt left right first) (next : CubeSub e f) :
    AgreeAt left right (first.thenDo next) := by
  obtain ⟨l, r, readL, readR, same⟩ := agrees
  obtain ⟨a, aRead, aValue⟩ := inferAt_stable left first next readL
  obtain ⟨b, bRead, bValue⟩ := inferAt_stable right first next readR
  exact ⟨a, b, aRead, bRead, by rw [aValue, bValue, same]⟩

private theorem agreeAt_congruent {left right : Term family d} {first next : CubeSub d e}
    (same : CubeEquivalent first next) (agrees : AgreeAt left right first) :
    AgreeAt left right next := by
  obtain ⟨l, r, readL, readR, equal⟩ := agrees
  have lEquiv := inferAt_equivalent left same
  have rEquiv := inferAt_equivalent right same
  rw [readL, Option.map_some] at lEquiv
  rw [readR, Option.map_some] at rEquiv
  obtain ⟨a, aRead, aValue⟩ := Option.map_eq_some_iff.mp lEquiv.symm
  obtain ⟨b, bRead, bValue⟩ := Option.map_eq_some_iff.mp rEquiv.symm
  exact ⟨a, b, aRead, bRead, aValue.trans (equal.trans bValue.symm)⟩

/-- Effective overlap checking against the actual members of two
possibly partial recursive programs. -/
def compareOn (left right : Term family d) (face : Dimension d) : Bool :=
  (FaceCharts.canonical face).all (fun chart => agreeAt left right (clampClause chart))

theorem compareOn_iff (left right : Term family d) (face : Dimension d) :
    compareOn left right face = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula face).holds sub →
        ∃ first next, inferAt left sub = some first ∧ inferAt right sub = some next ∧
          family.codes.denote first = family.codes.denote next := by
  simp only [compareOn, List.all_eq_true, agreeAt_iff]
  constructor
  · intro all e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff face sub).mp active
    exact agreeAt_congruent (FaceCharts.chart_absorbs onChart) (agreeAt_stable (all chart listed) sub)
  · intro all chart listed
    exact all _ (FaceCharts.canonical_active listed)

namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true

private def intermediate : Term numerals 3 :=
  .compose () (.given 7) (.cons (.meet (.literal 1 false) (.literal 2 false)) (.given 8) .nil)

private def source : Term numerals 2 :=
  .compose () (.given 7) (.cons (.join i j) intermediate .nil)

private def specialize : CubeSub 2 1 := fun name =>
  if name.val = 0 then .bottom else .literal 0 true

#guard source.inferCode.isNone
#guard (inferAt source CubeSub.identity : Option Nat) == some 7
#guard (FaceCharts.canonical (.join i j)).length == 2
#guard (FaceCharts.canonical ((.join i j : Dimension 2).subst specialize)).length == 1
#guard (inferAt source specialize : Option Nat) == some 7

theorem survives_changed_cover :
    ∃ code, inferAt source specialize = some code ∧
      numerals.codes.denote code = numerals.restrict (numerals.codes.denote (d := 2) 7) specialize :=
  inferAt_stable source CubeSub.identity specialize rfl

private def boundaryConflict : Term numerals 1 :=
  .compose () (.given 7) (.cons (.literal 0 true) (.given 8) .nil)

#guard checkOn boundaryConflict (.literal 0 false)
#guard !checkOn boundaryConflict (.literal 0 true)
#guard compareOn boundaryConflict (.given 7) (.literal 0 false)
#guard !compareOn boundaryConflict (.given 7) (.literal 0 true)

end Example
end NatCubical.Glue.Sections.ComposedKanInference.RecursiveMasks
