import CubicalNestedSystemsReindex
import CubicalCanonicalFaceFactorization
import CubicalRecursiveMaskedPreservation

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems

open BoundSides (CubeSub Profile Dimension profileDimension)
open GeneratedGuard (clampClause)
open AnnotatedJudgementCheck (RawBox Row)
open LocalSystems (Branch System)

variable {family : Family} {d e f : Nat}

private theorem certification_program {term : Term family d} {result : CheckedTerm family d}
    (accepted : certify term = some result) : result.program = term := by
  unfold certify at accepted
  split at accepted
  · cases accepted
  · cases Option.some.inj accepted
    rfl

private theorem certify_found (term : Term family d) {code : family.Code d}
    (accepted : term.inferCode = some code) :
    ∃ result, certify term = some result ∧ result.code = code := by
  refine ⟨⟨term, code, accepted⟩, ?_, rfl⟩
  unfold certify
  split
  · rename_i absent
    rw [absent] at accepted
    cases accepted
  · rename_i resultCode resultRead
    cases Option.some.inj (resultRead.symm.trans accepted)
    rfl

private theorem checked_shape (left : CheckedTerm family e) (right : CheckedTerm family f)
    (next : CubeSub e f)
    (meaning : family.codes.denote right.code = family.restrict (family.codes.denote left.code) next) :
    right.program.SemanticShape (left.program.reindex next) := by
  obtain ⟨code, read, value⟩ := left.program.inferCode_reindex next left.accepted
  apply Term.SemanticShape.interpreted
  rw [right.accepted, read, Option.map_some, Option.map_some, meaning, value]

private theorem certify_restriction {old : CheckedTerm family e} {program : Term family f}
    (next : CubeSub e f) (same : program.SemanticShape (old.program.reindex next)) :
    ∃ result, certify program = some result ∧
      family.codes.denote result.code = family.restrict (family.codes.denote old.code) next := by
  obtain ⟨code, found, value⟩ := old.program.inferCode_reindex next old.accepted
  have exact := same.inferCode_eq
  rw [found, Option.map_some] at exact
  obtain ⟨resultCode, read, meaning⟩ := Option.map_eq_some_iff.mp exact
  obtain ⟨result, prepared, rfl⟩ := certify_found program read
  exact ⟨result, prepared, meaning.trans value⟩

private theorem chart_composite {guard : Dimension d} {first : CubeSub d e} {next : CubeSub e f}
    {chart : Profile f} (factor : FaceCharts.ChartFactor (guard.subst first) next (clampClause chart)) :
    CubeEquivalent ((first.thenDo (clampClause factor.chart)).thenDo (next.thenDo (clampClause chart)))
      ((first.thenDo next).thenDo (clampClause chart)) := by
  rw [cube_compose, cube_compose first next]
  exact factor.absorbs.before first

private theorem origin_active {face : Dimension e} {next : CubeSub e f} {chart : Profile f}
    (factor : FaceCharts.ChartFactor face next (clampClause chart)) (probe : CubeSub f g)
    (active : (Extent.formula (profileDimension chart)).holds probe) :
    (Extent.formula (profileDimension factor.chart)).holds (next.thenDo probe) := by
  have onOld := FaceCharts.chart_holds_of_absorbs (FaceCharts.canonical_consistent factor.listed) factor.absorbs
  have held := (Extent.formula (profileDimension factor.chart)).stable onOld probe
  rw [cube_compose] at held
  exact ((Extent.formula (profileDimension factor.chart)).congruent
    ((FaceCharts.chart_absorbs active).before next)).mp held

private theorem elaborate_congruent_read (expression : Expr family d) {first next : CubeSub d e}
    (equal : CubeEquivalent first next) {value : CheckedTerm family e}
    (ready : expression.elaborate first = some value) :
    ∃ result, expression.elaborate next = some result ∧ family.codes.denote result.code = family.codes.denote value.code := by
  obtain ⟨result, found, comparison⟩ := expression.elaborate_equivalent_of_some equal ready
  exact ⟨result, found, comparison.member_eq.symm⟩

private theorem code_fibre {rows : List (PointRow family d)} {base : family.context.Code d}
    (valid : (codeSystem base rows).Valid)
    {row : PointRow family d} (listed : row ∈ rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    family.type.family.projection.apply (family.restrict (family.codes.denote row.result.code) sub) =
      family.context.family.restrict (family.context.denote base) sub := by
  let branch : LocalSystems.Branch family d := ⟨row.guard, .given row.result.code⟩
  obtain ⟨code, read, above⟩ := valid.over branch (List.mem_map.mpr ⟨row, listed, rfl⟩) sub active
  change some (family.codes.rename row.result.code sub) = some code at read
  rw [← Option.some.inj read, family.codes.rename_denote] at above
  exact above

private theorem code_overlap {rows : List (PointRow family d)} {base : family.context.Code d}
    (valid : (codeSystem base rows).Valid) {left right : PointRow family d}
    (inLeft : left ∈ rows) (inRight : right ∈ rows) (sub : CubeSub d e)
    (leftOn : (Extent.formula left.guard).holds sub) (rightOn : (Extent.formula right.guard).holds sub) :
    family.restrict (family.codes.denote left.result.code) sub =
      family.restrict (family.codes.denote right.result.code) sub := by
  let first : LocalSystems.Branch family d := ⟨left.guard, .given left.result.code⟩
  let next : LocalSystems.Branch family d := ⟨right.guard, .given right.result.code⟩
  obtain ⟨a, b, l, r, same⟩ := valid.overlap first (List.mem_map.mpr ⟨left, inLeft, rfl⟩)
    next (List.mem_map.mpr ⟨right, inRight, rfl⟩) sub leftOn rightOn
  change some (family.codes.rename left.result.code sub) = some a at l
  change some (family.codes.rename right.result.code sub) = some b at r
  rw [← Option.some.inj l, ← Option.some.inj r, family.codes.rename_denote, family.codes.rename_denote] at same
  exact same

private theorem valid_from_previous {old : List (PointRow family e)} {new : List (PointRow family f)}
    {oldBase : family.context.Code e} {newBase : family.context.Code f} (next : CubeSub e f)
    (valid : (codeSystem oldBase old).Valid)
    (base : family.context.denote newBase = family.context.family.restrict (family.context.denote oldBase) next)
    (matching : ∀ row ∈ new, ∀ {g} (probe : CubeSub f g),
      (Extent.formula row.guard).holds probe →
      ∃ previous ∈ old, (Extent.formula previous.guard).holds (next.thenDo probe) ∧
        family.restrict (family.codes.denote row.result.code) probe =
          family.restrict (family.codes.denote previous.result.code) (next.thenDo probe)) :
    (codeSystem newBase new).Valid := by
  constructor
  · intro branch member g probe active
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
    replace active : (Extent.formula row.guard).holds probe := active
    obtain ⟨previous, present, oldActive, value⟩ := matching row listed probe active
    refine ⟨family.codes.rename row.result.code probe, rfl, ?_⟩
    rw [family.codes.rename_denote]
    change family.type.family.projection.apply (family.restrict (family.codes.denote row.result.code) probe) =
      family.context.family.restrict (family.context.denote newBase) probe
    rw [value, code_fibre valid present _ oldActive, base, family.context.family.compose]
  · intro left inLeft right inRight g probe first second
    obtain ⟨l, lListed, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨r, rListed, rfl⟩ := List.mem_map.mp inRight
    obtain ⟨a, aListed, aActive, aValue⟩ := matching l lListed probe first
    obtain ⟨b, bListed, bActive, bValue⟩ := matching r rListed probe second
    refine ⟨family.codes.rename l.result.code probe, family.codes.rename r.result.code probe, rfl, rfl, ?_⟩
    rw [family.codes.rename_denote, family.codes.rename_denote]
    change family.restrict (family.codes.denote l.result.code) probe =
      family.restrict (family.codes.denote r.result.code) probe
    rw [aValue, bValue]
    exact code_overlap valid aListed bListed (next.thenDo probe) aActive bActive

private theorem line_extent (sides : Lines family d) (sub : CubeSub d e) (probe : CubeSub e f)
    {program : Rows family e} {rows : List (Row family.codes.language e)}
    (checked : sides.elaborate sub = some program) (codes : program.inferCode = some rows) :
    (∃ row ∈ rows, (Extent.formula row.guard).holds probe) ↔
      ∃ side ∈ sides.written, (Extent.formula side.1).holds (sub.thenDo probe) := by
  obtain ⟨writtenCodes, ready, origins⟩ := sides.elaborated_codes sub checked
  cases Option.some.inj (ready.symm.trans codes)
  constructor
  · rintro ⟨row, listed, active⟩
    obtain ⟨side, original, chart, chartIn, _, guard, _, _⟩ := (origins row).mp listed
    have pulled := (FaceCharts.covers_iff _ probe).mpr ⟨chart, chartIn, guard ▸ active⟩
    rw [← Extent.formula_pull] at pulled
    exact ⟨side, original, pulled⟩
  · rintro ⟨side, listed, active⟩
    have pulled : (Extent.formula (side.1.subst sub)).holds probe := by
      rw [← Extent.formula_pull]
      exact active
    obtain ⟨chart, chartIn, exposed⟩ := (FaceCharts.covers_iff _ _).mp pulled
    have all := (sides.elaborate_defined sub).mp (by simp [checked]) side listed chart chartIn
    obtain ⟨result, ready⟩ := Option.isSome_iff_exists.mp all
    exact ⟨⟨profileDimension chart, result.code⟩,
      (origins _).mpr ⟨side, listed, chart, chartIn, result, rfl, rfl, ready⟩, exposed⟩

private theorem checked_compose (base : family.context.Code (d+1)) (cap : CheckedTerm family d)
    (sides : Rows family d) (rows : List (Row family.codes.language d))
    (read : sides.inferCode = some rows) (code : family.Code d)
    (accepted : (Term.compose base cap.program sides).inferCode = some code) :
    ∃ valid : RawBox.Valid family.codes.projection ⟨base, cap.code, rows⟩,
      family.kernel.result ⟨base, cap.code, rows⟩ valid = code := by
  let raw : RawBox family.codes.language family.context d := ⟨base, cap.code, rows⟩
  by_cases ready : raw.check family.codes.projection = true
  · let valid := (raw.check_iff family.codes.projection).mp ready
    exact ⟨valid, by simpa [Term.inferCode, cap.accepted, read, raw, ready, valid] using accepted⟩
  · simp [Term.inferCode, cap.accepted, read, raw, ready] at accepted

private theorem certify_compose (base : family.context.Code (d+1)) (cap : CheckedTerm family d)
    (sides : Rows family d) (rows : List (Row family.codes.language d))
    (read : sides.inferCode = some rows)
    (valid : RawBox.Valid family.codes.projection ⟨base, cap.code, rows⟩) :
    ∃ result, certify (Term.compose base cap.program sides) = some result ∧
      result.code = family.kernel.result ⟨base, cap.code, rows⟩ valid := by
  let raw : RawBox family.codes.language family.context d := ⟨base, cap.code, rows⟩
  have ready := (raw.check_iff family.codes.projection).mpr valid
  apply certify_found
  simp [Term.inferCode, cap.accepted, read, raw, ready]

/-- Directly rechecking a nested expression in a further cube preserves
success and the restricted actual member, including across changes in
a system's canonical cover or in the selected full row. -/
theorem Expr.elaborate_stable : {family : Family} → {d e f : Nat} → (expression : Expr family d) →
    (first : CubeSub d e) → (next : CubeSub e f) →
    {old : CheckedTerm family e} → expression.elaborate first = some old →
    ∃ result, expression.elaborate (first.thenDo next) = some result ∧
      family.codes.denote result.code = family.restrict (family.codes.denote old.code) next
  | family, _, _, _, .ordinary term, first, next, old, accepted => by
    have oldProgram := certification_program accepted
    have read := old.accepted
    rw [oldProgram] at read
    obtain ⟨code, checked, meaning⟩ := RecursiveMasks.inferAt_stable term first next read
    obtain ⟨result, ready, exactCode⟩ := certify_found _ checked
    exact ⟨result, ready, (congrArg family.codes.denote exactCode).trans meaning⟩
  | _, _, _, _, .unary rule child, first, next, old, accepted => by
    obtain ⟨prior, read, picked⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨childResult, childReady, meaning⟩ := elaborate_stable child first next read
    have same : (Term.unary rule childResult.program).SemanticShape (old.program.reindex next) := by
      rw [certification_program picked]
      exact .unary rule (checked_shape prior childResult next meaning)
    obtain ⟨result, ready, correct⟩ := certify_restriction next same
    exact ⟨result, by simp [Expr.elaborate, childReady, ready], correct⟩
  | _, _, _, _, .binary rule left right, first, next, old, accepted => by
    obtain ⟨l, lRead, more⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨r, rRead, picked⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨lNew, lReady, lValue⟩ := elaborate_stable left first next lRead
    obtain ⟨rNew, rReady, rValue⟩ := elaborate_stable right first next rRead
    have same : (Term.binary rule lNew.program rNew.program).SemanticShape (old.program.reindex next) := by
      rw [certification_program picked]
      exact .binary rule (checked_shape l lNew next lValue) (checked_shape r rNew next rValue)
    obtain ⟨result, ready, correct⟩ := certify_restriction next same
    exact ⟨result, by simp [Expr.elaborate, lReady, rReady, ready], correct⟩
  | family, d, e, f, .compose base cap sides, first, next, old, accepted => by
    obtain ⟨oldCap, capRead, outer⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨oldSides, sidesRead, certified⟩ := Option.bind_eq_some_iff.mp outer
    have resultRead := old.accepted
    rw [certification_program certified] at resultRead
    obtain ⟨oldRows, oldRead, oldOrigin⟩ := sides.elaborated_codes first sidesRead
    obtain ⟨oldValid, codeEq⟩ := checked_compose _ oldCap oldSides oldRows oldRead old.code resultRead
    obtain ⟨newCap, newCapRead, capValue⟩ := elaborate_stable cap first next capRead
    have continueLine (source : Dimension d × Expr family (d+1)) (listed : source ∈ sides.written)
        (chart : Profile f) (inChart : chart ∈ FaceCharts.canonical (source.1.subst (first.thenDo next))) :
        ∃ factor : FaceCharts.ChartFactor (source.1.subst first) next (clampClause chart),
          ∃ before : CheckedTerm family (e+1), ∃ after : CheckedTerm family (f+1),
            (⟨profileDimension factor.chart, before.code⟩ : Row family.codes.language e) ∈ oldRows ∧
            source.2.elaborate ((first.thenDo next).thenDo (clampClause chart)).lift = some after ∧
            family.codes.denote after.code =
              family.restrict (family.codes.denote before.code) (next.thenDo (clampClause chart)).lift := by
      have active := FaceCharts.canonical_active inChart
      rw [← Dimension.subst_compose] at active
      let factor := FaceCharts.factorOfActive (source.1.subst first) next (clampClause chart) active
      have defined := (sides.elaborate_defined first).mp (by simp [sidesRead]) source listed factor.chart factor.listed
      obtain ⟨before, prior⟩ := Option.isSome_iff_exists.mp defined
      have smaller := sides.body_smaller listed
      obtain ⟨restricted, ready, value⟩ := elaborate_stable source.2
        (first.thenDo (clampClause factor.chart)).lift (next.thenDo (clampClause chart)).lift prior
      have coherent : CubeEquivalent
          ((first.thenDo (clampClause factor.chart)).lift.thenDo (next.thenDo (clampClause chart)).lift)
          ((first.thenDo next).thenDo (clampClause chart)).lift := by
        rw [CubeSub.lift_compose]
        exact (chart_composite (first := first) factor).lift
      obtain ⟨after, readyAfter, same⟩ := elaborate_congruent_read source.2 coherent ready
      refine ⟨factor, before, after, ?_, readyAfter, same.trans value⟩
      exact (oldOrigin _).mpr ⟨source, listed, factor.chart, factor.listed, before, rfl, rfl, prior⟩
    obtain ⟨newSides, sidesReady⟩ := Option.isSome_iff_exists.mp
      ((sides.elaborate_defined (first.thenDo next)).mpr (by
        intro source listed chart active
        obtain ⟨_, _, _, _, ready, _⟩ := continueLine source listed chart active
        simp [ready]))
    obtain ⟨newRows, rowRead, newOrigin⟩ := sides.elaborated_codes (first.thenDo next) sidesReady
    let raw : RawBox family.codes.language family.context e :=
      ⟨family.context.rename base first.lift, oldCap.code, oldRows⟩
    let pulled := raw.reindex next
    let new : RawBox family.codes.language family.context f :=
      ⟨family.context.rename base (first.thenDo next).lift, newCap.code, newRows⟩
    have pullValid := oldValid.reindex next
    let checked := pulled.certify family.codes.projection ((pulled.check_iff _).mpr pullValid)
    have branchCover {g : Nat} (probe : CubeSub f g) : pulled.Covered probe → new.Covered probe := by
      intro active
      have old := (RecursiveMasks.raw_covered_pull raw next probe).mp active
      have covered := (line_extent sides first (next.thenDo probe) sidesRead oldRead).mp old
      rw [← cube_compose] at covered
      exact (line_extent sides (first.thenDo next) probe sidesReady rowRead).mpr covered
    have sameLine {g : Nat} (probe : CubeSub f g) (row : Row family.codes.language f)
        (listed : row ∈ new.rows) (active : (Extent.formula row.guard).holds probe) :
        ∃ prev ∈ pulled.rows, (Extent.formula prev.guard).holds probe ∧ RawBox.rowAt prev probe = RawBox.rowAt row probe := by
      obtain ⟨source, original, chart, inChart, result, faceEq, codeEq', current⟩ := (newOrigin row).mp listed
      obtain ⟨factor, before, after, beforeIn, prepared, meaning⟩ := continueLine source original chart inChart
      have sameResult := Option.some.inj (current.symm.trans prepared)
      subst after
      let oldRow : Row family.codes.language e := ⟨profileDimension factor.chart, before.code⟩
      have onChart : (Extent.formula (profileDimension chart)).holds probe := faceEq ▸ active
      have beforeActive : (Extent.formula (oldRow.guard.subst next)).holds probe := by
        rw [← Extent.formula_pull]
        exact origin_active factor probe onChart
      refine ⟨oldRow.reindex next, List.mem_map.mpr ⟨oldRow, beforeIn, rfl⟩, beforeActive, ?_⟩
      change family.restrict (family.codes.denote (family.codes.rename before.code next.lift)) probe.lift =
        family.restrict (family.codes.denote row.line) probe.lift
      rw [family.codes.rename_denote, codeEq', meaning]
      exact (RecursiveMasks.restrict_chart (family.codes.denote before.code) next chart probe onChart).symm
    have baseEq : family.context.denote pulled.parameter = family.context.denote new.parameter := by
      change family.context.denote (family.context.rename (family.context.rename base first.lift) next.lift) =
        family.context.denote (family.context.rename base (first.thenDo next).lift)
      rw [family.context.rename_denote, family.context.rename_denote, family.context.rename_denote,
        family.context.family.compose, CubeSub.lift_compose]
    have capEq : family.codes.denote pulled.cap = family.codes.denote new.cap :=
      (family.codes.rename_denote oldCap.code next).trans capValue.symm
    let cover := RawBox.CoverReplacement.of_matches (next := new) checked baseEq capEq branchCover sameLine
    obtain ⟨valid, sameResult⟩ := family.kernel.result_cover pullValid cover
    obtain ⟨result, successful, codeRead⟩ := certify_compose new.parameter newCap newSides newRows rowRead valid
    refine ⟨result, by simp [Expr.elaborate, newCapRead, sidesReady, new, successful], ?_⟩
    let original := raw.certify family.codes.projection ((raw.check_iff _).mpr oldValid)
    have identifies : checked.box = original.box.pull next := original.reindex_box next checked
    calc
      family.codes.denote result.code = family.codes.denote (family.kernel.result pulled pullValid) :=
        (congrArg family.codes.denote codeRead).trans sameResult
      _ = family.type.kan.compose checked.box checked.allowed := family.kernel.result_exact pulled pullValid
      _ = family.type.kan.compose (original.box.pull next) (Cofibrations.original.pull original.allowed next) :=
        family.type.kan.compose_equal identifies _ _
      _ = family.restrict (family.type.kan.compose original.box original.allowed) next :=
        (family.type.kan.natural original.box original.allowed next).symm
      _ = family.restrict (family.codes.denote old.code) next := by
        rw [← family.kernel.result_exact raw oldValid, codeEq]
  | family, d, e, f, .system base branches, first, next, old, accepted => by
    obtain ⟨oldRows, oldRead, oldResult⟩ := Option.bind_eq_some_iff.mp accepted
    let oldBase := family.context.rename base first
    let newBase := family.context.rename base (first.thenDo next)
    have oldSolved : finishSystem oldBase oldRows = some old := oldResult
    obtain ⟨valid, full⟩ := (finishSystem_iff oldBase oldRows).mp (by simp [oldSolved])
    have continuePoint (source : Dimension d × Expr family d) (listed : source ∈ branches.written)
        (chart : Profile f) (inChart : chart ∈ FaceCharts.canonical (source.1.subst (first.thenDo next))) :
        ∃ factor : FaceCharts.ChartFactor (source.1.subst first) next (clampClause chart),
          ∃ before : CheckedTerm family e, ∃ after : CheckedTerm family f,
            (⟨profileDimension factor.chart, before⟩ : PointRow family e) ∈ oldRows ∧
            source.2.elaborate ((first.thenDo next).thenDo (clampClause chart)) = some after ∧
            family.codes.denote after.code =
              family.restrict (family.codes.denote before.code) (next.thenDo (clampClause chart)) := by
      have active := FaceCharts.canonical_active inChart
      rw [← Dimension.subst_compose] at active
      let factor := FaceCharts.factorOfActive (source.1.subst first) next (clampClause chart) active
      have defined := (branches.elaborate_defined first).mp (by simp [oldRead]) source listed factor.chart factor.listed
      obtain ⟨before, prior⟩ := Option.isSome_iff_exists.mp defined
      have smaller := branches.body_smaller listed
      obtain ⟨restricted, ready, value⟩ := elaborate_stable source.2
        (first.thenDo (clampClause factor.chart)) (next.thenDo (clampClause chart)) prior
      obtain ⟨after, readyAfter, same⟩ := elaborate_congruent_read source.2
        (chart_composite (first := first) factor) ready
      refine ⟨factor, before, after, ?_, readyAfter, same.trans value⟩
      exact (branches.elaborated_member first oldRead _).mpr ⟨source, listed, factor.chart, factor.listed, rfl, prior⟩
    obtain ⟨newRows, newRead⟩ := Option.isSome_iff_exists.mp
      ((branches.elaborate_defined (first.thenDo next)).mpr (by
        intro source listed chart active
        obtain ⟨_, _, _, _, ready, _⟩ := continuePoint source listed chart active
        simp [ready]))
    have matching (row : PointRow family f) (listed : row ∈ newRows)
        {g : Nat} (probe : CubeSub f g) (active : (Extent.formula row.guard).holds probe) :
        ∃ previous ∈ oldRows, (Extent.formula previous.guard).holds (next.thenDo probe) ∧
          family.restrict (family.codes.denote row.result.code) probe =
            family.restrict (family.codes.denote previous.result.code) (next.thenDo probe) := by
      obtain ⟨source, original, chart, inChart, guard, current⟩ :=
        (branches.elaborated_member (first.thenDo next) newRead row).mp listed
      obtain ⟨factor, before, after, present, ready, meaning⟩ := continuePoint source original chart inChart
      have same := Option.some.inj (current.symm.trans ready)
      subst after
      have onChart : (Extent.formula (profileDimension chart)).holds probe := guard ▸ active
      refine ⟨⟨profileDimension factor.chart, before⟩, present, origin_active factor probe onChart, ?_⟩
      rw [meaning]
      change family.type.family.total.restrict
          (family.type.family.total.restrict (family.codes.denote before.code) (next.thenDo (clampClause chart))) probe =
        family.type.family.total.restrict (family.codes.denote before.code) (next.thenDo probe)
      rw [family.type.family.total.compose, cube_compose]
      exact family.type.family.total.congruent _ ((FaceCharts.chart_absorbs onChart).before next)
    have baseEq : family.context.denote newBase = family.context.family.restrict (family.context.denote oldBase) next := by
      unfold newBase oldBase
      rw [family.context.rename_denote, family.context.rename_denote, family.context.family.compose]
    have newValid := valid_from_previous next valid baseEq matching
    have beforeOn : (Extent.formula (codeSystem oldBase oldRows).face).holds next :=
      (Extent.formula _).stable full next
    have coverage := (branches.elaborated_extent first oldRead oldBase next).mp beforeOn
    have newFull := (branches.elaborated_extent (first.thenDo next) newRead newBase CubeSub.identity).mpr
      (by rw [cube_right_identity]; exact coverage)
    obtain ⟨result, ready⟩ := Option.isSome_iff_exists.mp
      ((finishSystem_iff newBase newRows).mpr ⟨newValid, newFull⟩)
    obtain ⟨row, present, selected, onRow⟩ := finishSystem_member newBase newRows ready
    obtain ⟨previous, previousIn, beforeActive, value⟩ := matching row present CubeSub.identity onRow
    rw [cube_right_identity] at beforeActive value
    have sem : family.codes.denote row.result.code =
        family.restrict (family.codes.denote previous.result.code) next :=
      (family.type.family.total.identity _).symm.trans value
    exact ⟨result, by simp [Expr.elaborate, newRead, newBase, ready],
      (congrArg (fun result => family.codes.denote result.code) selected).symm.trans
        (sem.trans (finishSystem_agrees oldBase oldRows oldSolved next previousIn beforeActive).symm)⟩
termination_by _family _d _e _f expression => sizeOf expression
decreasing_by
  all_goals simp_wf
  all_goals omega


/-- Rechecking the written side system after a signed pull may change
its canonical cover. It preserves the whole line wherever a new row
is active and realizes precisely the pulled original extent. -/
theorem Lines.elaborate_cover_stable (sides : Lines family d)
    (first : CubeSub d e) (next : CubeSub e f) {old : Rows family e}
    {oldRows : List (Row family.codes.language e)}
    (sidesRead : sides.elaborate first = some old) (oldRead : old.inferCode = some oldRows) :
    ∃ newSides newRows, sides.elaborate (first.thenDo next) = some newSides ∧
      newSides.inferCode = some newRows ∧
      (∀ {g} (probe : CubeSub f g),
        (∃ row ∈ oldRows, (Extent.formula row.guard).holds (next.thenDo probe)) ↔
          ∃ row ∈ newRows, (Extent.formula row.guard).holds probe) ∧
      (∀ {g} (probe : CubeSub f g) (row : Row family.codes.language f), row ∈ newRows →
        (Extent.formula row.guard).holds probe →
        ∃ previous ∈ oldRows, (Extent.formula previous.guard).holds (next.thenDo probe) ∧
          RawBox.rowAt previous (next.thenDo probe) = RawBox.rowAt row probe) := by
  obtain ⟨prior, recognized, oldOrigin⟩ := sides.elaborated_codes first sidesRead
  cases Option.some.inj (recognized.symm.trans oldRead)
  have continueLine (source : Dimension d × Expr family (d+1)) (listed : source ∈ sides.written)
      (chart : Profile f) (inChart : chart ∈ FaceCharts.canonical (source.1.subst (first.thenDo next))) :
      ∃ factor : FaceCharts.ChartFactor (source.1.subst first) next (clampClause chart),
        ∃ before : CheckedTerm family (e+1), ∃ after : CheckedTerm family (f+1),
          (⟨profileDimension factor.chart, before.code⟩ : Row family.codes.language e) ∈ oldRows ∧
          source.2.elaborate ((first.thenDo next).thenDo (clampClause chart)).lift = some after ∧
          family.codes.denote after.code =
            family.restrict (family.codes.denote before.code) (next.thenDo (clampClause chart)).lift := by
    have active := FaceCharts.canonical_active inChart
    rw [← Dimension.subst_compose] at active
    let factor := FaceCharts.factorOfActive (source.1.subst first) next (clampClause chart) active
    have defined := (sides.elaborate_defined first).mp (by simp [sidesRead]) source listed factor.chart factor.listed
    obtain ⟨before, prior⟩ := Option.isSome_iff_exists.mp defined
    obtain ⟨restricted, ready, value⟩ := source.2.elaborate_stable
      (first.thenDo (clampClause factor.chart)).lift (next.thenDo (clampClause chart)).lift prior
    have coherent : CubeEquivalent
        ((first.thenDo (clampClause factor.chart)).lift.thenDo (next.thenDo (clampClause chart)).lift)
        ((first.thenDo next).thenDo (clampClause chart)).lift := by
      rw [CubeSub.lift_compose]
      exact (chart_composite (first := first) factor).lift
    obtain ⟨after, readyAfter, same⟩ := elaborate_congruent_read source.2 coherent ready
    refine ⟨factor, before, after, ?_, readyAfter, same.trans value⟩
    exact (oldOrigin _).mpr ⟨source, listed, factor.chart, factor.listed, before, rfl, rfl, prior⟩
  obtain ⟨newSides, sidesReady⟩ := Option.isSome_iff_exists.mp
    ((sides.elaborate_defined (first.thenDo next)).mpr (by
      intro source listed chart active
      obtain ⟨_, _, _, _, ready, _⟩ := continueLine source listed chart active
      simp [ready]))
  obtain ⟨newRows, rowRead, newOrigin⟩ := sides.elaborated_codes (first.thenDo next) sidesReady
  refine ⟨newSides, newRows, sidesReady, rowRead, ?_, ?_⟩
  · intro g probe
    exact ((line_extent sides first (next.thenDo probe) sidesRead recognized).trans
      (by rw [cube_compose])).trans (line_extent sides (first.thenDo next) probe sidesReady rowRead).symm
  · intro g probe row listed active
    obtain ⟨source, original, chart, inChart, result, faceEq, codeEq, current⟩ := (newOrigin row).mp listed
    obtain ⟨factor, before, after, beforeIn, prepared, meaning⟩ := continueLine source original chart inChart
    have sameResult := Option.some.inj (current.symm.trans prepared)
    subst after
    let oldRow : Row family.codes.language e := ⟨profileDimension factor.chart, before.code⟩
    have onChart : (Extent.formula (profileDimension chart)).holds probe := faceEq ▸ active
    refine ⟨oldRow, beforeIn, origin_active factor probe onChart, ?_⟩
    change family.restrict (family.codes.denote before.code) (next.thenDo probe).lift =
      family.restrict (family.codes.denote row.line) probe.lift
    rw [codeEq, meaning, RecursiveMasks.restrict_chart (family.codes.denote before.code) next chart probe onChart,
      ← CubeSub.lift_compose next probe]
    exact (family.type.family.total.compose _ _ _).symm

theorem Expr.inferAt_stable (expression : Expr family d) (first : CubeSub d e) (next : CubeSub e f)
    {code : family.Code e} (accepted : expression.inferAt first = some code) :
    ∃ result, expression.inferAt (first.thenDo next) = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next := by
  obtain ⟨old, read, rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨new, checked, value⟩ := expression.elaborate_stable first next read
  exact ⟨new.code, by simp [Expr.inferAt, checked], value⟩

def Expr.acceptedExtent (expression : Expr family d) : Extent d where
  holds sub := (expression.inferAt sub).isSome = true
  stable accepted next := by
    obtain ⟨code, ready⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨result, checked, _⟩ := expression.inferAt_stable _ next ready
    simp [checked]
  congruent equal := by
    have agrees := congrArg Option.isSome (expression.inferAt_equivalent equal)
    simp only [Option.isSome_map] at agrees
    rw [agrees]

def Expr.acceptedSection (expression : Expr family d) :
    Partial family.type.family.total expression.acceptedExtent where
  value sub active := family.codes.denote ((expression.inferAt sub).get active)
  natural sub next active after := by
    let code := (expression.inferAt sub).get active
    have read : expression.inferAt sub = some code := Option.eq_some_of_isSome active
    obtain ⟨result, checked, value⟩ := expression.inferAt_stable sub next read
    change family.restrict (family.codes.denote code) next =
      family.codes.denote ((expression.inferAt (sub.thenDo next)).get after)
    rw [Option.get_of_eq_some after checked]
    exact value.symm
  congruent {e} {first next} equal active after := by
    have agrees := expression.inferAt_equivalent equal
    rw [Option.eq_some_of_isSome active, Option.eq_some_of_isSome after,
      Option.map_some, Option.map_some] at agrees
    exact Option.some.inj agrees

def Expr.checkOn (expression : Expr family d) (face : Dimension d) : Bool :=
  (FaceCharts.canonical face).all (fun chart => (expression.inferAt (clampClause chart)).isSome)

theorem Expr.checkOn_iff (expression : Expr family d) (face : Dimension d) :
    expression.checkOn face = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula face).holds sub → expression.acceptedExtent.holds sub := by
  simp only [Expr.checkOn, List.all_eq_true]
  constructor
  · intro all e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff face sub).mp active
    have accepted : expression.acceptedExtent.holds (clampClause chart) := all chart listed
    exact (expression.acceptedExtent.congruent (FaceCharts.chart_absorbs onChart)).mp
      (expression.acceptedExtent.stable accepted sub)
  · intro covered chart listed
    exact covered _ (FaceCharts.canonical_active listed)

namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def side : Expr numerals 3 :=
  .system () (.cons (.literal 1 true) (.ordinary (.given 7))
    (.cons (.literal 2 true) (.ordinary (.given 7)) .nil))

private def nestedCover : Expr numerals 2 :=
  .compose () (.ordinary (.given 7)) (.cons (.join (.literal 0 true) (.literal 1 true)) side .nil)

private def fixedFirst : CubeSub 2 1 := fun position =>
  if position.val = 0 then .bottom else .literal 0 true

#guard (side.inferAt CubeSub.identity).isNone
#guard (nestedCover.inferAt CubeSub.identity : Option Nat) == some 7
#guard (nestedCover.inferAt fixedFirst : Option Nat) == some 7

theorem after_cover_shrinks :
    ∃ result, nestedCover.inferAt fixedFirst = some result ∧
      numerals.codes.denote result = numerals.restrict (numerals.codes.denote (d := 2) 7) fixedFirst :=
  nestedCover.inferAt_stable CubeSub.identity fixedFirst rfl

end Example


end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems
