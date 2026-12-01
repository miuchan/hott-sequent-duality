import CubicalCanonicalFaceCharts

namespace NatCubical.Glue.Sections.DimensionDescent

open BoundSides (CubeSub Dimension Profile profileDimension signed)
open CCHMGeometry (Clause Consistent Formula Literal clamp opposite)
open GeneratedGuard (clampClause)

private def Satisfies (valuation : Literal → Bool) (chart : Clause) : Prop :=
  ∀ literal ∈ chart, valuation literal = true

private theorem clamp_positive (chart : Clause) (valuation : Literal → Bool)
    {literal : Literal} (member : literal ∈ chart) :
    clamp chart valuation literal = true := by
  simp [clamp, member]

private theorem clamp_negative {chart : Clause} (consistent : Consistent chart)
    (valuation : Literal → Bool) {literal : Literal} (member : opposite literal ∈ chart) :
    clamp chart valuation literal = false := by
  have absent : literal ∉ chart := fun found => consistent literal found member
  simp [clamp, absent, member]

private theorem clamp_idempotent (chart : Clause) (valuation : Literal → Bool) :
    clamp chart (clamp chart valuation) = clamp chart valuation := by
  funext literal
  unfold clamp
  split
  · rfl
  · split <;> simp_all

private theorem clamp_below {chart : Clause} {valuation : Literal → Bool}
    (active : Satisfies valuation chart) :
    ∀ literal, clamp chart valuation literal = true → valuation literal = true := by
  intro literal agrees
  by_cases present : literal ∈ chart
  · exact active literal present
  · by_cases oppositePresent : opposite literal ∈ chart
    · simp [clamp, present, oppositePresent] at agrees
    · simpa [clamp, present, oppositePresent] using agrees

private theorem overlap_consistent {first next : Clause}
    (firstValid : Consistent first) (nextValid : Consistent next)
    {valuation : Literal → Bool} (actual : Satisfies (clamp first valuation) next) :
    Consistent (first ++ next) := by
  intro literal present oppositePresent
  rcases List.mem_append.mp present with atFirst | atNext
  · rcases List.mem_append.mp oppositePresent with atFirstOpp | atNextOpp
    · exact firstValid _ atFirst atFirstOpp
    · have oppositeMarked : opposite (opposite literal) ∈ first := by simpa using atFirst
      exact Bool.noConfusion ((clamp_negative firstValid valuation oppositeMarked).symm.trans
        (actual _ atNextOpp))
  · rcases List.mem_append.mp oppositePresent with atFirstOpp | atNextOpp
    · exact Bool.noConfusion ((clamp_negative firstValid valuation atFirstOpp).symm.trans
        (actual _ atNext))
    · exact nextValid _ atNext atNextOpp

private theorem clamp_overlap {first next : Clause} (consistent : Consistent (first ++ next))
    (valuation : Literal → Bool) :
    clamp next (clamp first valuation) = clamp (first ++ next) valuation := by
  funext literal
  by_cases found : literal ∈ next
  · exact (clamp_positive next _ found).trans
      (clamp_positive _ _ (List.mem_append_right _ found)).symm
  · by_cases oppositeFound : opposite literal ∈ next
    · have absentInFirst : literal ∉ first := fun present =>
        consistent literal (List.mem_append_left _ present) (List.mem_append_right _ oppositeFound)
      simp [clamp, List.mem_append, found, oppositeFound, absentInFirst]
    · simp [clamp, List.mem_append, found, oppositeFound]

/-- Dimension data coupled with the signed literals of their endpoint chart. -/
abbrev FormulaRow := Clause × Formula

def Compatible (rows : List FormulaRow) : Prop :=
  (∀ row ∈ rows, Consistent row.1) ∧
  (∀ first ∈ rows, ∀ next ∈ rows, Consistent (first.1 ++ next.1) →
    ∀ valuation, first.2.eval (clamp (first.1 ++ next.1) valuation) =
      next.2.eval (clamp (first.1 ++ next.1) valuation))

def OnCylinders (rows : List FormulaRow) (global : Formula) : Prop :=
  ∀ row ∈ rows, ∀ valuation, global.eval (clamp row.1 valuation) = row.2.eval (clamp row.1 valuation)

/-- Extend the local readings to the upward closure of their one-points. -/
def extend : List FormulaRow → Formula
  | [] => .bottom
  | (chart, term) :: rest =>
    .join (.meet (CCHMGeometry.clauseFormula chart) (CCHMGeometry.specialize chart term))
      (extend rest)

theorem eval_extend (rows : List FormulaRow) (valuation : Literal → Bool) :
    (extend rows).eval valuation = true ↔
      ∃ row ∈ rows, Satisfies valuation row.1 ∧ row.2.eval (clamp row.1 valuation) = true := by
  induction rows with
  | nil => simp [extend, Formula.eval]
  | cons row rest ih =>
    obtain ⟨chart, term⟩ := row
    simp only [extend, Formula.eval, Bool.or_eq_true, Bool.and_eq_true,
      CCHMGeometry.eval_clauseFormula, CCHMGeometry.eval_specialize, ih]
    constructor
    · rintro (⟨active, localTrue⟩ | ⟨row, found, active, localTrue⟩)
      · exact ⟨(chart, term), List.mem_cons_self, active, localTrue⟩
      · exact ⟨row, List.mem_cons_of_mem _ found, active, localTrue⟩
    · rintro ⟨row, found, active, localTrue⟩
      rcases List.mem_cons.mp found with rfl | found
      · exact Or.inl ⟨active, localTrue⟩
      · exact Or.inr ⟨row, found, active, localTrue⟩

theorem extend_exact {rows : List FormulaRow} (compatible : Compatible rows) :
    OnCylinders rows (extend rows) := by
  intro chart listed valuation
  apply Bool.eq_iff_iff.mpr
  rw [eval_extend]
  constructor
  · rintro ⟨other, found, active, localTrue⟩
    have consistent := overlap_consistent (compatible.1 chart listed)
      (compatible.1 other found) active
    rw [clamp_overlap consistent] at localTrue
    have same := compatible.2 chart listed other found consistent valuation
    rw [← same, ← clamp_overlap consistent] at localTrue
    exact CCHMGeometry.eval_monotone chart.2 (clamp_below active) localTrue
  · intro localTrue
    refine ⟨chart, listed, fun _ member => clamp_positive _ _ member, ?_⟩
    rw [clamp_idempotent]
    exact localTrue

theorem extend_least {rows : List FormulaRow} {global : Formula} (matchesRows : OnCylinders rows global)
    (valuation : Literal → Bool) (computed : (extend rows).eval valuation = true) :
    global.eval valuation = true := by
  obtain ⟨row, listed, active, localTrue⟩ := (eval_extend rows valuation).mp computed
  rw [← matchesRows row listed valuation] at localTrue
  exact CCHMGeometry.eval_monotone global (clamp_below active) localTrue

private theorem signed_mem (chart : Profile d) (name : Fin d) (side : Bool) :
    (name.val, side) ∈ signed chart ↔ (name, side) ∈ chart := by
  constructor
  · intro included
    obtain ⟨⟨stored, sign⟩, listed, equal⟩ := List.mem_map.mp included
    have sameName : stored = name := Fin.ext (congrArg Prod.fst equal)
    have sameSign : sign = side := congrArg (fun l : Literal => l.2) equal
    simpa only [sameName, sameSign] using listed
  · intro included
    exact List.mem_map.mpr ⟨(name, side), included, rfl⟩

theorem eval_clampClause (term : Dimension d) {chart : Profile d} (valid : Consistent (signed chart))
    (valuation : Literal → Bool) :
    (term.subst (clampClause chart)).erase.eval valuation = term.erase.eval (clamp (signed chart) valuation) := by
  induction term with
  | bottom => rfl
  | top => rfl
  | meet left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.erase, Formula.eval, ihLeft, ihRight]
  | join left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.erase, Formula.eval, ihLeft, ihRight]
  | literal name side =>
    change ((clampClause chart name).signed side).erase.eval valuation =
      clamp (signed chart) valuation (name.val, side)
    by_cases present : (name, side) ∈ chart
    · rw [GeneratedGuard.clampClause_endpoint valid present,
        clamp_positive _ _ ((signed_mem chart name side).mpr present)]
      cases side <;> rfl
    · by_cases oppositePresent : (name, !side) ∈ chart
      · have oppositeListed : opposite (name.val, side) ∈ signed chart :=
          (signed_mem chart name (!side)).mpr oppositePresent
        rw [GeneratedGuard.clampClause_endpoint valid oppositePresent,
          clamp_negative valid valuation oppositeListed]
        cases side <;> rfl
      · have generic := GeneratedGuard.clampClause_generic chart name
        have noPositive : (name, true) ∉ chart := by cases side <;> assumption
        have noNegative : (name, false) ∉ chart := by cases side <;> assumption
        rw [generic noPositive noNegative]
        have missing : opposite (name.val, side) ∉ signed chart :=
          fun included => oppositePresent ((signed_mem chart name (!side)).mp included)
        rw [show clamp (signed chart) valuation (name.val, side) = valuation (name.val, side) by
          simp [clamp, signed_mem chart name side, present, missing]]
        cases side <;> rfl

abbrev DimensionRow (d : Nat) := Profile d × Dimension d

def formulaRows (rows : List (DimensionRow d)) : List FormulaRow :=
  rows.map fun row => (signed row.1, row.2.erase)

/-- Reconstruct a dimension in the actual finite name context. -/
def glue : List (DimensionRow d) → Dimension d
  | [] => .bottom
  | (chart, term) :: rest => .join (.meet (profileDimension chart) (term.subst (clampClause chart))) (glue rest)

theorem eval_glue (rows : List (DimensionRow d)) (valid : ∀ row ∈ rows, Consistent (signed row.1))
    (valuation : Literal → Bool) :
    (glue rows).erase.eval valuation = (extend (formulaRows rows)).eval valuation := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨chart, term⟩ := row
    simp only [glue, Dimension.erase, Formula.eval, formulaRows, List.map_cons, extend,
      BoundSides.profileDimension_erase, CCHMGeometry.eval_specialize]
    rw [eval_clampClause term (valid _ List.mem_cons_self), ih (fun row found =>
      valid row (List.mem_cons_of_mem _ found))]
    rfl

theorem glue_exact {rows : List (DimensionRow d)} (compatible : Compatible (formulaRows rows)) :
    OnCylinders (formulaRows rows) (glue rows).erase := by
  intro row found valuation
  rw [eval_glue rows (fun row listed =>
    compatible.1 _ (List.mem_map.mpr ⟨row, listed, rfl⟩))]
  exact extend_exact compatible row found valuation

theorem glue_least {rows : List (DimensionRow d)}
    (valid : ∀ row ∈ rows, Consistent (signed row.1))
    {global : Dimension d} (matchesRows : OnCylinders (formulaRows rows) global.erase)
    (valuation : Literal → Bool) (computed : (glue rows).erase.eval valuation = true) :
    global.erase.eval valuation = true := by
  rw [eval_glue rows valid] at computed
  exact extend_least matchesRows valuation computed

/-- Unlike face normal forms, a dimension keeps clauses containing both
signs of a name. Its Boolean variables are independent. -/
def canonical (term : Dimension d) : List (Profile d) :=
  FaceCharts.minimalCandidates (fun assignment => term.erase.holds (signed assignment))

theorem canonical_sound (term : Dimension d) (valuation : Literal → Bool) :
    (FiniteCubeEnumeration.joinClauses (canonical term)).erase.eval valuation = term.erase.eval valuation := by
  open FiniteCubeEnumeration in
  apply Bool.eq_iff_iff.mpr
  rw [eval_join]
  constructor
  · rintro ⟨clause, listed, holds⟩
    apply CCHMGeometry.eval_monotone term.erase ?_ (FaceCharts.minimalCandidates_pass listed)
    intro literal present
    obtain ⟨name, member, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
    exact holds name member
  · intro evaluated
    obtain ⟨witness, listed, visible⟩ := (eval_dimension term valuation).mp evaluated
    have evaluatedAtWitness : term.erase.holds (signed (normalizedClause witness)) = true := by
      change term.erase.eval (signed (normalizedClause witness)).contains = true
      apply (eval_dimension term _).mpr
      refine ⟨witness, listed, fun literal found => List.contains_iff_mem.mpr ?_⟩
      exact List.mem_map.mpr ⟨literal, (in_normalizedClause witness literal).mpr found, rfl⟩
    obtain ⟨clause, included, covers⟩ := FaceCharts.minimalCandidates_cover
      (fun assignment => term.erase.holds (signed assignment)) _
      (normalizedClause_enumerated witness) evaluatedAtWitness
    exact ⟨clause, included, fun literal found => visible literal
      ((in_normalizedClause witness literal).mp (covers literal found))⟩

theorem canonical_eq_iff (first next : Dimension d) :
    canonical first = canonical next ↔ ∀ valuation, first.erase.eval valuation = next.erase.eval valuation := by
  constructor
  · intro equal valuation
    rw [← canonical_sound first valuation, ← canonical_sound next valuation, equal]
  · intro equal
    unfold canonical
    congr 1
    funext assignment
    exact equal (signed assignment).contains

/-- Equality on every actual generalized cube forcing the ambient face. -/
def EqualOn (mask first next : Dimension d) : Prop :=
  ∀ {e} (sub : CubeSub d e), (Extent.formula mask).holds sub →
    ∀ valuation, (first.subst sub).erase.eval valuation = (next.subst sub).erase.eval valuation

def agreeOnCharts (mask first next : Dimension d) : Prop :=
  ∀ chart ∈ FaceCharts.canonical mask, ∀ valuation,
    first.erase.eval (clamp (signed chart) valuation) = next.erase.eval (clamp (signed chart) valuation)

theorem equalOn_iff_charts (mask first next : Dimension d) :
    EqualOn mask first next ↔ agreeOnCharts mask first next := by
  constructor
  · intro equal chart listed valuation
    rw [← eval_clampClause first (FaceCharts.canonical_consistent listed),
      ← eval_clampClause next (FaceCharts.canonical_consistent listed)]
    exact equal (clampClause chart) (FaceCharts.canonical_active listed) valuation
  · intro agrees e sub active valuation
    obtain ⟨chart, listed, forced⟩ := (FaceCharts.covers_iff mask sub).mp active
    obtain ⟨chosen, member, valid, factors⟩ := GeneratedGuard.selectClause (profileDimension chart) sub forced
    rw [FaceCharts.chart_clauses, List.mem_singleton] at member
    subst chosen
    let singleton (term : Dimension d) : CubeSub 1 d := fun _ => term
    have compare (term : Dimension d) :=
      (factors.before (singleton term)) (0 : Fin 1) valuation
    apply (compare first).symm.trans
    apply Eq.trans _ (compare next)
    change (first.subst ((clampClause chart).thenDo sub)).erase.eval valuation =
      (next.subst ((clampClause chart).thenDo sub)).erase.eval valuation
    rw [← first.subst_compose, ← next.subst_compose, Dimension.erase_subst, CCHMGeometry.eval_subst]
    rw [Dimension.erase_subst (next.subst (clampClause chart)) sub, CCHMGeometry.eval_subst]
    rw [eval_clampClause first valid, eval_clampClause next valid]
    exact agrees chart listed _

theorem equalOn_reindex {mask first next : Dimension d} (same : EqualOn mask first next)
    (sub : CubeSub d e) : EqualOn (mask.subst sub) (first.subst sub) (next.subst sub) := by
  intro f further active valuation
  rw [first.subst_compose, next.subst_compose]
  rw [← Extent.formula_pull] at active
  exact same (sub.thenDo further) active valuation

private def maskedRows (mask term : Dimension d) : List (DimensionRow d) :=
  (FaceCharts.canonical mask).map fun chart => (chart, term)

private theorem maskedRows_valid (mask term : Dimension d) :
    ∀ row ∈ maskedRows mask term, Consistent (signed row.1) := by
  intro row listed
  obtain ⟨chart, inChart, rfl⟩ := List.mem_map.mp listed
  exact FaceCharts.canonical_consistent inChart

private theorem maskedRows_compatible (mask term : Dimension d) : Compatible (formulaRows (maskedRows mask term)) := by
  constructor
  · intro row found
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    exact maskedRows_valid mask term typed listed
  · intro row found next inNext _ valuation
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    obtain ⟨typedNext, listedNext, rfl⟩ := List.mem_map.mp inNext
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    obtain ⟨nextChart, _, rfl⟩ := List.mem_map.mp listedNext
    rfl

private theorem maskedGlue_at_chart (mask term : Dimension d)
    {chart : Profile d} (listed : chart ∈ FaceCharts.canonical mask) (valuation : Literal → Bool) :
    (glue (maskedRows mask term)).erase.eval (clamp (signed chart) valuation) =
      term.erase.eval (clamp (signed chart) valuation) :=
  glue_exact (maskedRows_compatible mask term) (signed chart, term.erase)
    (List.mem_map.mpr ⟨(chart, term), List.mem_map.mpr ⟨chart, listed, rfl⟩, rfl⟩) valuation

/-- A literal code for the least monotone dimension agreeing on the mask. -/
def maskedCanonical (mask term : Dimension d) : List (Profile d) :=
  canonical (glue (maskedRows mask term))

def normalize (mask term : Dimension d) : Dimension d :=
  FiniteCubeEnumeration.joinClauses (maskedCanonical mask term)

theorem normalize_sound (mask term : Dimension d) : EqualOn mask (normalize mask term) term := by
  apply (equalOn_iff_charts _ _ _).mpr
  intro chart listed valuation
  unfold normalize maskedCanonical
  rw [canonical_sound, maskedGlue_at_chart mask term listed]

private theorem maskedGlue_same {mask first next : Dimension d} (equal : agreeOnCharts mask first next)
    (valuation : Literal → Bool) :
    (glue (maskedRows mask first)).erase.eval valuation = (glue (maskedRows mask next)).erase.eval valuation := by
  have instantiate {a b : Dimension d} (agrees : agreeOnCharts mask a b) :
      OnCylinders (formulaRows (maskedRows mask a)) (glue (maskedRows mask b)).erase := by
    intro row found val
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    obtain ⟨chart, inChart, rfl⟩ := List.mem_map.mp listed
    exact (maskedGlue_at_chart mask b inChart val).trans (agrees chart inChart val).symm
  apply Bool.eq_iff_iff.mpr
  exact ⟨glue_least (maskedRows_valid mask first) (instantiate equal) valuation,
    glue_least (maskedRows_valid mask next) (instantiate (fun chart found val => (equal chart found val).symm)) valuation⟩

theorem maskedCanonical_eq_iff (mask first next : Dimension d) :
    maskedCanonical mask first = maskedCanonical mask next ↔ EqualOn mask first next := by
  constructor
  · intro codes e sub active valuation
    have firstSound := normalize_sound mask first sub active valuation
    have nextSound := normalize_sound mask next sub active valuation
    unfold normalize at firstSound
    rw [codes] at firstSound
    exact firstSound.symm.trans nextSound
  · intro equal
    exact (canonical_eq_iff _ _).mpr (maskedGlue_same ((equalOn_iff_charts _ _ _).mp equal))

def checkEqual (mask first next : Dimension d) : Bool :=
  maskedCanonical mask first == maskedCanonical mask next

theorem checkEqual_iff (mask first next : Dimension d) :
    checkEqual mask first next = true ↔ EqualOn mask first next := by
  rw [checkEqual, beq_iff_eq]
  exact maskedCanonical_eq_iff _ _ _

theorem normalize_congruent {mask first next : Dimension d} (same : EqualOn mask first next) :
    normalize mask first = normalize mask next :=
  congrArg FiniteCubeEnumeration.joinClauses ((maskedCanonical_eq_iff _ _ _).mpr same)

theorem normalize_idempotent (mask term : Dimension d) : normalize mask (normalize mask term) = normalize mask term :=
  normalize_congruent (normalize_sound mask term)

theorem normalize_reindex_compose (mask term : Dimension d) (first : CubeSub d e) (next : CubeSub e f) :
    normalize ((mask.subst first).subst next) ((normalize (mask.subst first) (term.subst first)).subst next) =
      normalize (mask.subst (first.thenDo next)) (term.subst (first.thenDo next)) := by
  rw [mask.subst_compose, ← term.subst_compose]
  apply normalize_congruent
  rw [← mask.subst_compose]
  exact equalOn_reindex (normalize_sound (mask.subst first) (term.subst first)) next

theorem normalize_reindex_congruent (mask term : Dimension d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    normalize (mask.subst first) (term.subst first) = normalize (mask.subst next) (term.subst next) := by
  have masks : Extent.formula (mask.subst first) = Extent.formula (mask.subst next) := by
    rw [← Extent.formula_pull, ← Extent.formula_pull]
    exact Extent.ext_holds (fun later => (Extent.formula mask).congruent (same.after later))
  have equalCharts := (FaceCharts.canonical_eq_iff _ _).mpr masks
  have maskSame (term : Dimension e) : normalize (mask.subst first) term = normalize (mask.subst next) term := by
    unfold normalize maskedCanonical maskedRows
    rw [equalCharts]
  rw [← maskSame (term.subst next)]
  apply normalize_congruent
  intro f further _ valuation
  rw [term.subst_compose, term.subst_compose]
  let single : CubeSub 1 d := fun _ => term
  exact ((same.after further).before single) 0 valuation

/-- The local dimension expressions of a mixed judgment at its canonical
charts. Terms may be weakened back to the original list of names. -/
structure ChartDimensions (mask : Dimension d) where
  term : (chart : Profile d) → chart ∈ FaceCharts.canonical mask → Dimension d
  agree : ∀ {first next : Profile d} (inFirst : first ∈ FaceCharts.canonical mask)
    (inNext : next ∈ FaceCharts.canonical mask), Consistent (signed (first ++ next)) →
    ∀ valuation,
      ((term first inFirst).subst (clampClause (first ++ next))).erase.eval valuation =
      ((term next inNext).subst (clampClause (first ++ next))).erase.eval valuation

namespace ChartDimensions

variable {mask : Dimension d}

def rows (family : ChartDimensions mask) : List (DimensionRow d) :=
  (FaceCharts.canonical mask).attach.map fun chart => (chart.val, family.term chart.val chart.property)

private theorem row_member (family : ChartDimensions mask) {chart : Profile d}
    (listed : chart ∈ FaceCharts.canonical mask) :
    (chart, family.term chart listed) ∈ family.rows :=
  List.mem_map.mpr ⟨⟨chart, listed⟩, List.mem_attach _ _, rfl⟩

private theorem rows_compatible (family : ChartDimensions mask) : Compatible (formulaRows family.rows) := by
  constructor
  · intro row found
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    exact FaceCharts.canonical_consistent chart.property
  · intro row found next inNext valid valuation
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    obtain ⟨nextTyped, inTyped, rfl⟩ := List.mem_map.mp inNext
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    obtain ⟨nextChart, _, rfl⟩ := List.mem_map.mp inTyped
    have joined : signed (chart.val ++ nextChart.val) = signed chart.val ++ signed nextChart.val :=
      List.map_append
    have joinedValid : Consistent (signed (chart.val ++ nextChart.val)) := joined.symm ▸ valid
    have same := family.agree chart.property nextChart.property joinedValid valuation
    simp only [eval_clampClause _ joinedValid, joined] at same
    exact same

def assemble (family : ChartDimensions mask) : Dimension d :=
  FiniteCubeEnumeration.joinClauses (canonical (glue family.rows))

theorem assemble_exact (family : ChartDimensions mask) {chart : Profile d}
    (listed : chart ∈ FaceCharts.canonical mask) (valuation : Literal → Bool) :
    ((family.assemble).subst (clampClause chart)).erase.eval valuation =
      ((family.term chart listed).subst (clampClause chart)).erase.eval valuation := by
  have valid := FaceCharts.canonical_consistent listed
  rw [eval_clampClause _ valid, eval_clampClause _ valid]
  unfold assemble
  rw [canonical_sound]
  exact glue_exact family.rows_compatible (signed chart, (family.term chart listed).erase)
    (List.mem_map.mpr ⟨_, row_member family listed, rfl⟩) valuation

theorem assemble_least (family : ChartDimensions mask) {global : Dimension d}
    (agreement : ∀ {chart : Profile d} (listed : chart ∈ FaceCharts.canonical mask) (valuation : Literal → Bool),
      (global.subst (clampClause chart)).erase.eval valuation =
        ((family.term chart listed).subst (clampClause chart)).erase.eval valuation)
    (valuation : Literal → Bool) (positive : family.assemble.erase.eval valuation = true) :
    global.erase.eval valuation = true := by
  unfold assemble at positive
  rw [canonical_sound] at positive
  apply glue_least (rows := family.rows) ?_ ?_ valuation positive
  · intro row listed
    exact family.rows_compatible.1 _ (List.mem_map.mpr ⟨row, listed, rfl⟩)
  · intro row found val
    obtain ⟨typed, listed, rfl⟩ := List.mem_map.mp found
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
    have both := agreement chart.property val
    rw [eval_clampClause _ (FaceCharts.canonical_consistent chart.property),
      eval_clampClause _ (FaceCharts.canonical_consistent chart.property)] at both
    exact both

theorem assemble_unique_on_mask (family : ChartDimensions mask) {global : Dimension d}
    (agreement : ∀ {chart : Profile d} (listed : chart ∈ FaceCharts.canonical mask) (valuation : Literal → Bool),
      (global.subst (clampClause chart)).erase.eval valuation =
        ((family.term chart listed).subst (clampClause chart)).erase.eval valuation) :
    EqualOn mask family.assemble global := by
  apply (equalOn_iff_charts _ _ _).mpr
  intro chart listed valuation
  have valid := FaceCharts.canonical_consistent listed
  rw [← eval_clampClause _ valid, ← eval_clampClause _ valid, family.assemble_exact listed, agreement listed]

end ChartDimensions

section Examples

private def name : Dimension 1 := .literal 0 true

-- Both signs must survive even though their conjunction is the zero face.
#guard canonical (.meet name name.neg) == [[(0, false), (0, true)]]
-- In the x=0 cylinder, x and 0 have the same literal canonical code.
#guard maskedCanonical name.neg name == maskedCanonical name.neg .bottom
#guard maskedCanonical (.bottom : Dimension 1) .top == []

end Examples

end NatCubical.Glue.Sections.DimensionDescent
