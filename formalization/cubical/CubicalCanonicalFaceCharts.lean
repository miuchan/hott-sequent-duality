import CubicalGeneratedGuards
import CubicalFiniteCubeEnumeration

namespace NatCubical.Glue.Sections.FaceCharts

open BoundSides (Covers CubeSub Dimension Profile profileDimension signed)
open CCHMGeometry (Consistent consistentB)
open GeneratedGuard (clampClause clampClause_forces selectClause clampClause_absorbs)
open FiniteCubeEnumeration (clauses normalizedClause normalizedClause_enumerated in_normalizedClause)

private def coversB (outer inner : Profile d) : Bool :=
  inner.all outer.contains

private theorem coversB_iff (outer inner : Profile d) : coversB outer inner = true ↔ Covers outer inner := by
  simp only [coversB, List.all_eq_true, List.contains_iff_mem, Covers]

private theorem coversB_false (outer inner : Profile d) :
    coversB outer inner = false ↔ ¬Covers outer inner := by
  rw [← coversB_iff]
  cases coversB outer inner <;> simp

private def activeB (face : Dimension d) (chart : Profile d) : Bool :=
  consistentB (signed chart) && (.face face : GeneratedGuard d).check (clampClause chart)

private theorem activeB_iff (face : Dimension d) (chart : Profile d) :
    activeB face chart = true ↔
      Consistent (signed chart) ∧ (Extent.formula face).holds (clampClause chart) := by
  simp only [activeB, Bool.and_eq_true, CCHMGeometry.consistentB_iff, GeneratedGuard.check_iff, GeneratedGuard.extent]

private def hasSmaller (test : Profile d → Bool) (chart : Profile d) : Bool :=
  (clauses d).any fun other => coversB chart other && !coversB other chart && test other

private theorem hasSmaller_iff (test : Profile d → Bool) (chart : Profile d) :
    hasSmaller test chart = true ↔
      ∃ other ∈ clauses d, (Covers chart other ∧ ¬Covers other chart) ∧ test other = true := by
  simp only [hasSmaller, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', coversB_iff, coversB_false]

def minimalCandidates (test : Profile d → Bool) : List (Profile d) :=
  (clauses d).filter fun chart => test chart && !hasSmaller test chart

theorem minimalCandidates_pass {test : Profile d → Bool} {chart : Profile d}
    (found : chart ∈ minimalCandidates test) : test chart = true := by
  have accepted := (List.mem_filter.mp found).2
  exact (Bool.and_eq_true _ _ ▸ accepted).1

/-- The ordered list of inclusion-minimal consistent charts on which an
original face becomes full. The enumeration order depends only on the names. -/
def canonical (face : Dimension d) : List (Profile d) :=
  minimalCandidates (activeB face)

theorem mem_canonical (face : Dimension d) (chart : Profile d) :
    chart ∈ canonical face ↔
      chart ∈ clauses d ∧ (activeB face chart = true ∧ hasSmaller (activeB face) chart = false) := by
  simp only [canonical, minimalCandidates, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']

private theorem supportStrict {outer inner : Profile d} (covers : Covers outer inner)
    (proper : ¬Covers inner outer) : (normalizedClause inner).length < (normalizedClause outer).length := by
  have same : (normalizedClause outer).filter inner.contains = normalizedClause inner := by
    unfold normalizedClause
    rw [List.filter_filter]
    apply congrArg (fun predicate => (FiniteCubeEnumeration.atoms d).filter predicate)
    funext literal
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨And.left, fun member => ⟨member, covers literal member⟩⟩
  have sublist : List.Sublist (normalizedClause inner) (normalizedClause outer) := same ▸ List.filter_sublist
  have le := sublist.length_le
  by_cases shorter : (normalizedClause inner).length < (normalizedClause outer).length
  · exact shorter
  · have eqLengths : (normalizedClause inner).length = (normalizedClause outer).length := by omega
    have equal := sublist.eq_of_length eqLengths
    exact (proper (fun lt inOuter => (in_normalizedClause _ _).mp
      (equal.symm ▸ (in_normalizedClause _ _).mpr inOuter))).elim

theorem minimalCandidates_cover (test : Profile d → Bool) (chart : Profile d)
    (listed : chart ∈ clauses d) (active : test chart = true) :
    ∃ smaller ∈ minimalCandidates test, Covers chart smaller := by
  generalize measureEq : (normalizedClause chart).length = rank
  induction rank using Nat.strongRecOn generalizing chart with
  | ind rank ih =>
    cases tested : hasSmaller test chart with
    | false =>
      exact ⟨chart, List.mem_filter.mpr ⟨listed, by simp [active, tested]⟩, fun _ inside => inside⟩
    | true =>
      obtain ⟨other, available, ⟨covered, proper⟩, supported⟩ := (hasSmaller_iff test chart).mp tested
      have bound := supportStrict covered proper
      rw [measureEq] at bound
      obtain ⟨minimal, included, factor⟩ := ih _ bound other available supported rfl
      exact ⟨minimal, included, covered.trans factor⟩

theorem chart_clauses (chart : Profile d) : (profileDimension chart).clauses = [chart] := by
  induction chart with
  | nil => rfl
  | cons literal rest ih =>
    obtain ⟨name, side⟩ := literal
    simp [profileDimension, Dimension.clauses, ih]

theorem canonical_consistent {face : Dimension d} {chart : Profile d} (listed : chart ∈ canonical face) :
    Consistent (signed chart) :=
  ((activeB_iff face chart).mp (minimalCandidates_pass listed)).1

theorem canonical_active {face : Dimension d} {chart : Profile d} (listed : chart ∈ canonical face) :
    (Extent.formula face).holds (clampClause chart) :=
  ((activeB_iff face chart).mp (minimalCandidates_pass listed)).2

private theorem normalizedConsistent {chart : Profile d} (valid : Consistent (signed chart)) :
    Consistent (signed (normalizedClause chart)) := by
  intro literal present opposite
  apply valid literal
  · obtain ⟨stored, member, rfl⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨stored, (in_normalizedClause _ _).mp member, rfl⟩
  · obtain ⟨stored, member, same⟩ := List.mem_map.mp opposite
    exact List.mem_map.mpr ⟨stored, (in_normalizedClause _ _).mp member, same⟩

theorem canonical_minimal (face : Dimension d) {first next : Profile d}
    (inFirst : first ∈ canonical face) (inNext : next ∈ canonical face) (covers : Covers first next) :
    Covers next first := by
  obtain ⟨_, _, noSmaller⟩ := (mem_canonical face first).mp inFirst
  obtain ⟨listed, active, _⟩ := (mem_canonical face next).mp inNext
  classical
  apply Classical.byContradiction
  intro proper
  have contrary := (hasSmaller_iff (activeB face) first).mpr ⟨next, listed, ⟨covers, proper⟩, active⟩
  rw [noSmaller] at contrary
  exact Bool.noConfusion contrary

/-- Every generalized cube forcing the face forces a chart of the
canonical cover, and every such chart is included in the face. -/
theorem covers_iff (face : Dimension d) (sub : CubeSub d e) :
    (Extent.formula face).holds sub ↔
      ∃ chart ∈ canonical face, (Extent.formula (profileDimension chart)).holds sub := by
  constructor
  · intro active
    obtain ⟨witness, member, valid, factors⟩ := selectClause face sub active
    let ordered := normalizedClause witness
    have includesWitness : Covers ordered witness :=
      fun literal present => (in_normalizedClause witness literal).mpr present
    have orderedValid := normalizedConsistent valid
    have originalActive := clampClause_forces face witness member valid
    have orderedActive := (Extent.formula face).stable originalActive (clampClause ordered)
    rw [clampClause_absorbs includesWitness orderedValid] at orderedActive
    obtain ⟨minimal, inCover, includesMin⟩ := minimalCandidates_cover (activeB face) ordered
      (normalizedClause_enumerated witness) ((activeB_iff face _).mpr ⟨orderedValid, orderedActive⟩)
    have witnessCovers : Covers witness ordered :=
      fun literal present => (in_normalizedClause witness literal).mp present
    have includes : Covers witness minimal := witnessCovers.trans includesMin
    have minValid := ((activeB_iff face _).mp ((mem_canonical face _).mp inCover).2.1).1
    let chartFace := Extent.formula (profileDimension minimal)
    have minActive := chartFace.stable
      (clampClause_forces _ minimal (by simp [chart_clauses]) minValid) (clampClause witness)
    rw [clampClause_absorbs includes valid] at minActive
    exact ⟨minimal, inCover, (chartFace.congruent factors).mp (chartFace.stable minActive sub)⟩
  · rintro ⟨chart, member, active⟩
    obtain ⟨chosen, contained, _, factor⟩ := selectClause (profileDimension chart) sub active
    rw [chart_clauses, List.mem_singleton] at contained
    subst chosen
    have trueThere := ((activeB_iff face _).mp ((mem_canonical face _).mp member).2.1).2
    exact ((Extent.formula face).congruent factor).mp ((Extent.formula face).stable trueThere sub)

def render (charts : List (Profile d)) : Dimension d :=
  charts.foldr (fun chart rest => .join (profileDimension chart) rest) .bottom

private theorem render_holds (charts : List (Profile d)) (sub : CubeSub d e) :
    (Extent.formula (render charts)).holds sub ↔
      ∃ chart ∈ charts, (Extent.formula (profileDimension chart)).holds sub := by
  induction charts with
  | nil =>
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible), by simp⟩
  | cons chart rest ih =>
    change (Extent.formula (.join (profileDimension chart) (render rest))).holds sub ↔ _
    rw [← Extent.formula_union]
    change ((Extent.formula (profileDimension chart)).holds sub ∨
      (Extent.formula (render rest)).holds sub) ↔ _
    rw [ih]
    constructor
    · rintro (atHead | ⟨next, contained, atNext⟩)
      · exact ⟨chart, List.mem_cons_self, atHead⟩
      · exact ⟨next, List.mem_cons_of_mem _ contained, atNext⟩
    · rintro ⟨next, found, active⟩
      rcases List.mem_cons.mp found with rfl | contained
      · exact Or.inl active
      · exact Or.inr ⟨next, contained, active⟩

theorem render_canonical (face : Dimension d) :
    Extent.formula (render (canonical face)) = Extent.formula face :=
  Extent.ext_holds (fun sub => (render_holds _ sub).trans (covers_iff face sub).symm)

theorem canonical_eq_iff (left right : Dimension d) :
    canonical left = canonical right ↔ Extent.formula left = Extent.formula right := by
  constructor
  · intro same
    rw [← render_canonical left, ← render_canonical right, same]
  · intro same
    have sameActive : activeB left = activeB right := by
      funext chart
      apply Bool.eq_iff_iff.mpr
      rw [activeB_iff, activeB_iff, same]
    unfold canonical
    rw [sameActive]

def reindex (charts : List (Profile d)) (sub : CubeSub d e) : List (Profile e) :=
  canonical ((render charts).subst sub)

theorem reindex_canonical (face : Dimension d) (sub : CubeSub d e) :
    reindex (canonical face) sub = canonical (face.subst sub) := by
  apply (canonical_eq_iff _ _).mpr
  rw [← Extent.formula_pull, ← Extent.formula_pull, render_canonical]

theorem reindex_identity (face : Dimension d) : reindex (canonical face) CubeSub.identity = canonical face := by
  rw [reindex_canonical, face.subst_identity]

theorem reindex_compose (charts : List (Profile d)) (first : CubeSub d e) (next : CubeSub e f) :
    reindex (reindex charts first) next = reindex charts (first.thenDo next) := by
  change reindex (canonical ((render charts).subst first)) next = _
  rw [reindex_canonical, Dimension.subst_compose]
  rfl

theorem reindex_congruent (charts : List (Profile d)) {first next : CubeSub d e}
    (same : CubeEquivalent first next) :
    reindex charts first = reindex charts next := by
  apply (canonical_eq_iff _ _).mpr
  rw [← Extent.formula_pull, ← Extent.formula_pull]
  exact Extent.ext_holds (fun sub => (Extent.formula (render charts)).congruent (same.after sub))

/-- The first chart made full at the actual cube. Compatible sections
will give the same result on any chart made full by this substitution. -/
def choose (face : Dimension d) (sub : CubeSub d e) : Option (Profile d) :=
  (canonical face).find? fun chart => (.face (profileDimension chart) : GeneratedGuard d).check sub

theorem choose_iff (face : Dimension d) (sub : CubeSub d e) :
    (choose face sub).isSome = true ↔ (Extent.formula face).holds sub := by
  rw [covers_iff face sub]
  simp only [choose, List.find?_isSome, GeneratedGuard.check_iff, GeneratedGuard.extent]

theorem choose_spec {face : Dimension d} {sub : CubeSub d e} {chart : Profile d}
    (chosen : choose face sub = some chart) :
    chart ∈ canonical face ∧ (Extent.formula (profileDimension chart)).holds sub := by
  unfold choose at chosen
  have passed := List.find?_some (p := fun chart : Profile d =>
    (.face (profileDimension chart) : GeneratedGuard d).check sub) chosen
  exact ⟨List.mem_of_find?_eq_some chosen,
    (GeneratedGuard.check_iff (.face (profileDimension chart)) sub).mp passed⟩

private def chosenChart (face : Dimension d) (sub : CubeSub d e) (active : (Extent.formula face).holds sub) :
    {chart : Profile d // chart ∈ canonical face ∧ (Extent.formula (profileDimension chart)).holds sub} :=
  match h : choose face sub with
  | some chart => ⟨chart, choose_spec h⟩
  | none =>
    let impossible := (congrArg Option.isSome h).symm.trans ((choose_iff face sub).mpr active)
    Bool.noConfusion impossible

universe u

structure CompatibleSections (family : Presheaf.{u}) (face : Dimension d) where
  atChart : (chart : Profile d) → chart ∈ canonical face →
    Partial family (Extent.formula (profileDimension chart))
  agrees : ∀ {e} (sub : CubeSub d e) {first next : Profile d}
    (firstIn : first ∈ canonical face) (nextIn : next ∈ canonical face)
    (firstActive : (Extent.formula (profileDimension first)).holds sub)
    (nextActive : (Extent.formula (profileDimension next)).holds sub),
    (atChart first firstIn).value sub firstActive = (atChart next nextIn).value sub nextActive

namespace CompatibleSections

variable {family : Presheaf.{u}} {face : Dimension d}

/-- Assemble actual compatible sections using the executable chart test.
Its result is natural even if a subsequent substitution enables an earlier chart. -/
def assemble (sections : CompatibleSections family face) : Partial family (Extent.formula face) where
  value sub active :=
    let chart := chosenChart face sub active
    (sections.atChart chart.val chart.property.1).value sub chart.property.2
  natural sub next active after := by
    let chart := chosenChart face sub active
    let afterChart := chosenChart face (sub.thenDo next) after
    have exposedAfter := (Extent.formula (profileDimension chart.val)).stable chart.property.2 next
    exact ((sections.atChart chart.val chart.property.1).natural sub next chart.property.2 exposedAfter).trans
      (sections.agrees (sub.thenDo next) chart.property.1 afterChart.property.1 exposedAfter afterChart.property.2)
  congruent {e} {first next} same active after := by
    let firstChart := chosenChart face first active
    let nextChart := chosenChart face next after
    have nextExposed := ((Extent.formula (profileDimension firstChart.val)).congruent same).mp firstChart.property.2
    exact ((sections.atChart firstChart.val firstChart.property.1).congruent same
      firstChart.property.2 nextExposed).trans
      (sections.agrees next firstChart.property.1 nextChart.property.1 nextExposed nextChart.property.2)

theorem assemble_on_chart (sections : CompatibleSections family face) (sub : CubeSub d e)
    (active : (Extent.formula face).holds sub) {chart : Profile d} (listed : chart ∈ canonical face)
    (onChart : (Extent.formula (profileDimension chart)).holds sub) :
    sections.assemble.value sub active = (sections.atChart chart listed).value sub onChart :=
  let selected := chosenChart face sub active
  sections.agrees sub selected.property.1 listed selected.property.2 onChart

theorem assemble_unique (sections : CompatibleSections family face)
    (whole : Partial family (Extent.formula face))
    (agrees : ∀ {e} (sub : CubeSub d e) (active : (Extent.formula face).holds sub)
      {chart : Profile d} (listed : chart ∈ canonical face)
      (onChart : (Extent.formula (profileDimension chart)).holds sub),
      whole.value sub active = (sections.atChart chart listed).value sub onChart) :
    whole = sections.assemble := by
  cases whole
  cases combined : sections.assemble
  rw [Partial.mk.injEq]
  funext e sub active
  let selected := chosenChart face sub active
  exact (agrees sub active selected.property.1 selected.property.2).trans
    ((congrArg (fun (s : Partial family (Extent.formula face)) => s.value sub active) combined))

end CompatibleSections

section Examples

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true

#guard canonical (.meet i i.neg) = []
#guard canonical (.join i (.meet i j)) = [[(0, true)]]
#guard canonical (.join i j) = canonical (.join j i)

end Examples

end NatCubical.Glue.Sections.FaceCharts
