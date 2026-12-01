import CubicalCanonicalFaceCharts

namespace NatCubical.Glue.Sections.FaceCharts

open BoundSides (CubeSub Dimension Profile profileDimension signed)
open GeneratedGuard (clampClause)

theorem chart_absorbs {chart : Profile d} {sub : CubeSub d e}
    (active : (Extent.formula (profileDimension chart)).holds sub) :
    CubeEquivalent ((clampClause chart).thenDo sub) sub := by
  obtain ⟨selected, listed, _, factor⟩ := GeneratedGuard.selectClause _ sub active
  rw [chart_clauses, List.mem_singleton] at listed
  subst selected
  exact factor

theorem chart_holds_of_absorbs {chart : Profile d} {sub : CubeSub d e}
    (consistent : CCHMGeometry.Consistent (signed chart))
    (factor : CubeEquivalent ((clampClause chart).thenDo sub) sub) :
    (Extent.formula (profileDimension chart)).holds sub := by
  have onChart := GeneratedGuard.clampClause_forces (profileDimension chart) chart
    (by rw [chart_clauses]; exact List.mem_singleton_self _) consistent
  exact ((Extent.formula (profileDimension chart)).congruent factor).mp
    ((Extent.formula (profileDimension chart)).stable onChart sub)

/-- A probe forces the pulled guard precisely when its composite into
the original cube factors through a canonical original chart. -/
theorem source_factor_iff (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f) :
    (Extent.formula (face.subst sub)).holds probe ↔
      ∃ chart ∈ canonical face,
        CubeEquivalent (((clampClause chart).thenDo sub).thenDo probe) (sub.thenDo probe) := by
  rw [← Extent.formula_pull]
  change (Extent.formula face).holds (sub.thenDo probe) ↔ _
  rw [covers_iff face (sub.thenDo probe)]
  constructor
  · rintro ⟨chart, listed, active⟩
    exact ⟨chart, listed, by rw [cube_compose]; exact chart_absorbs active⟩
  · rintro ⟨chart, listed, factor⟩
    rw [cube_compose] at factor
    exact ⟨chart, listed, chart_holds_of_absorbs (canonical_consistent listed) factor⟩

theorem canonical_chart_factor (face : Dimension d) (sub : CubeSub d e) {chart : Profile e}
    (listed : chart ∈ canonical (face.subst sub)) :
    ∃ sourceChart ∈ canonical face,
      CubeEquivalent (((clampClause sourceChart).thenDo sub).thenDo (clampClause chart))
        (sub.thenDo (clampClause chart)) :=
  (source_factor_iff face sub _).mp (canonical_active listed)

/-- The chosen factor retains the source chart's position in the
canonical finite cover. The intervening signed map is the original
probe composed with the given substitution. -/
structure ChartFactor (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f) where
  index : Fin (canonical face).length
  composite : CubeEquivalent
    (((clampClause ((canonical face).get index)).thenDo sub).thenDo probe) (sub.thenDo probe)

variable {d e f g : Nat} {face : Dimension d} {sub : CubeSub d e} {probe : CubeSub e f}

abbrev ChartFactor.chart (factor : ChartFactor face sub probe) : Profile d :=
  (canonical face).get factor.index

theorem ChartFactor.listed (factor : ChartFactor face sub probe) :
    factor.chart ∈ canonical face := List.get_mem ..

theorem ChartFactor.absorbs (factor : ChartFactor face sub probe) :
    CubeEquivalent ((clampClause factor.chart).thenDo (sub.thenDo probe)) (sub.thenDo probe) := by
  rw [← cube_compose]
  exact factor.composite

/-- Refine the probe while keeping its original source chart. -/
def ChartFactor.refine (factor : ChartFactor face sub probe) (further : CubeSub f g) :
    ChartFactor face sub (probe.thenDo further) where
  index := factor.index
  composite := by
    rw [← cube_compose, ← cube_compose]
    exact factor.composite.after further

/-- The factorization compares whole line members, with the bound
composition dimension kept fixed by both lifts. -/
theorem ChartFactor.line_restrict (factor : ChartFactor face sub probe)
    (family : Presheaf.{u}) (member : family.At (d+1)) :
    family.restrict (family.restrict member ((clampClause factor.chart).thenDo sub).lift) probe.lift =
      family.restrict member (sub.thenDo probe).lift := by
  rw [family.compose, CubeSub.lift_compose]
  exact family.congruent member factor.composite.lift

/-- Search the finite canonical cover in its specified order. -/
def chooseFactor (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f) :
    Option (ChartFactor face sub probe) :=
  let test : Fin (canonical face).length → Bool := fun index =>
    (.face (profileDimension ((canonical face).get index)) : GeneratedGuard d).check (sub.thenDo probe)
  match found : (List.finRange (canonical face).length).find? test with
  | none => none
  | some index =>
    let checked : test index = true := List.find?_some found
    let active := (GeneratedGuard.check_iff (.face (profileDimension ((canonical face).get index)))
      (sub.thenDo probe)).mp checked
    some ⟨index, by rw [cube_compose]; exact chart_absorbs active⟩

theorem chooseFactor_iff (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f) :
    (chooseFactor face sub probe).isSome = true ↔ (Extent.formula (face.subst sub)).holds probe := by
  constructor
  · intro found
    obtain ⟨factor, _⟩ := Option.isSome_iff_exists.mp found
    exact (source_factor_iff face sub probe).mpr ⟨factor.chart, factor.listed, factor.composite⟩
  · intro active
    rw [← Extent.formula_pull] at active
    obtain ⟨chart, listed, onChart⟩ := (covers_iff face (sub.thenDo probe)).mp active
    obtain ⟨index, rfl⟩ := List.get_of_mem listed
    unfold chooseFactor
    dsimp only
    split
    · rename_i missing
      have rejected := List.find?_eq_none.mp missing index (List.mem_finRange index)
      exact False.elim (rejected ((GeneratedGuard.check_iff _ _).mpr onChart))
    · rfl

/-- A canonical source chart can be selected constructively from any
forcing probe by a finite search. -/
def factorOfActive (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f)
    (active : (Extent.formula (face.subst sub)).holds probe) :
    ChartFactor face sub probe :=
  (chooseFactor face sub probe).get ((chooseFactor_iff face sub probe).mpr active)

def factorCanonicalChart (face : Dimension d) (sub : CubeSub d e) {chart : Profile e}
    (listed : chart ∈ canonical (face.subst sub)) :
    ChartFactor face sub (clampClause chart) :=
  factorOfActive face sub _ (canonical_active listed)

/-- Keep all refinements of all source charts that survive the pull.
Repeated target charts remain distinct in this presentation. -/
def refinedSourceCover (face : Dimension d) (sub : CubeSub d e) : List (Profile e) :=
  (canonical face).flatMap fun chart => canonical ((profileDimension chart).subst sub)

theorem refinedSourceCover_exact (face : Dimension d) (sub : CubeSub d e) (probe : CubeSub e f) :
    (Extent.formula (face.subst sub)).holds probe ↔
      ∃ chart ∈ refinedSourceCover face sub, (Extent.formula (profileDimension chart)).holds probe := by
  rw [← Extent.formula_pull]
  change (Extent.formula face).holds (sub.thenDo probe) ↔ _
  rw [covers_iff face (sub.thenDo probe)]
  constructor
  · rintro ⟨source, listed, active⟩
    have pulled : (Extent.formula ((profileDimension source).subst sub)).holds probe := by
      rw [← Extent.formula_pull]
      exact active
    obtain ⟨chart, included, onChart⟩ := (covers_iff _ probe).mp pulled
    exact ⟨chart, List.mem_flatMap.mpr ⟨source, listed, included⟩, onChart⟩
  · rintro ⟨chart, listed, active⟩
    obtain ⟨source, fromSource, included⟩ := List.mem_flatMap.mp listed
    have pulled := (covers_iff ((profileDimension source).subst sub) probe).mpr ⟨chart, included, active⟩
    rw [← Extent.formula_pull] at pulled
    exact ⟨source, fromSource, pulled⟩

namespace FactorizationExample

private def sourceGuard : Dimension 2 := .join (.literal 0 true) (.literal 1 true)

private def pull : CubeSub 2 1 :=
  Fin.cases (.literal 0 false) (fun _ => .bottom)

private def lower : CubeSub 1 0 := fun _ => .bottom
private def upper : CubeSub 1 0 := fun _ => .top

-- The pulled cover has one chart; its forcing endpoint factors
-- through the first signed coordinate of the original two-chart cover.
#guard (canonical sourceGuard).length == 2
#guard (canonical (sourceGuard.subst pull)).length == 1
#guard (refinedSourceCover sourceGuard pull).length == 1
#guard (chooseFactor sourceGuard pull lower).map ChartFactor.chart == some [(0, true)]
#guard (chooseFactor sourceGuard pull upper).isNone

theorem forces_through_source :
    CubeEquivalent (((clampClause [(0, true)]).thenDo pull).thenDo lower) (pull.thenDo lower) :=
  (factorOfActive sourceGuard pull lower (by rfl)).composite

end FactorizationExample
end NatCubical.Glue.Sections.FaceCharts
