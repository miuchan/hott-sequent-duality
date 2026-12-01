import CubicalParameterPrincipalSearch
import CubicalCanonicalFaceFactorization

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub)
open DependentPaths (Interval coordinate genericSite)
open Russell.UATransport (intervalProduct)

/-- A finite list of generalized sites whose restrictions cover the
whole presheaf. Their dimensions may differ, and all probes may use
arbitrary De Morgan substitutions. -/
structure FiniteGenerators (context : Presheaf.{0}) where
  sites : List ((d : Nat) × context.At d)
  covers : ∀ {d} (site : context.At d),
    ∃ generator ∈ sites, ∃ probe : CubeSub generator.1 d, context.restrict generator.2 probe = site

namespace FiniteGenerators

def representable (dimension : Nat) : FiniteGenerators (Sections.representable dimension) where
  sites := [⟨dimension, genericCube dimension⟩]
  covers site := by
    induction site using Quot.ind with
    | mk probe =>
      exact ⟨_, List.mem_singleton_self _, probe,
        (Russell.generic_restrict probe).trans
          (nameMap_generic (context := Sections.representable dimension) (Quot.mk _ probe))⟩

def terminal : FiniteGenerators PresheafNat.terminal where
  sites := [⟨0, ()⟩]
  covers site := by
    cases site
    exact ⟨_, List.mem_singleton_self _, Fin.elim0, rfl⟩

def interval {context : Presheaf.{0}} (source : FiniteGenerators context) :
    FiniteGenerators (intervalProduct context) where
  sites := source.sites.map fun ⟨dimension, site⟩ => ⟨dimension + 1, genericSite context site⟩
  covers pair := by
    obtain ⟨site, position⟩ := pair
    obtain ⟨generator, listed, probe, same⟩ := source.covers site
    induction position using Quot.ind with
    | mk name =>
      refine ⟨⟨generator.1 + 1, genericSite context generator.2⟩,
        List.mem_map.mpr ⟨generator, listed, by cases generator <;> rfl⟩,
        probe.lift.thenDo (FibreAxes.specialize (name 0)), ?_⟩
      rw [← (intervalProduct context).compose, DependentPaths.generic_restrict, DependentPaths.generic_specialize, same]
      have named : (fun _ : Fin 1 => name 0) = name :=
        funext fun i => congrArg name (Subsingleton.elim 0 i)
      exact congrArg (fun map => (site, (Quot.mk _ map : Interval.At _))) named

private def faceSites {context : Presheaf.{0}} (outside : DependentKan.Exterior context)
    (generator : (d : Nat) × context.At d) : List ((d : Nat) × outside.face.context.At d) :=
  (ExteriorReadback.charts outside generator.2).filterMap fun chart =>
    let site := context.restrict generator.2 (GeneratedGuard.clampClause chart)
    if active : outside.test.exposed site = true then
      some ⟨generator.1, ⟨site, (outside.test.exposed_iff site).mp active⟩⟩
    else none

/-- Restrict to the given face by adding its finitely many canonical
chart probes at each generator. The chart absorption law makes these
sites generate all cubes of the face, including open cubes. -/
def face {context : Presheaf.{0}} (source : FiniteGenerators context)
    (outside : DependentKan.Exterior context) : FiniteGenerators outside.face.context where
  sites := source.sites.flatMap (faceSites outside)
  covers site := by
    obtain ⟨generator, listed, probe, same⟩ := source.covers site.val
    let charts := ExteriorReadback.charts outside generator.2
    let formula := FaceCharts.render charts
    have displayed : Extent.formula formula = Extent.atParameter outside.face generator.2 :=
      ExteriorReadback.charts_present outside generator.2
    have onProbe : (Extent.formula formula).holds probe := by
      rw [displayed]
      change outside.face.holds (context.restrict generator.2 probe)
      rw [same]
      exact site.property
    have canonical : FaceCharts.canonical formula = charts :=
      (ExteriorReadback.codeAt outside generator.2).property
    obtain ⟨chart, selected, chartActive⟩ := (FaceCharts.covers_iff formula probe).mp onProbe
    let clamp := GeneratedGuard.clampClause chart
    have onClamp : outside.face.holds (context.restrict generator.2 clamp) := by
      change (Extent.atParameter outside.face generator.2).holds clamp
      rw [← displayed]
      exact FaceCharts.canonical_active selected
    let localSite : (d : Nat) × outside.face.context.At d :=
      ⟨generator.1, ⟨context.restrict generator.2 clamp, onClamp⟩⟩
    have visible : outside.test.exposed (context.restrict generator.2 clamp) = true :=
      (outside.test.exposed_iff _).mpr onClamp
    refine ⟨localSite, List.mem_flatMap.mpr ⟨generator, listed, ?_⟩, probe, ?_⟩
    · apply List.mem_filterMap.mpr
      have listedChart : chart ∈ ExteriorReadback.charts outside generator.2 :=
        Eq.mp (congrArg (fun table => chart ∈ table) canonical) selected
      exact ⟨chart, listedChart, by simp [clamp, localSite, visible]⟩
    · apply Subtype.ext
      change context.restrict (context.restrict generator.2 clamp) probe = site.val
      rw [context.compose, context.congruent generator.2 (FaceCharts.chart_absorbs chartActive)]
      exact same

def fullTest {context : Presheaf.{0}} (source : FiniteGenerators context)
    (outside : DependentKan.Exterior context) : Bool :=
  source.sites.all (fun probe => outside.test.exposed probe.2)

theorem fullTest_exact {context : Presheaf.{0}} (source : FiniteGenerators context)
    (outside : DependentKan.Exterior context) :
    source.fullTest outside = true ↔ ∀ {d} (site : context.At d), outside.face.holds site := by
  unfold fullTest
  rw [List.all_eq_true]
  constructor
  · intro tests d site
    obtain ⟨generator, listed, probe, same⟩ := source.covers site
    exact same ▸ outside.face.stable ((outside.test.exposed_iff generator.2).mp (tests generator listed)) probe
  · intro yes generator listed
    exact (outside.test.exposed_iff generator.2).mpr (yes generator.2)

private def chooseFull {context : Presheaf.{0}} (source : FiniteGenerators context)
    {scope : Telescope context count} {arity : Nat} (written : DependentPiSigma.CodedComposition scope arity) :
    List (Fin arity) → Option {index : Fin arity // written.Full index}
  | [] => none
  | first :: later =>
    if seen : source.fullTest (written.faces first) = true then
      some ⟨first, (source.fullTest_exact (written.faces first)).mp seen⟩
    else source.chooseFull written later

private theorem chooseFull_absent {context : Presheaf.{0}} (source : FiniteGenerators context)
    {scope : Telescope context count} {arity : Nat} (written : DependentPiSigma.CodedComposition scope arity)
    {indices : List (Fin arity)} (empty : source.chooseFull written indices = none) (index : Fin arity)
    (listed : index ∈ indices) : ¬written.Full index := by
  induction indices with
  | nil => simp at listed
  | cons first later ih =>
    simp only [chooseFull] at empty
    split at empty
    · contradiction
    · rename_i rejected
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact fun full => rejected ((source.fullTest_exact _).mpr full)
      · exact ih empty inTail

/-- The Kan fallback obtains an actual full exterior wall or certifies
that the finite list of rows contains no such wall. -/
def findFullWall {context : Presheaf.{0}} (source : FiniteGenerators context)
    {scope : Telescope context count} {arity : Nat} (written : DependentPiSigma.CodedComposition scope arity) :
    Option {index : Fin arity // written.Full index} :=
  source.chooseFull written (List.finRange arity)

theorem findFullWall_exhausted {context : Presheaf.{0}} (source : FiniteGenerators context)
    {scope : Telescope context count} {arity : Nat} (written : DependentPiSigma.CodedComposition scope arity)
    (absent : source.findFullWall written = none) :
    ∀ index, ¬written.Full index :=
  fun index => source.chooseFull_absent written absent index (List.mem_finRange index)

private theorem site_below_sum (sites : List ((d : Nat) × PresheafNat.naturals.At d))
    (generator : (d : Nat) × PresheafNat.naturals.At d) (listed : generator ∈ sites) :
    generator.2 ≤ (sites.map Sigma.snd).sum := by
  induction sites with
  | nil => simp at listed
  | cons top rest ih =>
    rcases List.mem_cons.mp listed with rfl | amongRest
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.le_add_right _ _
    · have bound : generator.2 ≤ (rest.map Sigma.snd).sum := ih amongRest
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_trans bound (Nat.le_add_left _ _)

/-- Constant natural numbers give a simple limit of finite generator
testing: each generalized numeral restricts only to itself. -/
theorem no_natural_generators : ¬ Nonempty (FiniteGenerators PresheafNat.naturals) := by
  rintro ⟨source⟩
  let bound := (source.sites.map Sigma.snd).sum
  obtain ⟨generator, listed, probe, coversLarge⟩ := source.covers (d := 0) (bound + 1)
  have small := site_below_sum source.sites generator listed
  change generator.2 = bound + 1 at coversLarge
  change generator.2 ≤ bound at small
  rw [coversLarge] at small
  exact Nat.not_succ_le_self bound small

end FiniteGenerators

namespace FiniteWallExample

open PresheafNat (terminal)

private abbrev axis := Telescope.dimension (Telescope.empty terminal)
private def generators := FiniteGenerators.terminal.interval

private def ends := DependentKan.Exterior.scoped axis
  (.join (.literal (0 : Fin 1) false) (.literal (0 : Fin 1) true))

private def whole := DependentKan.Exterior.scoped axis .top

-- Two closed endpoints do not imply fullness at the open generic cube.
#guard !(generators.fullTest ends)
#guard generators.fullTest whole

-- The restricted context is generated by the actual active charts.
#guard (generators.face ends).sites.length == 2
#guard (generators.face ends).fullTest (ends.pull (forgetFace ends.face))

end FiniteWallExample

end NatCubical.Glue.Sections.ReflectedTelescope
