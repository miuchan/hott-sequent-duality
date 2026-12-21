import CubicalOpenSystemUnrestrictedMixed
import CubicalMaskedCubeMaps

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms.ScopedJudgement

open BoundSides (CubeSub Dimension Profile profileDimension)
open GeneratedGuard (clampClause)
open LocalSystems (Branch System)
open RecursiveMasks (inferAt)

/-- A judgment evaluated on its actual face. The ordinary environment
is supplied independently of the written face and context code. -/
structure Source (Γ : List Family) (family : Family) (d : Nat) where
  mask : Dimension d
  base : family.context.Code d
  term : OpenExpr Γ family d

variable {Γ : List Family} {family : Family}

namespace Source

variable (source : Source Γ family d) (env : Environment Γ d)

/-- In addition to acceptance, the inferred member must have the
actual declared parameter on the requested generalized cube. -/
def OverAt (sub : CubeSub d e) : Prop :=
  ∃ code, source.term.inferAt env sub = some code ∧
    family.type.family.projection.apply (family.codes.denote code) =
      family.context.family.restrict (family.context.denote source.base) sub

def Valid : Prop :=
  ∀ {e} (sub : CubeSub d e), (Extent.formula source.mask).holds sub → source.OverAt env sub

private theorem restrict_over {sub : CubeSub d e} (above : source.OverAt env sub) (next : CubeSub e f) :
    source.OverAt env (sub.thenDo next) := by
  obtain ⟨code, read, incident⟩ := above
  obtain ⟨pulled, found, value⟩ := source.term.inferAt_stable env sub next read
  exact ⟨pulled, found, (congrArg family.type.family.projection.apply value).trans
    ((family.type.family.projection.natural _ next).symm.trans
      ((congrArg (fun point => family.context.family.restrict point next) incident).trans
        (family.context.family.compose (family.context.denote source.base) sub next)))⟩

private theorem congruent_over {first next : CubeSub d e} (same : CubeEquivalent first next)
    (above : source.OverAt env first) : source.OverAt env next := by
  obtain ⟨code, read, incident⟩ := above
  have observation := (source.term.instantiate env).inferAt_equivalent same
  change (source.term.inferAt env first).map family.codes.denote =
    (source.term.inferAt env next).map family.codes.denote at observation
  rw [read, Option.map_some] at observation
  obtain ⟨translated, accepted, meaning⟩ := Option.map_eq_some_iff.mp observation.symm
  exact ⟨translated, accepted, (congrArg family.type.family.projection.apply meaning).trans
    (incident.trans (family.context.family.congruent _ same))⟩

def chartRead (chart : Profile d) : Option (CheckedTerm family d) := do
  let result ← (source.term.instantiate env).elaborate (clampClause chart)
  if family.context.equal (family.codes.encode result.code)
      (family.context.rename source.base (clampClause chart)) then
    some result
  else none

theorem chartRead_iff (chart : Profile d) :
    (source.chartRead env chart).isSome = true ↔ source.OverAt env (clampClause chart) := by
  cases read : (source.term.instantiate env).elaborate (clampClause chart) with
  | none => simp [chartRead, OverAt, OpenExpr.inferAt, Expr.inferAt, read]
  | some checked =>
    simp [chartRead, OverAt, OpenExpr.inferAt, Expr.inferAt, read, family.context.equal_iff,
      family.codes.sound, family.context.rename_denote]

/-- Read just the canonical charts of the written face. The empty
face executes no constituent program. -/
def prepare : Option (List (Profile d × CheckedTerm family d)) :=
  atCharts source.mask (source.chartRead env)

theorem prepare_iff : (source.prepare env).isSome = true ↔ source.Valid env := by
  unfold prepare atCharts
  rw [table_defined]
  constructor
  · intro localChecks e sub active
    obtain ⟨chart, listed, atChart⟩ := (FaceCharts.covers_iff source.mask sub).mp active
    have over := (source.chartRead_iff env chart).mp (localChecks chart listed)
    exact source.congruent_over env (FaceCharts.chart_absorbs atChart) (source.restrict_over env over sub)
  · intro valid chart listed
    exact (source.chartRead_iff env chart).mpr (valid _ (FaceCharts.canonical_active listed))

private theorem chartRead_sound {chart : Profile d} {result : CheckedTerm family d}
    (ready : source.chartRead env chart = some result) :
    (source.term.instantiate env).elaborate (clampClause chart) = some result ∧
      family.type.family.projection.apply (family.codes.denote result.code) =
        family.context.family.restrict (family.context.denote source.base) (clampClause chart) := by
  unfold chartRead at ready
  obtain ⟨checked, read, tested⟩ := Option.bind_eq_some_iff.mp ready
  by_cases passes : family.context.equal (family.codes.encode checked.code)
      (family.context.rename source.base (clampClause chart)) = true
  · rw [ite_eq_left passes] at tested
    cases Option.some.inj tested
    have exactProjection := (family.context.equal_iff _ _).mp passes
    rw [family.codes.sound, family.context.rename_denote] at exactProjection
    exact ⟨read, exactProjection⟩
  · rw [ite_eq_right passes] at tested
    contradiction

private theorem chart_origin {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) {chart : Profile d} {entry : CheckedTerm family d}
    (listed : (chart, entry) ∈ table) :
    chart ∈ FaceCharts.canonical source.mask ∧
      (source.term.instantiate env).elaborate (clampClause chart) = some entry ∧
      family.type.family.projection.apply (family.codes.denote entry.code) =
        family.context.family.restrict (family.context.denote source.base) (clampClause chart) := by
  have atChart := (table_member _ _ ready chart entry).mp listed
  exact ⟨atChart.1, source.chartRead_sound env atChart.2⟩

private theorem chart_complete {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) {chart : Profile d}
    (listed : chart ∈ FaceCharts.canonical source.mask) :
    ∃ entry, (chart, entry) ∈ table := by
  have valid : source.Valid env := source.prepare_iff env |>.mp (by rw [ready]; rfl)
  obtain ⟨entry, selected⟩ := Option.isSome_iff_exists.mp
    ((source.chartRead_iff env chart).mpr (valid _ (FaceCharts.canonical_active listed)))
  exact ⟨entry, (table_member _ _ ready chart entry).mpr ⟨listed, selected⟩⟩

private def savedBranch (entry : Profile d × CheckedTerm family d) : Branch family d :=
  ⟨profileDimension entry.1, .given entry.2.code⟩

private def saved (table : List (Profile d × CheckedTerm family d)) : System family d :=
  ⟨source.base, table.map savedBranch⟩

private theorem saved_active {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) (sub : CubeSub d e) :
    (Extent.formula (source.saved table).face).holds sub ↔ (Extent.formula source.mask).holds sub := by
  rw [(source.saved table).face_active, FaceCharts.covers_iff]
  constructor
  · rintro ⟨branch, item, active⟩
    obtain ⟨⟨chart, entry⟩, listed, rfl⟩ := List.mem_map.mp item
    exact ⟨chart, (source.chart_origin env ready listed).1, active⟩
  · rintro ⟨chart, listed, active⟩
    obtain ⟨entry, generated⟩ := source.chart_complete env ready listed
    exact ⟨savedBranch (chart, entry), List.mem_map_of_mem generated, active⟩

private theorem branch_reads {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) {chart : Profile d} {entry : CheckedTerm family d}
    (listed : (chart, entry) ∈ table) (sub : CubeSub d e)
    (active : (Extent.formula (profileDimension chart)).holds sub) :
    ∃ code, source.term.inferAt env sub = some code ∧
      family.codes.denote (family.codes.rename entry.code sub) = family.codes.denote code := by
  obtain ⟨_, checked, _⟩ := source.chart_origin env ready listed
  have old : source.term.inferAt env (clampClause chart) = some entry.code := by
    change ((source.term.instantiate env).elaborate (clampClause chart)).map CheckedTerm.code = _
    rw [checked, Option.map_some]
  obtain ⟨pulled, atComposite, value⟩ := source.term.inferAt_stable env _ sub old
  have same := (source.term.instantiate env).inferAt_equivalent (FaceCharts.chart_absorbs active)
  change (source.term.inferAt env ((clampClause chart).thenDo sub)).map family.codes.denote =
    (source.term.inferAt env sub).map family.codes.denote at same
  rw [atComposite, Option.map_some] at same
  obtain ⟨code, atProbe, there⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨code, atProbe, (family.codes.rename_denote _ _).trans (value.symm.trans there.symm)⟩

private theorem saved_valid {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) : (source.saved table).Valid := by
  have valid : source.Valid env := (source.prepare_iff env).mp (by rw [ready]; rfl)
  constructor
  · intro branch item e sub active
    obtain ⟨⟨chart, entry⟩, listed, rfl⟩ := List.mem_map.mp item
    obtain ⟨code, atSub, meaning⟩ := source.branch_reads env ready listed sub active
    obtain ⟨other, checked, over⟩ := valid sub ((source.saved_active env ready sub).mp
      (((source.saved table).face_active sub).mpr ⟨savedBranch (chart, entry),
        List.mem_map_of_mem listed, active⟩))
    have sameCode := Option.some.inj (atSub.symm.trans checked)
    exact ⟨family.codes.rename entry.code sub, rfl,
      (congrArg family.type.family.projection.apply (meaning.trans (congrArg family.codes.denote sameCode))).trans over⟩
  · intro first inFirst next inNext e sub onFirst onNext
    obtain ⟨⟨a, left⟩, listedA, rfl⟩ := List.mem_map.mp inFirst
    obtain ⟨⟨b, right⟩, listedB, rfl⟩ := List.mem_map.mp inNext
    obtain ⟨firstCode, firstRead, leftExact⟩ := source.branch_reads env ready listedA sub onFirst
    obtain ⟨nextCode, nextRead, rightExact⟩ := source.branch_reads env ready listedB sub onNext
    exact ⟨family.codes.rename left.code sub, family.codes.rename right.code sub, rfl, rfl,
      leftExact.trans ((congrArg family.codes.denote (Option.some.inj (firstRead.symm.trans nextRead))).trans rightExact.symm)⟩

structure Normal where
  system : System family d
  valid : system.Valid
  base_exact : system.base = source.base
  domain : ∀ {e} (sub : CubeSub d e),
    (Extent.formula system.face).holds sub ↔ (Extent.formula source.mask).holds sub
  cutFree : ∀ branch ∈ system.branches, ∃ code, branch.body = .given code
  exactReading : ∀ {e} (sub : CubeSub d e) (_active : (Extent.formula source.mask).holds sub),
    (system.inferAt sub).map family.codes.denote = (source.term.inferAt env sub).map family.codes.denote

/-- Normalize the judged term to a compatible system of checked
cut-free codes. Its extent is exactly the original mask. -/
def normalize : Option (source.Normal env) :=
  match eqn : source.prepare env with
  | none => none
  | some table => some {
      system := source.saved table
      valid := source.saved_valid env eqn
      base_exact := rfl
      domain := source.saved_active env eqn
      cutFree := by
        intro branch listed
        obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
        exact ⟨entry.2.code, rfl⟩
      exactReading := by
        intro e sub active
        obtain ⟨branch, membership, onBranch⟩ := ((source.saved table).face_active sub).mp
          ((source.saved_active env eqn sub).mpr active)
        obtain ⟨⟨chart, result⟩, listed, rfl⟩ := List.mem_map.mp membership
        obtain ⟨code, read, exactValue⟩ := source.branch_reads env eqn listed sub onBranch
        obtain ⟨picked, localCode, pickedRead, localRead, same⟩ :=
          (source.saved_valid env eqn).read_branch sub membership onBranch
        have literalLocal : some (family.codes.rename result.code sub) = some localCode := localRead
        rw [read, pickedRead, Option.map_some, Option.map_some]
        exact congrArg some (same.trans ((congrArg family.codes.denote (Option.some.inj literalLocal).symm).trans exactValue)) }

theorem normalize_iff : (source.normalize env).isSome = true ↔ source.Valid env := by
  rw [← source.prepare_iff env]
  unfold normalize
  split <;> simp_all

variable {source env} in
theorem Normal.accepted (normal : source.Normal env) (sub : CubeSub d e) :
    (normal.system.inferAt sub).isSome = true ↔ (Extent.formula source.mask).holds sub :=
  (normal.valid.infer_iff sub).trans (normal.domain sub)

theorem chart_cut_elimination {table : List (Profile d × CheckedTerm family d)}
    (ready : source.prepare env = some table) {chart : Profile d} {entry : CheckedTerm family d}
    (listed : (chart, entry) ∈ table) :
    (source.term.instantiate env).elaborate (clampClause chart) = some entry ∧
      entry.program.CutSteps (.given entry.code) :=
  ⟨(source.chart_origin env ready listed).2.1, entry.program.cutNormal_reaches entry.accepted⟩

variable {source env} in
theorem Normal.sourceValid (normal : source.Normal env) : source.Valid env := by
  intro e sub active
  obtain ⟨code, read, atBase⟩ := normal.valid.infer_valid sub ((normal.domain sub).mpr active)
  have exactRead := normal.exactReading sub active
  rw [read, Option.map_some] at exactRead
  obtain ⟨result, inferred, value⟩ := Option.map_eq_some_iff.mp exactRead.symm
  exact ⟨result, inferred, (congrArg family.type.family.projection.apply value).trans
    (atBase.trans (congrArg (fun base => family.context.family.restrict (family.context.denote base) sub)
      normal.base_exact))⟩

def reindex {mask : Dimension e} (arrow : MaskedCubeMaps.Raw mask source.mask) :
    Source Γ family e :=
  ⟨mask, family.context.rename source.base arrow.cube, source.term.reindex arrow.cube⟩

theorem Valid.reindex (valid : source.Valid env) {mask : Dimension e}
    (arrow : MaskedCubeMaps.Raw mask source.mask) :
    (source.reindex arrow).Valid (env.reindex arrow.cube) := by
  intro f sub active
  obtain ⟨original, accepted, atBase⟩ := valid _ (arrow.factors sub active)
  have observed := source.term.inferAt_after_reindex env arrow.cube sub
  rw [accepted, Option.map_some] at observed
  obtain ⟨code, read, value⟩ := Option.map_eq_some_iff.mp observed
  refine ⟨code, read, (congrArg family.type.family.projection.apply value).trans (atBase.trans ?_)⟩
  exact (family.context.family.compose _ _ _).symm.trans
    (congrArg (fun parameter => family.context.family.restrict parameter sub)
      (family.context.rename_denote source.base arrow.cube).symm)

variable {source env}

/-- Rechecking under a face-factorizing signed substitution rebuilds
the target chart table, including when its chart cover changes. -/
def Normal.recheck (normal : source.Normal env) {mask : Dimension e}
    (arrow : MaskedCubeMaps.Raw mask source.mask) :
    (source.reindex arrow).Normal (env.reindex arrow.cube) :=
  ((source.reindex arrow).normalize (env.reindex arrow.cube)).get
    (((source.reindex arrow).normalize_iff (env.reindex arrow.cube)).mpr
      (Valid.reindex source env normal.sourceValid arrow))

theorem Normal.recheck_read (normal : source.Normal env) {mask : Dimension e}
    (arrow : MaskedCubeMaps.Raw mask source.mask) (sub : CubeSub e f)
    (active : (Extent.formula mask).holds sub) :
    ((normal.recheck arrow).system.inferAt sub).map family.codes.denote =
      (normal.system.inferAt (arrow.cube.thenDo sub)).map family.codes.denote :=
  ((normal.recheck arrow).exactReading sub active).trans
    ((source.term.inferAt_after_reindex env arrow.cube sub).trans
      (normal.exactReading _ (arrow.factors sub active)).symm)

theorem Normal.recheck_compose (normal : source.Normal env) {middle : Dimension e} {last : Dimension f}
    (first : MaskedCubeMaps.Raw middle source.mask) (next : MaskedCubeMaps.Raw last middle)
    (probe : CubeSub f g) :
    (((normal.recheck first).recheck next).system.inferAt probe).map family.codes.denote =
      ((normal.recheck (first.thenDo next)).system.inferAt probe).map family.codes.denote := by
  by_cases active : (Extent.formula last).holds probe
  · exact (((normal.recheck first).recheck_read next probe active).trans
      ((normal.recheck_read first (next.cube.thenDo probe) (next.factors probe active)).trans
        (congrArg (fun map => (normal.system.inferAt map).map family.codes.denote)
          (cube_compose first.cube next.cube probe).symm))).trans
      (normal.recheck_read (first.thenDo next) probe active).symm
  · have missing₁ : ¬ (((normal.recheck first).recheck next).system.inferAt probe).isSome = true :=
      fun found => active ((((normal.recheck first).recheck next).accepted probe).mp found)
    have missing₂ : ¬ ((normal.recheck (first.thenDo next)).system.inferAt probe).isSome = true :=
      fun found => active (((normal.recheck (first.thenDo next)).accepted probe).mp found)
    cases atFirst : ((normal.recheck first).recheck next).system.inferAt probe with
    | none =>
      cases atNext : (normal.recheck (first.thenDo next)).system.inferAt probe with
      | none => rfl
      | some new => exact (missing₂ (by simp [atNext])).elim
    | some old => exact (missing₁ (by simp [atFirst])).elim

end Source

/-- A mixed substitution carries the face-factor witness in addition
to the ordinary simultaneous substitution. -/
structure Morphism (Γ Δ : List Family) (source : Dimension d) (target : Dimension e) where
  face : MaskedCubeMaps.Raw target source
  ordinary : OrdinarySubstitution Γ Δ e

namespace Morphism

variable {Δ Θ : List Family} {source : Dimension d} {middle : Dimension e} {target : Dimension f}

def mixed {a b : Nat} {origin : Dimension a} {destination : Dimension b}
    (map : Morphism Γ Δ origin destination) : MixedSubstitution Γ Δ a b :=
  ⟨map.face.cube, map.ordinary⟩

def thenDo (first : Morphism Γ Δ source middle) (next : Morphism Δ Θ middle target) :
    Morphism Γ Θ source target :=
  ⟨first.face.thenDo next.face, (first.mixed.thenDo next.mixed).ordinary⟩

def act (source : Source Γ family d) {target : Dimension e}
    (map : Morphism Γ Δ source.mask target) : Source Δ family e :=
  ⟨target, family.context.rename source.base map.face.cube, map.mixed.act source.term⟩

private theorem base_compose (source : Source Γ family d)
    (first : Morphism Γ Δ source.mask middle) (next : Morphism Δ Θ middle target) :
    family.context.denote (act (act source first) next).base =
      family.context.denote (act source (first.thenDo next)).base := by
  change family.context.denote (family.context.rename (family.context.rename source.base first.face.cube)
    next.face.cube) = family.context.denote (family.context.rename source.base (first.face.cube.thenDo next.face.cube))
  rw [family.context.rename_denote, family.context.rename_denote, family.context.rename_denote,
    family.context.family.compose]

private theorem transfer_valid {original changed : Source Γ family d}
    (faces : original.mask = changed.mask) (base : family.context.denote original.base = family.context.denote changed.base)
    (same : original.term.Same changed.term) (env : Environment Γ d) (valid : original.Valid env) :
    changed.Valid env := by
  intro e sub active
  obtain ⟨old, accepted, incident⟩ := valid sub (faces.symm ▸ active)
  have observations := same.observe env sub
  rw [accepted, Option.map_some] at observations
  obtain ⟨result, read, meaning⟩ := Option.map_eq_some_iff.mp observations.symm
  exact ⟨result, read, (congrArg family.type.family.projection.apply meaning).trans
    (incident.trans (congrArg (fun x => family.context.family.restrict x sub) base))⟩

/-- Independent target environments may be used for the two groupings.
No pullback alignment with an original ordinary environment is needed. -/
theorem regroup (source : Source Γ family d) (first : Morphism Γ Δ source.mask middle)
    (next : Morphism Δ Θ middle target) (env : Environment Θ f) :
    (act (act source first) next).Valid env ↔ (act source (first.thenDo next)).Valid env := by
  have same := first.mixed.act_compose next.mixed source.term
  have base := base_compose source first next
  have reverse : (act source (first.thenDo next)).term.Same (act (act source first) next).term :=
    OpenExpr.Same.of_observe (fun context {_} probe => (same.observe context probe).symm)
  exact ⟨transfer_valid (original := act (act source first) next)
      (changed := act source (first.thenDo next)) rfl base same env,
    transfer_valid (original := act source (first.thenDo next))
      (changed := act (act source first) next) rfl base.symm reverse env⟩

theorem normalized_regroup (source : Source Γ family d) (first : Morphism Γ Δ source.mask middle)
    (next : Morphism Δ Θ middle target) (env : Environment Θ f)
    (before : (act (act source first) next).Normal env)
    (after : (act source (first.thenDo next)).Normal env) (sub : CubeSub f g) :
    (before.system.inferAt sub).map family.codes.denote =
      (after.system.inferAt sub).map family.codes.denote := by
  by_cases active : (Extent.formula target).holds sub
  · exact (before.exactReading sub active).trans
      (((first.mixed.act_compose next.mixed source.term).observe env sub).trans (after.exactReading sub active).symm)
  · cases readBefore : before.system.inferAt sub with
    | none =>
      cases readAfter : after.system.inferAt sub with
      | none => rfl
      | some result => exact (active ((after.accepted sub).mp (by simp [readAfter]))).elim
    | some result => exact (active ((before.accepted sub).mp (by simp [readBefore]))).elim

end Morphism

structure Cover (Γ : List Family) (family : Family) (d : Nat) where
  mask : Dimension d
  base : family.context.Code d
  branches : OpenPoints Γ family d

namespace Cover

variable (cover : Cover Γ family d) (env : Environment Γ d)

def source : Source Γ family d :=
  ⟨cover.mask, cover.base, .system cover.base cover.branches⟩

abbrev written := (cover.branches.instantiate env).written

/-- Declarative locality is expressed directly at every probe of the
original face. The written branches may be undefined away from it. -/
structure Local where
  covers : ∀ {e} (sub : CubeSub d e), (Extent.formula cover.mask).holds sub →
    ∃ branch ∈ cover.written env, (Extent.formula branch.1).holds sub
  typed : ∀ branch ∈ cover.written env, ∀ {e} (sub : CubeSub d e),
    (Extent.formula cover.mask).holds sub → (Extent.formula branch.1).holds sub →
    ∃ code, branch.2.inferAt sub = some code ∧
      family.type.family.projection.apply (family.codes.denote code) =
        family.context.family.restrict (family.context.denote cover.base) sub
  agrees : ∀ left ∈ cover.written env, ∀ right ∈ cover.written env, ∀ {e} (sub : CubeSub d e),
    (Extent.formula cover.mask).holds sub →
    (Extent.formula left.1).holds sub → (Extent.formula right.1).holds sub →
    ∃ first next, left.2.inferAt sub = some first ∧ right.2.inferAt sub = some next ∧
      family.codes.denote first = family.codes.denote next

private theorem prepared_read {sub : CubeSub d e}
    {original : Dimension d × Expr family d} {chart : Profile e} {entry : CheckedTerm family e}
    (found : original.2.elaborate (sub.thenDo (clampClause chart)) = some entry)
    (probe : CubeSub e f) (active : (Extent.formula (profileDimension chart)).holds probe) :
    ∃ code, original.2.inferAt (sub.thenDo probe) = some code ∧
      family.codes.denote code = family.restrict (family.codes.denote entry.code) probe := by
  have read : original.2.inferAt (sub.thenDo (clampClause chart)) = some entry.code := by
    rw [Expr.inferAt, found, Option.map_some]
  obtain ⟨fresh, computed, value⟩ := original.2.inferAt_stable _ probe read
  have equivalent : CubeEquivalent ((sub.thenDo (clampClause chart)).thenDo probe) (sub.thenDo probe) := by
    rw [cube_compose]
    exact (FaceCharts.chart_absorbs active).before sub
  have same := original.2.inferAt_equivalent equivalent
  rw [computed, Option.map_some] at same
  obtain ⟨code, read, eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨code, read, eq.trans value⟩

private theorem branch_of_prepared {sub : CubeSub d e} {rows : List (PointRow family e)}
    (prepared : (cover.branches.instantiate env).elaborate sub = some rows)
    {row : PointRow family e} (listed : row ∈ rows) (probe : CubeSub e f)
    (active : (Extent.formula row.guard).holds probe) :
    ∃ original ∈ cover.written env, (Extent.formula original.1).holds (sub.thenDo probe) ∧
      ∃ code, original.2.inferAt (sub.thenDo probe) = some code ∧
        family.codes.denote code = family.restrict (family.codes.denote row.result.code) probe := by
  obtain ⟨original, originalIn, chart, inChart, guard, found⟩ :=
    ((cover.branches.instantiate env).elaborated_member sub prepared row).mp listed
  have onChart : (Extent.formula (profileDimension chart)).holds probe := guard ▸ active
  have onOriginal := (FaceCharts.covers_iff (original.1.subst sub) probe).mpr ⟨chart, inChart, onChart⟩
  rw [← Extent.formula_pull] at onOriginal
  exact ⟨original, originalIn, onOriginal, prepared_read found probe onChart⟩

private theorem local_system (premises : cover.Local env) (sub : CubeSub d e)
    (inMask : (Extent.formula cover.mask).holds sub) :
    ((Expr.system cover.base (cover.branches.instantiate env)).elaborate sub).isSome = true := by
  let branches := cover.branches.instantiate env
  have accepted : (branches.elaborate sub).isSome = true := by
    apply (branches.elaborate_defined sub).mpr
    intro original listed chart inChart
    have active := FaceCharts.canonical_active inChart
    rw [← Extent.formula_pull] at active
    obtain ⟨code, read, _⟩ := premises.typed original listed (sub.thenDo (clampClause chart))
      ((Extent.formula cover.mask).stable inMask (clampClause chart)) active
    obtain ⟨checked, accepted, _⟩ := Option.map_eq_some_iff.mp read
    rw [accepted]
    rfl
  obtain ⟨rows, prepared⟩ := Option.isSome_iff_exists.mp accepted
  apply (Expr.system_scope cover.base branches sub).mpr
  refine ⟨rows, prepared, ?_, premises.covers sub inMask⟩
  constructor
  · intro branch listed f probe active
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨origin, originIn, onOrigin, code, read, exactValue⟩ :=
      cover.branch_of_prepared env prepared member probe active
    obtain ⟨typed, typedRead, atBase⟩ := premises.typed origin originIn (sub.thenDo probe)
      ((Extent.formula cover.mask).stable inMask probe) onOrigin
    refine ⟨family.codes.rename row.result.code probe, rfl, ?_⟩
    change family.codes.denote code =
      family.type.family.total.restrict (family.codes.denote row.result.code) probe at exactValue
    change family.type.family.projection.apply (family.codes.denote (family.codes.rename row.result.code probe)) =
      family.context.family.restrict (family.context.denote (family.context.rename cover.base sub)) probe
    rw [family.codes.rename_denote, ← exactValue, Option.some.inj (read.symm.trans typedRead), atBase,
      family.context.rename_denote, family.context.family.compose]
  · intro left inLeft right inRight f probe onLeft onRight
    obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨q, qIn, rfl⟩ := List.mem_map.mp inRight
    obtain ⟨a, aIn, aActive, codeA, readA, exactA⟩ :=
      cover.branch_of_prepared env prepared pIn probe onLeft
    obtain ⟨b, bIn, bActive, codeB, readB, exactB⟩ :=
      cover.branch_of_prepared env prepared qIn probe onRight
    obtain ⟨u, v, readU, readV, same⟩ := premises.agrees a aIn b bIn (sub.thenDo probe)
      ((Extent.formula cover.mask).stable inMask probe) aActive bActive
    refine ⟨family.codes.rename p.result.code probe, family.codes.rename q.result.code probe, rfl, rfl, ?_⟩
    change family.codes.denote codeA =
      family.type.family.total.restrict (family.codes.denote p.result.code) probe at exactA
    change family.codes.denote codeB =
      family.type.family.total.restrict (family.codes.denote q.result.code) probe at exactB
    rw [family.codes.rename_denote, family.codes.rename_denote, ← exactA, ← exactB,
      Option.some.inj (readA.symm.trans readU), Option.some.inj (readB.symm.trans readV)]
    exact same

private theorem reads_original {sub : CubeSub d e} {result : CheckedTerm family e}
    (accepted : (Expr.system cover.base (cover.branches.instantiate env)).elaborate sub = some result)
    {original : Dimension d × Expr family d} (listed : original ∈ cover.written env)
    (active : (Extent.formula original.1).holds sub) :
    ∃ code, original.2.inferAt sub = some code ∧ family.codes.denote code = family.codes.denote result.code := by
  let branches := cover.branches.instantiate env
  have pulled : (Extent.formula (original.1.subst sub)).holds CubeSub.identity := by
    rw [← Extent.formula_pull]
    change (Extent.formula original.1).holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  obtain ⟨chart, chartIn, onChart⟩ := (FaceCharts.covers_iff _ _).mp pulled
  obtain ⟨rows, prepared, finished⟩ := Option.bind_eq_some_iff.mp accepted
  have all := (branches.elaborate_defined sub).mp (by
    change ((cover.branches.instantiate env).elaborate sub).isSome = true
    rw [prepared]
    rfl) original listed chart chartIn
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp all
  let row : PointRow family e := ⟨profileDimension chart, entry⟩
  have rowIn := (branches.elaborated_member sub prepared row).mpr ⟨original, listed, chart, chartIn, rfl, found⟩
  obtain ⟨code, read, value⟩ := prepared_read found CubeSub.identity onChart
  rw [cube_right_identity] at read
  have agree := finishSystem_agrees _ rows finished CubeSub.identity rowIn onChart
  have equality : family.codes.denote result.code = family.codes.denote entry.code :=
    (family.type.family.total.identity _).symm.trans
      (agree.trans (family.type.family.total.identity _))
  exact ⟨code, read, (value.trans (family.type.family.total.identity _)).trans equality.symm⟩

/-- The cover rule has exactly the semantic branch, incidence, and
overlap premises at the source face, even for partial open inputs. -/
theorem valid_iff : cover.source.Valid env ↔ cover.Local env := by
  constructor
  · intro valid
    have accept {e} (sub : CubeSub d e) (inMask : (Extent.formula cover.mask).holds sub) :
        ∃ checked, (Expr.system cover.base (cover.branches.instantiate env)).elaborate sub = some checked := by
      obtain ⟨_, code, _⟩ := valid sub inMask
      obtain ⟨result, read, _⟩ := Option.map_eq_some_iff.mp code
      exact ⟨result, read⟩
    constructor
    · intro e sub inMask
      obtain ⟨checked, found⟩ := accept sub inMask
      obtain ⟨_, _, _, coverage⟩ := (Expr.system_scope cover.base (cover.branches.instantiate env) sub).mp
        (by rw [found]; rfl)
      exact coverage
    · intro original listed e sub inMask active
      obtain ⟨checked, found⟩ := accept sub inMask
      obtain ⟨code, read, equal⟩ := cover.reads_original env found listed active
      exact ⟨code, read, (congrArg family.type.family.projection.apply equal).trans
        (Expr.system_over _ _ sub found)⟩
    · intro a aIn b bIn e sub inMask onA onB
      obtain ⟨checked, found⟩ := accept sub inMask
      obtain ⟨first, readFirst, equalFirst⟩ := cover.reads_original env found aIn onA
      obtain ⟨next, readNext, equalNext⟩ := cover.reads_original env found bIn onB
      exact ⟨first, next, readFirst, readNext, equalFirst.trans equalNext.symm⟩
  · intro premises e sub inMask
    obtain ⟨checked, found⟩ := Option.isSome_iff_exists.mp (cover.local_system env premises sub inMask)
    refine ⟨checked.code, ?_, Expr.system_over cover.base (cover.branches.instantiate env) sub found⟩
    change ((Expr.system cover.base (cover.branches.instantiate env)).elaborate sub).map CheckedTerm.code = _
    rw [found, Option.map_some]

theorem normalize_iff : (cover.source.normalize env).isSome = true ↔ cover.Local env :=
  (cover.source.normalize_iff env).trans (cover.valid_iff env)

end Cover

namespace Examples

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat
private def upper : Dimension 1 := .literal 0 true
private def lower : Dimension 1 := .literal 0 false
private def endpoints : Dimension 1 := .join upper lower

private def environment : Environment [numerals] 1 :=
  Environment.extend (Γ := []) (fun {_} slot => nomatch slot)
    (.ordinary (.given 2) : Expr numerals 1)

private def cutTwo : OpenExpr [numerals] numerals 1 :=
  .cut (.var .here) (.var .here)

private def seven : OpenExpr [numerals] numerals 1 :=
  .closed (.ordinary (.given 7))

private def complete : Cover [numerals] numerals 1 :=
  ⟨endpoints, (), .cons upper cutTwo (.cons lower seven .nil)⟩

private def conflicting : Cover [numerals] numerals 1 :=
  ⟨endpoints, (), .cons upper cutTwo (.cons .top seven .nil)⟩

private def missing : Cover [numerals] numerals 1 :=
  ⟨endpoints, (), .cons upper cutTwo .nil⟩

private def voidCover : Cover [numerals] numerals 1 :=
  { conflicting with mask := .bottom }

private def read (cover : Cover [numerals] numerals 1) (probe : CubeSub 1 e) : Option Nat :=
  (cover.source.normalize environment).bind (fun normal => normal.system.inferAt probe)

#guard read complete (CubeSub.close true) == some 2
#guard read complete (CubeSub.close false) == some 7
#guard (read complete CubeSub.identity).isNone
#guard (conflicting.source.normalize environment).isNone
#guard (missing.source.normalize environment).isNone
#guard (voidCover.source.normalize environment).isSome
#guard (read voidCover (CubeSub.close true)).isNone

end Examples

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms.ScopedJudgement
