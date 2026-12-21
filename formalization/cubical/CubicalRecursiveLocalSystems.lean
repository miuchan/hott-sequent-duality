import CubicalRecursiveMaskedNaturality
import CubicalMovingFaceGlueInference

namespace NatCubical.Glue.Sections.ComposedKanInference.LocalSystems

open BoundSides (CubeSub Dimension profileDimension)
open RecursiveMasks (lower inferAt_stable inferAt_equivalent compareOn compareOn_iff)

variable {family : Family} {d e : Nat}

structure Branch (family : Family) (d : Nat) where
  guard : Dimension d
  body : Term family d

structure System (family : Family) (d : Nat) where
  base : family.context.Code d
  branches : List (Branch family d)

private def joinGuards : List (Branch family d) → Dimension d
  | [] => .bottom
  | branch :: rest => .join branch.guard (joinGuards rest)

def System.face (system : System family d) : Dimension d := joinGuards system.branches

private theorem joinGuards_active (branches : List (Branch family d)) (sub : CubeSub d e) :
    (Extent.formula (joinGuards branches)).holds sub ↔
      ∃ branch ∈ branches, (Extent.formula branch.guard).holds sub := by
  induction branches with
  | nil =>
    constructor
    · intro impossible
      exact False.elim (Bool.noConfusion impossible)
    · rintro ⟨branch, listed, _⟩
      cases listed
  | cons branch tail ih =>
    rw [joinGuards, ← Extent.formula_union]
    change ((Extent.formula branch.guard).holds sub ∨ (Extent.formula (joinGuards tail)).holds sub) ↔ _
    rw [ih]
    constructor
    · rintro (head | ⟨later, listed, supported⟩)
      · exact ⟨branch, List.mem_cons_self, head⟩
      · exact ⟨later, List.mem_cons_of_mem _ listed, supported⟩
    · rintro ⟨written, listed, supported⟩
      rcases List.mem_cons.mp listed with rfl | later
      · exact .inl supported
      · exact .inr ⟨written, later, supported⟩

theorem System.face_active (system : System family d) (sub : CubeSub d e) :
    (Extent.formula system.face).holds sub ↔
      ∃ branch ∈ system.branches, (Extent.formula branch.guard).holds sub :=
  joinGuards_active system.branches sub

/-- The code is checked in the actual fibre over the declared base
point at each canonical chart of the branch. -/
def Branch.overAt (branch : Branch family d) (base : family.context.Code d) (sub : CubeSub d e) : Bool :=
  match RecursiveMasks.inferAt branch.body sub with
  | none => false
  | some code => family.context.equal (family.codes.encode code) (family.context.rename base sub)

def Branch.Over (branch : Branch family d) (base : family.context.Code d) (sub : CubeSub d e) : Prop :=
  ∃ code, RecursiveMasks.inferAt branch.body sub = some code ∧
    family.type.family.projection.apply (family.codes.denote code) =
      family.context.family.restrict (family.context.denote base) sub

theorem Branch.overAt_iff (branch : Branch family d) (base : family.context.Code d) (sub : CubeSub d e) :
    branch.overAt base sub = true ↔ branch.Over base sub := by
  cases read : RecursiveMasks.inferAt branch.body sub <;>
    simp [Branch.overAt, Branch.Over, read, family.context.equal_iff, family.codes.sound, family.context.rename_denote]

private theorem Branch.Over.restrict {branch : Branch family d} {base : family.context.Code d}
    {sub : CubeSub d e} (above : branch.Over base sub) (next : CubeSub e f) :
    branch.Over base (sub.thenDo next) := by
  obtain ⟨code, read, atBase⟩ := above
  obtain ⟨newCode, checked, value⟩ := inferAt_stable branch.body sub next read
  refine ⟨newCode, checked, ?_⟩
  rw [value, ← family.type.family.projection.natural, atBase, family.context.family.compose]

private theorem Branch.Over.congruent {branch : Branch family d} {base : family.context.Code d}
    {before after : CubeSub d e} (same : CubeEquivalent before after) (above : branch.Over base before) :
    branch.Over base after := by
  obtain ⟨code, read, atBase⟩ := above
  have agrees := inferAt_equivalent branch.body same
  rw [read, Option.map_some] at agrees
  obtain ⟨translated, checked, meaning⟩ := Option.map_eq_some_iff.mp agrees.symm
  refine ⟨translated, checked, ?_⟩
  rw [meaning, atBase, family.context.family.congruent _ same]

def Branch.check (branch : Branch family d) (base : family.context.Code d) : Bool :=
  (FaceCharts.canonical branch.guard).all (fun chart => branch.overAt base (GeneratedGuard.clampClause chart))

theorem Branch.check_iff (branch : Branch family d) (base : family.context.Code d) :
    branch.check base = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula branch.guard).holds sub → branch.Over base sub := by
  simp only [Branch.check, List.all_eq_true, Branch.overAt_iff]
  constructor
  · intro all e sub active
    obtain ⟨chart, listed, supported⟩ := (FaceCharts.covers_iff branch.guard sub).mp active
    exact ((all chart listed).restrict sub).congruent (FaceCharts.chart_absorbs supported)
  · intro all chart listed
    exact all _ (FaceCharts.canonical_active listed)

def System.check (system : System family d) : Bool :=
  system.branches.all (fun branch => branch.check system.base) &&
    system.branches.all (fun left =>
      system.branches.all (fun right => compareOn left.body right.body (.meet left.guard right.guard)))

structure System.Valid (system : System family d) : Prop where
  over : ∀ b ∈ system.branches, ∀ {e} (sub : CubeSub d e),
    (Extent.formula b.guard).holds sub → b.Over system.base sub
  overlap : ∀ left ∈ system.branches, ∀ right ∈ system.branches, ∀ {e} (sub : CubeSub d e),
    (Extent.formula left.guard).holds sub → (Extent.formula right.guard).holds sub →
    ∃ l r, RecursiveMasks.inferAt left.body sub = some l ∧ RecursiveMasks.inferAt right.body sub = some r ∧
      family.codes.denote l = family.codes.denote r

theorem System.check_iff (system : System family d) : system.check = true ↔ system.Valid := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Branch.check_iff, compareOn_iff]
  constructor
  · rintro ⟨over, agree⟩
    refine ⟨over, ?_⟩
    intro left inLeft right inRight e sub first second
    apply agree left inLeft right inRight sub
    rw [← Extent.formula_intersection]
    exact ⟨first, second⟩
  · intro checked
    refine ⟨checked.over, ?_⟩
    intro left inLeft right inRight e sub active
    rw [← Extent.formula_intersection] at active
    exact checked.overlap left inLeft right inRight sub active.1 active.2

def System.select (system : System family d) (sub : CubeSub d e) : Option (Branch family d) :=
  system.branches.find? (fun b => (.face b.guard : GeneratedGuard d).check sub)

theorem System.select_exact {system : System family d} {sub : CubeSub d e} {branch : Branch family d}
    (found : system.select sub = some branch) :
    branch ∈ system.branches ∧ (Extent.formula branch.guard).holds sub := by
  unfold System.select at found
  have checked := List.find?_some
    (p := fun b : Branch family d => (.face b.guard : GeneratedGuard d).check sub) found
  exact ⟨List.mem_of_find?_eq_some found, (GeneratedGuard.check_iff _ _).mp checked⟩

theorem System.select_some (system : System family d) (sub : CubeSub d e)
    (active : (Extent.formula system.face).holds sub) :
    ∃ branch, system.select sub = some branch := by
  apply Option.isSome_iff_exists.mp
  rw [System.select, List.find?_isSome]
  obtain ⟨branch, listed, supported⟩ := (system.face_active sub).mp active
  exact ⟨branch, listed, (GeneratedGuard.check_iff _ _).mpr supported⟩

/-- Specialization keeps the checked program of the selected branch. -/
def System.programAt (system : System family d) (sub : CubeSub d e) : Option (Term family e) :=
  (system.select sub).map (fun branch => lower branch.body sub)

def System.inferAt (system : System family d) (sub : CubeSub d e) : Option (family.Code e) :=
  (system.programAt sub).bind Term.inferCode

def System.compileAt (system : System family d) (sub : CubeSub d e) :
    Option (CheckedKanJudgement.AcceptedJudgement family.context.family family.type e) :=
  (system.programAt sub).bind Term.compile

def System.normalizeAt (system : System family d) (sub : CubeSub d e) : Option (Term family e) :=
  (system.programAt sub).bind Term.cutNormal

theorem System.Valid.read_branch {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    {branch : Branch family d} (listed : branch ∈ system.branches)
    (onBranch : (Extent.formula branch.guard).holds sub) :
    ∃ picked localCode, system.inferAt sub = some picked ∧
      RecursiveMasks.inferAt branch.body sub = some localCode ∧ family.codes.denote picked = family.codes.denote localCode := by
  have known := (system.face_active sub).mpr ⟨branch, listed, onBranch⟩
  obtain ⟨selected, chosen⟩ := system.select_some sub known
  obtain ⟨member, active⟩ := system.select_exact chosen
  obtain ⟨first, next, readFirst, readNext, same⟩ := valid.overlap selected member branch listed sub active onBranch
  exact ⟨first, next, by simpa [System.inferAt, System.programAt, chosen, RecursiveMasks.inferAt] using readFirst,
    readNext, same⟩

theorem System.Valid.infer_valid {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    (active : (Extent.formula system.face).holds sub) :
    ∃ code, system.inferAt sub = some code ∧ family.type.family.projection.apply (family.codes.denote code) =
      family.context.family.restrict (family.context.denote system.base) sub := by
  obtain ⟨branch, selected⟩ := system.select_some sub active
  obtain ⟨member, onBranch⟩ := system.select_exact selected
  obtain ⟨code, read, above⟩ := valid.over branch member sub onBranch
  exact ⟨code, by simpa [System.inferAt, System.programAt, selected, RecursiveMasks.inferAt] using read, above⟩

theorem System.Valid.infer_iff {system : System family d} (valid : system.Valid) (sub : CubeSub d e) :
    (system.inferAt sub).isSome = true ↔ (Extent.formula system.face).holds sub := by
  constructor
  · intro accepted
    cases found : system.select sub with
    | none => simp [System.inferAt, System.programAt, found] at accepted
    | some branch =>
      have ⟨member, active⟩ := system.select_exact found
      exact (system.face_active sub).mpr ⟨branch, member, active⟩
  · intro active
    obtain ⟨code, ready, _⟩ := valid.infer_valid sub active
    simp [ready]

theorem System.Valid.compile_iff {system : System family d} (valid : system.Valid) (sub : CubeSub d e) :
    (system.compileAt sub).isSome = true ↔ (Extent.formula system.face).holds sub := by
  rw [← valid.infer_iff]
  unfold System.compileAt System.inferAt
  cases system.programAt sub with
  | none => rfl
  | some term => exact term.compile_accepted

theorem System.normalize_exact {system : System family d} {sub : CubeSub d e} {code : family.Code e}
    (accepted : system.inferAt sub = some code) :
    system.normalizeAt sub = some (.given code) ∧
      ∃ program, system.programAt sub = some program ∧ program.CutSteps (.given code) := by
  cases program : system.programAt sub with
  | none => simp [System.inferAt, program] at accepted
  | some term =>
    have checked : term.inferCode = some code := by simpa [System.inferAt, program] using accepted
    exact ⟨by simp [System.normalizeAt, program, Term.cutNormal, checked],
      term, rfl, term.cutNormal_reaches checked⟩

theorem System.Valid.infer_restrict {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    (next : CubeSub e f) {code : family.Code e} (accepted : system.inferAt sub = some code) :
    ∃ result, system.inferAt (sub.thenDo next) = some result ∧
      family.codes.denote result = family.restrict (family.codes.denote code) next := by
  have whole := (valid.infer_iff sub).mp (by simp [accepted])
  obtain ⟨branch, chosen⟩ := system.select_some sub whole
  obtain ⟨listed, active⟩ := system.select_exact chosen
  have read : RecursiveMasks.inferAt branch.body sub = some code := by
    simpa [System.inferAt, System.programAt, chosen, RecursiveMasks.inferAt] using accepted
  obtain ⟨pulled, pulledRead, exactPull⟩ := inferAt_stable branch.body sub next read
  obtain ⟨result, wanted, selected, present, meaning⟩ := valid.read_branch (sub.thenDo next) listed
    ((Extent.formula branch.guard).stable active next)
  have same := Option.some.inj (present.symm.trans pulledRead)
  exact ⟨result, selected, meaning.trans ((congrArg family.codes.denote same).trans exactPull)⟩

theorem System.Valid.infer_congruent {system : System family d} (valid : system.Valid)
    {first next : CubeSub d e} (equal : CubeEquivalent first next)
    {code : family.Code e} (accepted : system.inferAt first = some code) :
    ∃ result, system.inferAt next = some result ∧ family.codes.denote result = family.codes.denote code := by
  have whole := (valid.infer_iff first).mp (by simp [accepted])
  obtain ⟨branch, chosen⟩ := system.select_some first whole
  obtain ⟨listed, active⟩ := system.select_exact chosen
  have read : RecursiveMasks.inferAt branch.body first = some code := by
    simpa [System.inferAt, System.programAt, chosen, RecursiveMasks.inferAt] using accepted
  have sem := inferAt_equivalent branch.body equal
  rw [read, Option.map_some] at sem
  obtain ⟨localCode, translated, exactValue⟩ := Option.map_eq_some_iff.mp sem.symm
  obtain ⟨result, localResult, selected, present, meaning⟩ := valid.read_branch next listed
    (((Extent.formula branch.guard).congruent equal).mp active)
  have same := Option.some.inj (present.symm.trans translated)
  exact ⟨result, selected, meaning.trans ((congrArg family.codes.denote same).trans exactValue)⟩

def System.saved (system : System family d) (valid : system.Valid) :
    Partial family.type.family.total (Extent.formula system.face) where
  value sub active := family.codes.denote ((system.inferAt sub).get ((valid.infer_iff sub).mpr active))
  natural sub next active after := by
    let code := (system.inferAt sub).get ((valid.infer_iff sub).mpr active)
    have read : system.inferAt sub = some code := Option.eq_some_of_isSome _
    obtain ⟨result, checked, value⟩ := valid.infer_restrict sub next read
    change family.restrict (family.codes.denote code) next =
      family.codes.denote ((system.inferAt _).get ((valid.infer_iff _).mpr after))
    rw [Option.get_of_eq_some _ checked]
    exact value.symm
  congruent {e} {first next} equal active after := by
    let code := (system.inferAt first).get ((valid.infer_iff first).mpr active)
    have read : system.inferAt first = some code := Option.eq_some_of_isSome _
    obtain ⟨result, checked, value⟩ := valid.infer_congruent equal read
    change family.codes.denote code =
      family.codes.denote ((system.inferAt next).get ((valid.infer_iff _).mpr after))
    rw [Option.get_of_eq_some _ checked]
    exact value.symm

theorem System.saved_on_branch {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    (active : (Extent.formula system.face).holds sub) {branch : Branch family d} (listed : branch ∈ system.branches)
    (onBranch : (Extent.formula branch.guard).holds sub) {code : family.Code e}
    (checked : RecursiveMasks.inferAt branch.body sub = some code) :
    (system.saved valid).value sub active = family.codes.denote code := by
  obtain ⟨picked, own, selected, ready, same⟩ := valid.read_branch sub listed onBranch
  have exactCode := Option.some.inj (ready.symm.trans checked)
  change family.codes.denote ((system.inferAt sub).get ((valid.infer_iff sub).mpr active)) = family.codes.denote code
  rw [Option.get_of_eq_some _ selected]
  exact same.trans (congrArg family.codes.denote exactCode)

theorem System.saved_over {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    (active : (Extent.formula system.face).holds sub) :
    family.type.family.projection.apply ((system.saved valid).value sub active) =
      family.context.family.restrict (family.context.denote system.base) sub := by
  obtain ⟨code, ready, value⟩ := valid.infer_valid sub active
  change family.type.family.projection.apply
      (family.codes.denote ((system.inferAt sub).get ((valid.infer_iff sub).mpr active))) = _
  rw [Option.get_of_eq_some _ ready]
  exact value


/-- User-facing check followed by specialization. Ill-formed systems
are rejected even on probes with an individually accepted branch. -/
def System.checkThenNormalizeAt (system : System family d) (sub : CubeSub d e) :
    Option (Term family e) :=
  if system.check then system.normalizeAt sub else none

theorem System.checkThenNormalizeAt_iff (system : System family d) (sub : CubeSub d e) :
    (system.checkThenNormalizeAt sub).isSome = true ↔
      system.Valid ∧ (Extent.formula system.face).holds sub := by
  by_cases checked : system.check = true
  · have valid := (system.check_iff).mp checked
    have same : (system.normalizeAt sub).isSome = (system.inferAt sub).isSome := by
      unfold System.normalizeAt System.inferAt
      cases system.programAt sub <;> simp [Term.cutNormal]
    simp [System.checkThenNormalizeAt, checked, same, valid, valid.infer_iff sub]
  · have invalid := fun h => checked ((system.check_iff).mpr h)
    simp [System.checkThenNormalizeAt, checked]
    exact fun valid _ => invalid valid

/-- Side masks are exterior to the bound composition dimension. -/
structure LineSystem (family : Family) (d : Nat) where
  base : family.context.Code (d+1)
  sides : List (MaskedWalls.Side family d)

def LineSystem.asSystem (lines : LineSystem family d) : System family (d+1) :=
  ⟨lines.base, lines.sides.map (fun side => ⟨side.guard.subst CubeSub.weaken, side.line⟩)⟩

private def lineFace : List (MaskedWalls.Side family d) → Dimension d
  | [] => .bottom
  | side :: rest => .join side.guard (lineFace rest)

def LineSystem.face (lines : LineSystem family d) : Dimension d := lineFace lines.sides

private theorem lineFace_weaken (sides : List (MaskedWalls.Side family d)) :
    joinGuards (sides.map (fun side => ⟨side.guard.subst CubeSub.weaken, side.line⟩)) =
      (lineFace sides).subst CubeSub.weaken := by
  induction sides with
  | nil => rfl
  | cons side rest ih => simp [joinGuards, lineFace, Dimension.subst, ih]

private theorem weakened_guard (face : Dimension d) (sub : CubeSub d e) :
    (Extent.formula (face.subst CubeSub.weaken)).holds sub.lift ↔ (Extent.formula face).holds sub := by
  rw [← Extent.formula_pull]
  change (Extent.formula face).holds (CubeSub.weaken.thenDo sub.lift) ↔ _
  have same : CubeSub.weaken.thenDo sub.lift = sub.thenDo CubeSub.weaken := rfl
  rw [same]
  constructor
  · intro active
    have restricted := (Extent.formula face).stable active (CubeSub.close false)
    rwa [cube_compose, weaken_close, cube_right_identity] at restricted
  · intro active
    exact (Extent.formula face).stable active CubeSub.weaken

theorem LineSystem.lift_active (lines : LineSystem family d) (sub : CubeSub d e) :
    (Extent.formula lines.asSystem.face).holds sub.lift ↔ (Extent.formula lines.face).holds sub := by
  change (Extent.formula (joinGuards (lines.sides.map
    (fun side => ⟨side.guard.subst CubeSub.weaken, side.line⟩)))).holds sub.lift ↔ _
  rw [lineFace_weaken]
  exact weakened_guard lines.face sub

/-- Read the entire line at a lifted cube, keeping the composition
dimension free. This is the wall input of the original CCHM box. -/
def LineSystem.wall (lines : LineSystem family d) (valid : lines.asSystem.Valid) :
    Wall family.type.family.total (Extent.formula lines.face) where
  value sub active := (lines.asSystem.saved valid).value sub.lift ((lines.lift_active sub).mpr active)
  natural sub next active after := by
    have supported := (lines.lift_active sub).mpr active
    have onwards := (Extent.formula lines.asSystem.face).stable supported next.lift
    exact ((lines.asSystem.saved valid).natural sub.lift next.lift supported onwards).trans
      ((lines.asSystem.saved valid).congruent
        (by rw [CubeSub.lift_compose]; intro _ _; rfl) onwards ((lines.lift_active _).mpr after))
  congruent equal _active _after := (lines.asSystem.saved valid).congruent equal.lift _ _

theorem LineSystem.wall_over (lines : LineSystem family d) (valid : lines.asSystem.Valid)
    (sub : CubeSub d e) (active : (Extent.formula lines.face).holds sub) :
    family.type.family.projection.apply ((lines.wall valid).value sub active) =
      family.context.family.restrict (family.context.denote lines.base) sub.lift :=
  System.saved_over valid sub.lift ((lines.lift_active sub).mpr active)

def LineSystem.box (lines : LineSystem family d) (valid : lines.asSystem.Valid)
    (cap : family.At d)
    (capAt : family.type.family.projection.apply cap =
      family.context.family.restrict (family.context.denote lines.base) (CubeSub.close false))
    (lower : ∀ {e} (sub : CubeSub d e) (active : (Extent.formula lines.face).holds sub),
      ((lines.wall valid).endpoint false).value sub active = family.restrict cap sub) :
    Box family.type.family.projection d :=
  ⟨family.context.denote lines.base, Extent.formula lines.face, cap, lines.wall valid,
    capAt, lines.wall_over valid, lower⟩


private theorem source_written (sides : List (MaskedWalls.Side family d)) :
    RecursiveMasks.sourceSides (RecursiveMasks.writtenRows sides) = sides := by
  induction sides with
  | nil => rfl
  | cons side rest ih => cases side; simp [RecursiveMasks.sourceSides, RecursiveMasks.writtenRows, ih]

private theorem LineSystem.support (lines : LineSystem family d) (sub : CubeSub d e) :
    (Extent.formula lines.face).holds sub ↔
      ∃ s ∈ lines.sides, (Extent.formula s.guard).holds sub := by
  rw [← lines.lift_active sub, lines.asSystem.face_active sub.lift]
  constructor
  · rintro ⟨branch, listed, active⟩
    obtain ⟨side, present, rfl⟩ := List.mem_map.mp listed
    exact ⟨side, present, (weakened_guard side.guard sub).mp active⟩
  · rintro ⟨side, listed, active⟩
    exact ⟨⟨side.guard.subst CubeSub.weaken, side.line⟩,
      List.mem_map.mpr ⟨side, listed, rfl⟩, (weakened_guard side.guard sub).mpr active⟩

/-- The recursive compiler uses the whole system wall, with the same
actual chosen composite as composition of the assembled partial lines. -/
theorem LineSystem.compiled_box (lines : LineSystem family d) (valid : lines.asSystem.Valid)
    {cap : Term family d} {code : family.Code d}
    (cert : RecursiveMasks.Composition lines.base cap (RecursiveMasks.writtenRows lines.sides)
      CubeSub.identity code) :
    ∃ capAt lower, cert.box.box = lines.box valid cert.box.box.cap capAt lower := by
  have sameExtent : ∀ {e} (sub : CubeSub d e),
      cert.box.box.extent.holds sub ↔ (Extent.formula lines.face).holds sub := by
    intro e sub
    rw [cert.extent sub, cube_left_identity, source_written, lines.support sub]
  have sameWall : ∀ {e} (sub : CubeSub d e) (old : cert.box.box.extent.holds sub)
      (new : (Extent.formula lines.face).holds sub),
      cert.box.box.side.value sub old = (lines.wall valid).value sub new := by
    intro e sub old new
    obtain ⟨row, listed, active⟩ := (cert.box.extent_exact sub).mp old
    obtain ⟨side, original, chart, chartIn, guard, checked⟩ :=
      (RecursiveMasks.chartCodes_mem _ CubeSub.identity cert.wallReady row).mp listed
    rw [source_written] at original
    have onChart : (Extent.formula (profileDimension chart)).holds sub := guard ▸ active
    have onSide := (FaceCharts.covers_iff _ _).mpr
      ⟨chart, by simpa only [Dimension.subst_identity] using chartIn, onChart⟩
    rw [cube_left_identity] at checked
    obtain ⟨pulled, pulledRead, value⟩ := inferAt_stable side.line (GeneratedGuard.clampClause chart).lift sub.lift checked
    have factor : CubeEquivalent ((GeneratedGuard.clampClause chart).lift.thenDo sub.lift) sub.lift := by
      rw [CubeSub.lift_compose]
      exact (FaceCharts.chart_absorbs onChart).lift
    have same := inferAt_equivalent side.line factor
    rw [pulledRead, Option.map_some] at same
    obtain ⟨observed, observedRead, agrees⟩ := Option.map_eq_some_iff.mp same.symm
    let branch : Branch family (d+1) := ⟨side.guard.subst CubeSub.weaken, side.line⟩
    have branchListed : branch ∈ lines.asSystem.branches := List.mem_map.mpr ⟨side, original, rfl⟩
    have localValue := System.saved_on_branch valid sub.lift ((lines.lift_active sub).mpr new)
      branchListed ((weakened_guard side.guard sub).mpr onSide) observedRead
    exact (cert.box.row_exact sub old row listed active).trans ((localValue.trans (agrees.trans value)).symm)
  have parameter : cert.box.box.parameter = family.context.denote lines.base := by
    rw [cert.box.parameter_exact]
    change family.context.denote (family.context.rename lines.base (CubeSub.identity : CubeSub d d).lift) = _
    rw [family.context.rename_denote, cube_lift_identity, family.context.family.identity]
  have capAt := cert.box.box.capAt
  rw [parameter] at capAt
  have lower : ∀ {e} (sub : CubeSub d e) (here : (Extent.formula lines.face).holds sub),
      ((lines.wall valid).endpoint false).value sub here = family.restrict cert.box.box.cap sub := by
    intro e sub here
    have active := (sameExtent sub).mpr here
    unfold Wall.endpoint
    dsimp only
    rw [← sameWall sub active here]
    exact cert.box.box.lower sub active
  exact ⟨capAt, lower, Box.ext_components parameter (Extent.ext_holds sameExtent) rfl sameWall⟩


namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev numerals := discreteFamily Nat

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true

private def branchOf (guard : Dimension 2) : Branch numerals 2 :=
  ⟨guard, .compose () (.given 7) (.cons guard.neg (.given 8) .nil)⟩

private def system : System numerals 2 :=
  ⟨(), [branchOf i, branchOf j]⟩

private def firstProbe : CubeSub 2 1 := fun k =>
  if k.val = 0 then .literal 0 true else .top

private def further : CubeSub 1 0 := fun _ => .top

#guard (branchOf i).body.inferCode.isNone
#guard (branchOf j).body.inferCode.isNone
#guard system.check
#guard ((system.select firstProbe).map Branch.guard) == some j
#guard ((system.select (firstProbe.thenDo further)).map Branch.guard) == some i
#guard (system.checkThenNormalizeAt firstProbe).bind Term.inferCode == some 7
#guard (system.checkThenNormalizeAt (firstProbe.thenDo further)).bind Term.inferCode == some 7

private def disagree : System numerals 2 :=
  ⟨(), [branchOf i, ⟨j, .given 8⟩]⟩

#guard !disagree.check
#guard (disagree.checkThenNormalizeAt firstProbe).isNone

private def lineOf (guard : Dimension 2) : MaskedWalls.Side numerals 2 :=
  ⟨guard, .compose () (.given 7) (.cons ((guard.subst CubeSub.weaken).neg) (.given 8) .nil)⟩

private def wall : LineSystem numerals 2 :=
  ⟨(), [lineOf i, lineOf j]⟩

#guard wall.asSystem.check
#guard (RecursiveMasks.inferAt
  (Term.compose (family := numerals) () (.given 7) (RecursiveMasks.writtenRows wall.sides))
  CubeSub.identity : Option Nat) == some 7

theorem selected_system_is_actual_box :
    ∃ cert : RecursiveMasks.Composition wall.base (.given 7) (RecursiveMasks.writtenRows wall.sides)
      CubeSub.identity 7, ∃ capAt lower,
      cert.box.box = wall.box ((wall.asSystem.check_iff).mp rfl) cert.box.box.cap capAt lower := by
  obtain ⟨cert⟩ := (RecursiveMasks.compose_exact wall.base (.given 7)
    (RecursiveMasks.writtenRows wall.sides) CubeSub.identity 7).mp rfl
  exact ⟨cert, wall.compiled_box ((wall.asSystem.check_iff).mp rfl) cert⟩

section

noncomputable section

open MovingFaceGlueInference (baseFamily)

private def mismatch : System baseFamily 1 :=
  ⟨.bottom, [⟨.top, .given (.top, fun _ => true)⟩]⟩

theorem checked_branch_with_wrong_base_rejected :
    (mismatch.inferAt CubeSub.identity).isSome = true ∧ mismatch.check = false :=
  ⟨rfl, rfl⟩

end
end
end Example

end NatCubical.Glue.Sections.ComposedKanInference.LocalSystems
