import CubicalRecursiveLocalSystems
import CubicalFinitePartialSystems

namespace NatCubical.Glue.Sections.ComposedKanInference.LocalSystems

open BoundSides (CubeSub)
open FinitePartialSystems (Presentation Corresponds)
open RecursiveMasks (inferAt_stable inferAt_equivalent)

variable {family : Family} {d : Nat}

private theorem branchRead_exists {system : System family d} (valid : system.Valid)
    {branch : Branch family d} (listed : branch ∈ system.branches)
    (sub : CubeSub d e) (active : (Extent.formula branch.guard).holds sub) :
    (RecursiveMasks.inferAt branch.body sub).isSome = true := by
  obtain ⟨code, ready, _⟩ := valid.over branch listed sub active
  simp [ready]

/-- Read a branch on its own guard, using its actual recursively
masked judgement at each generalized cube of that guard. -/
def Branch.checkedSection {system : System family d} (valid : system.Valid)
    (branch : Branch family d) (listed : branch ∈ system.branches) :
    Partial family.type.family.total (Extent.formula branch.guard) where
  value sub active :=
    family.codes.denote ((RecursiveMasks.inferAt branch.body sub).get
      (branchRead_exists valid listed sub active))
  natural sub next active after := by
    let code := (RecursiveMasks.inferAt branch.body sub).get (branchRead_exists valid listed sub active)
    have ready : RecursiveMasks.inferAt branch.body sub = some code := Option.eq_some_of_isSome _
    obtain ⟨newCode, found, same⟩ := inferAt_stable branch.body sub next ready
    change family.restrict (family.codes.denote code) next = family.codes.denote
      ((RecursiveMasks.inferAt branch.body (sub.thenDo next)).get (branchRead_exists valid listed _ after))
    rw [Option.get_of_eq_some _ found]
    exact same.symm
  congruent {e} {sub next} same active after := by
    let code := (RecursiveMasks.inferAt branch.body sub).get (branchRead_exists valid listed sub active)
    have ready : RecursiveMasks.inferAt branch.body sub = some code := Option.eq_some_of_isSome _
    have equivalent := inferAt_equivalent branch.body same
    rw [ready, Option.map_some] at equivalent
    obtain ⟨newCode, found, value⟩ := Option.map_eq_some_iff.mp equivalent.symm
    change family.codes.denote code = family.codes.denote
      ((RecursiveMasks.inferAt branch.body next).get (branchRead_exists valid listed next after))
    rw [Option.get_of_eq_some _ found]
    exact value.symm

theorem Branch.checkedSection_read {system : System family d} (valid : system.Valid)
    {branch : Branch family d} (listed : branch ∈ system.branches) (sub : CubeSub d e)
    (active : (Extent.formula branch.guard).holds sub) {code : family.Code e}
    (ready : RecursiveMasks.inferAt branch.body sub = some code) :
    (branch.checkedSection valid listed).value sub active = family.codes.denote code := by
  change family.codes.denote ((RecursiveMasks.inferAt branch.body sub).get
    (branchRead_exists valid listed sub active)) = _
  rw [Option.get_of_eq_some _ ready]

def System.presentation (system : System family d) (valid : system.Valid) :
    Presentation family.type.family.total (Extent.formula system.face) where
  count := system.branches.length
  branch index := Extent.formula (system.branches.get index).guard
  test index sub := (((system.branches.get index).guard.subst sub).erase).holds []
  test_iff index sub := (Extent.formula_holds (system.branches.get index).guard sub).symm
  part index := (system.branches.get index).checkedSection valid (List.get_mem ..)
  covers sub := by
    rw [system.face_active sub]
    constructor
    · rintro ⟨branch, listed, active⟩
      obtain ⟨index, rfl⟩ := List.get_of_mem listed
      exact ⟨index, active⟩
    · rintro ⟨index, active⟩
      exact ⟨_, List.get_mem .., active⟩
  agrees sub first next onFirst onNext := by
    have inFirst := List.get_mem system.branches first
    have inNext := List.get_mem system.branches next
    obtain ⟨l, r, left, right, same⟩ := valid.overlap _ inFirst _ inNext sub onFirst onNext
    exact (Branch.checkedSection_read valid inFirst sub onFirst left).trans
      (same.trans (Branch.checkedSection_read valid inNext sub onNext right).symm)

theorem System.presentation_saved (system : System family d) (valid : system.Valid) :
    (system.presentation valid).assemble = system.saved valid := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro e sub active after
  let picked := (system.presentation valid).pick sub active
  let branch := system.branches.get picked.val
  have listed : branch ∈ system.branches := List.get_mem ..
  obtain ⟨code, ready, _⟩ := valid.over branch listed sub picked.property
  exact ((system.presentation valid).assemble_on sub active picked.val picked.property).trans
    ((Branch.checkedSection_read valid listed sub picked.property ready).trans
      (System.saved_on_branch valid sub after listed picked.property ready).symm)

structure System.CoverChange {old new : System family d} (before : old.Valid) (after : new.Valid) : Prop where
  base : family.context.denote old.base = family.context.denote new.base
  sections : Corresponds (old.presentation before) (new.presentation after)

namespace System.CoverChange

variable {old new : System family d} {before : old.Valid} {after : new.Valid}

theorem of_overlap
    (base : family.context.denote old.base = family.context.denote new.base)
    (cover : Extent.formula old.face = Extent.formula new.face)
    (cross : ∀ {e} (sub : CubeSub d e) (left : Branch family d) (_ : left ∈ old.branches)
      (right : Branch family d) (_ : right ∈ new.branches),
      (Extent.formula left.guard).holds sub → (Extent.formula right.guard).holds sub →
      ∃ l r, RecursiveMasks.inferAt left.body sub = some l ∧ RecursiveMasks.inferAt right.body sub = some r ∧
        family.codes.denote l = family.codes.denote r) :
    System.CoverChange before after := by
  refine ⟨base, ⟨cover, ?_⟩⟩
  intro e sub left right onLeft onRight
  have inLeft := List.get_mem old.branches left
  have inRight := List.get_mem new.branches right
  obtain ⟨l, r, readLeft, readRight, equal⟩ := cross sub _ inLeft _ inRight onLeft onRight
  exact (Branch.checkedSection_read before inLeft sub onLeft readLeft).trans
    (equal.trans (Branch.checkedSection_read after inRight sub onRight readRight).symm)

theorem of_matches
    (base : family.context.denote old.base = family.context.denote new.base)
    (cover : ∀ {e} (sub : CubeSub d e), (Extent.formula old.face).holds sub → (Extent.formula new.face).holds sub)
    (readMatch : ∀ {e} (sub : CubeSub d e) (right : Branch family d) (_ : right ∈ new.branches),
      (Extent.formula right.guard).holds sub →
      ∃ left ∈ old.branches, (Extent.formula left.guard).holds sub ∧
        ∃ l r, RecursiveMasks.inferAt left.body sub = some l ∧ RecursiveMasks.inferAt right.body sub = some r ∧
          family.codes.denote l = family.codes.denote r) :
    System.CoverChange before after := by
  refine ⟨base, Corresponds.of_matches cover ?_⟩
  intro e sub index active
  let right := new.branches.get index
  have present : right ∈ new.branches := List.get_mem ..
  obtain ⟨left, listed, onLeft, l, r, lhs, rhs, equal⟩ := readMatch sub right present active
  obtain ⟨oldIndex, rfl⟩ := List.get_of_mem listed
  refine ⟨oldIndex, onLeft, ?_⟩
  exact (Branch.checkedSection_read before (List.get_mem ..) sub onLeft lhs).trans
    (equal.trans (Branch.checkedSection_read after present sub active rhs).symm)

theorem saved_pull (change : System.CoverChange before after) (sub : CubeSub d e) :
    HEq ((old.saved before).pull sub) ((new.saved after).pull sub) := by
  rw [← old.presentation_saved before, ← new.presentation_saved after]
  exact change.sections.assemble_pull_eq sub

theorem saved_values (change : System.CoverChange before after) (sub : CubeSub d e)
    (active : (Extent.formula old.face).holds sub) (nextActive : (Extent.formula new.face).holds sub) :
    (old.saved before).value sub active = (new.saved after).value sub nextActive := by
  rw [← old.presentation_saved before, ← new.presentation_saved after]
  exact change.sections.assembled_values sub active nextActive

theorem base_pull_eq (change : System.CoverChange before after) (sub : CubeSub d e) :
    family.context.family.restrict (family.context.denote old.base) sub =
      family.context.family.restrict (family.context.denote new.base) sub :=
  congrArg (fun point => family.context.family.restrict point sub) change.base

private theorem saved_read {system : System family d} (valid : system.Valid) (sub : CubeSub d e)
    (active : (Extent.formula system.face).holds sub) {code : family.Code e}
    (checked : system.inferAt sub = some code) :
    (system.saved valid).value sub active = family.codes.denote code := by
  change family.codes.denote ((system.inferAt sub).get ((valid.infer_iff sub).mpr active)) = _
  rw [Option.get_of_eq_some _ checked]

/-- A re-presentation preserves both acceptance and the actual
inferred member of every probed cube. -/
theorem inferAt_eq (change : System.CoverChange before after) (sub : CubeSub d e) :
    (old.inferAt sub).map family.codes.denote = (new.inferAt sub).map family.codes.denote := by
  have cover : Extent.formula old.face = Extent.formula new.face := change.sections.sameCover
  cases oldRead : old.inferAt sub with
  | none =>
    cases newRead : new.inferAt sub with
    | none => rfl
    | some code =>
      have newActive := (after.infer_iff sub).mp (by simp [newRead])
      have oldActive : (Extent.formula old.face).holds sub := by rw [cover]; exact newActive
      have oldSome := (before.infer_iff sub).mpr oldActive
      simp [oldRead] at oldSome
  | some oldCode =>
    have oldActive := (before.infer_iff sub).mp (by simp [oldRead])
    have newActive : (Extent.formula new.face).holds sub := by rw [← cover]; exact oldActive
    obtain ⟨newCode, newRead, _⟩ := after.infer_valid sub newActive
    rw [newRead, Option.map_some, Option.map_some]
    exact congrArg some ((saved_read before sub oldActive oldRead).symm.trans
      ((change.saved_values sub oldActive newActive).trans (saved_read after sub newActive newRead)))

theorem compileAt_accepted_eq (change : System.CoverChange before after) (sub : CubeSub d e) :
    (old.compileAt sub).isSome = (new.compileAt sub).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [before.compile_iff sub, after.compile_iff sub]
  have cover : Extent.formula old.face = Extent.formula new.face := change.sections.sameCover
  rw [cover]

/-- At any signed probe in a pulled cover, both local computations
reach principal atoms in the same actual fibre. -/
theorem normalized_pull (change : System.CoverChange before after)
    (sub : CubeSub d e) (probe : CubeSub e f) {code : family.Code f}
    (checked : old.inferAt (sub.thenDo probe) = some code) :
    ∃ other, new.inferAt (sub.thenDo probe) = some other ∧
      family.codes.denote code = family.codes.denote other ∧
      old.normalizeAt (sub.thenDo probe) = some (.given code) ∧
      new.normalizeAt (sub.thenDo probe) = some (.given other) := by
  have exactRead := change.inferAt_eq (sub.thenDo probe)
  rw [checked, Option.map_some] at exactRead
  obtain ⟨other, ready, same⟩ := Option.map_eq_some_iff.mp exactRead.symm
  exact ⟨other, ready, same.symm, (System.normalize_exact checked).1, (System.normalize_exact ready).1⟩

end System.CoverChange

def Branch.pullWritten (branch : Branch family d) (sub : CubeSub d e) : Branch family e :=
  ⟨branch.guard.subst sub, branch.body.reindex sub⟩

def System.pullWritten (system : System family d) (sub : CubeSub d e) : System family e :=
  ⟨family.context.rename system.base sub, system.branches.map (·.pullWritten sub)⟩

private theorem Branch.pullWritten_active (branch : Branch family d) (sub : CubeSub d e) (probe : CubeSub e f) :
    (Extent.formula (branch.pullWritten sub).guard).holds probe ↔
      (Extent.formula branch.guard).holds (sub.thenDo probe) := by
  change (Extent.formula (branch.guard.subst sub)).holds probe ↔ _
  rw [← Extent.formula_pull]

private theorem Branch.pullWritten_read (branch : Branch family d) (sub : CubeSub d e) (probe : CubeSub e f)
    {code : family.Code f} (ready : RecursiveMasks.inferAt branch.body (sub.thenDo probe) = some code) :
    ∃ pulled, RecursiveMasks.inferAt (branch.pullWritten sub).body probe = some pulled ∧
      family.codes.denote pulled = family.codes.denote code := by
  have comparison := RecursiveMasks.inferAt_after_reindex branch.body sub probe
  rw [ready, Option.map_some] at comparison
  exact Option.map_eq_some_iff.mp comparison

theorem System.pullWritten_cover (system : System family d) (sub : CubeSub d e) :
    Extent.formula (system.pullWritten sub).face = (Extent.formula system.face).pull sub := by
  apply Extent.ext_holds
  intro f probe
  change (Extent.formula (system.pullWritten sub).face).holds probe ↔
    (Extent.formula system.face).holds (sub.thenDo probe)
  rw [(system.pullWritten sub).face_active probe, system.face_active (sub.thenDo probe)]
  constructor
  · rintro ⟨branch, listed, active⟩
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp listed
    exact ⟨original, present, (original.pullWritten_active sub probe).mp active⟩
  · rintro ⟨branch, listed, active⟩
    exact ⟨branch.pullWritten sub, List.mem_map.mpr ⟨branch, listed, rfl⟩,
      (branch.pullWritten_active sub probe).mpr active⟩

theorem System.Valid.pullWritten {system : System family d} (valid : system.Valid) (sub : CubeSub d e) :
    (system.pullWritten sub).Valid := by
  constructor
  · intro branch listed f probe active
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp listed
    have onOld := (old.pullWritten_active sub probe).mp active
    obtain ⟨code, ready, atBase⟩ := valid.over old present (sub.thenDo probe) onOld
    obtain ⟨pulled, checked, same⟩ := old.pullWritten_read sub probe ready
    refine ⟨pulled, checked, ?_⟩
    change family.type.family.projection.apply (family.codes.denote pulled) =
      family.context.family.restrict (family.context.denote (family.context.rename system.base sub)) probe
    rw [same, atBase, family.context.rename_denote, family.context.family.compose]
  · intro left leftIn right rightIn f probe leftActive rightActive
    obtain ⟨oldLeft, inOldLeft, rfl⟩ := List.mem_map.mp leftIn
    obtain ⟨oldRight, inOldRight, rfl⟩ := List.mem_map.mp rightIn
    have first := (oldLeft.pullWritten_active sub probe).mp leftActive
    have next := (oldRight.pullWritten_active sub probe).mp rightActive
    obtain ⟨l, r, readLeft, readRight, equal⟩ :=
      valid.overlap oldLeft inOldLeft oldRight inOldRight (sub.thenDo probe) first next
    obtain ⟨l', lReady, lEqual⟩ := oldLeft.pullWritten_read sub probe readLeft
    obtain ⟨r', rReady, rEqual⟩ := oldRight.pullWritten_read sub probe readRight
    exact ⟨l', r', lReady, rReady, lEqual.trans (equal.trans rEqual.symm)⟩

/-- Reindexing the written branch syntax and independently checking it
assembles exactly the signed pull of the original checked section. -/
theorem System.pullWritten_saved (system : System family d) (valid : system.Valid) (sub : CubeSub d e) :
    HEq ((system.pullWritten sub).saved (valid.pullWritten sub)) ((system.saved valid).pull sub) := by
  apply Partial.values_heq (system.pullWritten_cover sub)
  intro f probe writtenActive originalActive
  obtain ⟨branch, listed, active⟩ := (system.face_active (sub.thenDo probe)).mp originalActive
  obtain ⟨code, ready, _⟩ := valid.over branch listed (sub.thenDo probe) active
  obtain ⟨pulled, checked, same⟩ := branch.pullWritten_read sub probe ready
  have pulledListed : branch.pullWritten sub ∈ (system.pullWritten sub).branches :=
    List.mem_map.mpr ⟨branch, listed, rfl⟩
  have pulledActive := (branch.pullWritten_active sub probe).mpr active
  exact (System.saved_on_branch (valid.pullWritten sub) probe writtenActive pulledListed pulledActive checked).trans
    (same.trans (System.saved_on_branch valid (sub.thenDo probe) originalActive listed active ready).symm)

/-- A cover change remains a cover change after independently
restricting and checking the two written presentations. -/
theorem System.CoverChange.pullWritten {old new : System family d} {before : old.Valid} {after : new.Valid}
    (comparison : System.CoverChange before after) (sub : CubeSub d e) :
    System.CoverChange (before.pullWritten sub) (after.pullWritten sub) := by
  apply System.CoverChange.of_overlap
  · change family.context.denote (family.context.rename old.base sub) =
      family.context.denote (family.context.rename new.base sub)
    rw [family.context.rename_denote, family.context.rename_denote, comparison.base]
  · rw [old.pullWritten_cover sub, new.pullWritten_cover sub]
    exact congrArg (fun face => face.pull sub) comparison.sections.sameCover
  · intro f probe left leftListed right rightListed leftActive rightActive
    obtain ⟨oldLeft, inOldLeft, rfl⟩ := List.mem_map.mp leftListed
    obtain ⟨oldRight, inOldRight, rfl⟩ := List.mem_map.mp rightListed
    have first := (oldLeft.pullWritten_active sub probe).mp leftActive
    have next := (oldRight.pullWritten_active sub probe).mp rightActive
    obtain ⟨l, readLeft, _⟩ := before.over oldLeft inOldLeft (sub.thenDo probe) first
    obtain ⟨r, readRight, _⟩ := after.over oldRight inOldRight (sub.thenDo probe) next
    have lIndex := List.get_of_mem inOldLeft
    have rIndex := List.get_of_mem inOldRight
    obtain ⟨i, rfl⟩ := lIndex
    obtain ⟨j, rfl⟩ := rIndex
    have same := comparison.sections.overlap (sub.thenDo probe) i j first next
    have readEq := (Branch.checkedSection_read before (List.get_mem ..) _ first readLeft).symm.trans
      (same.trans (Branch.checkedSection_read after (List.get_mem ..) _ next readRight))
    obtain ⟨l', lReady, lEqual⟩ := (old.branches.get i).pullWritten_read sub probe readLeft
    obtain ⟨r', rReady, rEqual⟩ := (new.branches.get j).pullWritten_read sub probe readRight
    exact ⟨l', r', lReady, rReady, lEqual.trans (readEq.trans rEqual.symm)⟩

end NatCubical.Glue.Sections.ComposedKanInference.LocalSystems
