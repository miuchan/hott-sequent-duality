import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections.FinitePartialSystems

open BoundSides (CubeSub)

universe u

structure Presentation (family : Presheaf.{u}) (extent : Extent d) where
  count : Nat
  branch : Fin count → Extent d
  test : {e : Nat} → Fin count → CubeSub d e → Bool
  test_iff : ∀ {e} (index : Fin count) (sub : CubeSub d e),
    test index sub = true ↔ (branch index).holds sub
  part : (index : Fin count) → Partial family (branch index)
  covers : ∀ {e} (sub : CubeSub d e), extent.holds sub ↔ ∃ index, (branch index).holds sub
  agrees : ∀ {e} (sub : CubeSub d e) (first next : Fin count)
    (inFirst : (branch first).holds sub) (inNext : (branch next).holds sub),
    (part first).value sub inFirst = (part next).value sub inNext

variable {family : Presheaf.{u}} {extent oldCover newCover : Extent d}

namespace Presentation

def select (system : Presentation family extent) (sub : CubeSub d e) : Option (Fin system.count) :=
  (List.finRange system.count).find? fun index => system.test index sub

theorem select_iff (system : Presentation family extent) (sub : CubeSub d e) :
    (system.select sub).isSome = true ↔ extent.holds sub := by
  rw [system.covers sub]
  simp only [select, List.find?_isSome, List.mem_finRange, true_and, system.test_iff]

theorem select_sound (system : Presentation family extent) (sub : CubeSub d e) {index : Fin system.count}
    (found : system.select sub = some index) : (system.branch index).holds sub := by
  have checked := List.find?_some (show _ = some index from found)
  exact (system.test_iff index sub).mp checked

def pick (system : Presentation family extent) (sub : CubeSub d e) (active : extent.holds sub) :
    { index : Fin system.count // (system.branch index).holds sub } :=
  let checked := (system.select_iff sub).mpr active
  ⟨(system.select sub).get checked, system.select_sound sub (Option.some_get checked).symm⟩

/-- The finite first-active rule assembles one partial section. Its
naturality uses agreement even if pullback changes the selected branch. -/
def assemble (system : Presentation family extent) : Partial family extent where
  value sub active :=
    let found := system.pick sub active
    (system.part found.val).value sub found.property
  natural sub next active after := by
    let old := system.pick sub active
    let new := system.pick (sub.thenDo next) after
    have stillActive := (system.branch old.val).stable old.property next
    exact ((system.part old.val).natural sub next old.property stillActive).trans
      (system.agrees (sub.thenDo next) old.val new.val stillActive new.property)
  congruent same before after := by
    rename_i e sub next
    let old := system.pick sub before
    let new := system.pick next after
    have stillActive := ((system.branch old.val).congruent same).mp old.property
    exact ((system.part old.val).congruent same old.property stillActive).trans
      (system.agrees next old.val new.val stillActive new.property)

theorem assemble_on (system : Presentation family extent) (sub : CubeSub d e)
    (active : extent.holds sub) (index : Fin system.count) (onBranch : (system.branch index).holds sub) :
    system.assemble.value sub active = (system.part index).value sub onBranch :=
  let selected := system.pick sub active
  system.agrees sub selected.val index selected.property onBranch

def pull (system : Presentation family extent) (sub : CubeSub d e) :
    Presentation family (extent.pull sub) where
  count := system.count
  branch index := (system.branch index).pull sub
  test index next := system.test index (sub.thenDo next)
  test_iff index next := system.test_iff index (sub.thenDo next)
  part index := (system.part index).pull sub
  covers next := system.covers (sub.thenDo next)
  agrees next first second inFirst inSecond := system.agrees (sub.thenDo next) first second inFirst inSecond

theorem assemble_pull (system : Presentation family extent) (sub : CubeSub d e) :
    (system.pull sub).assemble = system.assemble.pull sub := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro f probe oldReady newReady
  let selected := system.pick (sub.thenDo probe) newReady
  exact ((system.pull sub).assemble_on probe oldReady selected.val selected.property).trans
    (system.assemble_on (sub.thenDo probe) newReady selected.val selected.property).symm

end Presentation

/-- Comparison uses the covered generalized cubes and cross-overlap
equalities of actual members. Counts and branch orders may differ. -/
structure Corresponds (old : Presentation family oldCover) (new : Presentation family newCover) : Prop where
  sameCover : oldCover = newCover
  overlap : ∀ {e} (sub : CubeSub d e) (left : Fin old.count) (right : Fin new.count)
    (onLeft : (old.branch left).holds sub) (onRight : (new.branch right).holds sub),
    (old.part left).value sub onLeft = (new.part right).value sub onRight

namespace Corresponds

variable {old : Presentation family oldCover} {new : Presentation family newCover}

theorem of_matches
    (coversOld : ∀ {e} (sub : CubeSub d e), oldCover.holds sub → newCover.holds sub)
    (readMatch : ∀ {e} (sub : CubeSub d e) (right : Fin new.count) (onRight : (new.branch right).holds sub),
      ∃ left : Fin old.count, ∃ onLeft : (old.branch left).holds sub,
        (old.part left).value sub onLeft = (new.part right).value sub onRight) :
    Corresponds old new := by
  refine ⟨Extent.ext_holds (fun sub => ⟨coversOld sub, ?_⟩), ?_⟩
  · intro active
    obtain ⟨right, onRight⟩ := (new.covers _).mp active
    obtain ⟨left, onLeft, _⟩ := readMatch _ right onRight
    exact (old.covers _).mpr ⟨left, onLeft⟩
  · intro e sub left right onLeft onRight
    obtain ⟨matched, onMatched, value⟩ := readMatch sub right onRight
    exact (old.agrees sub left matched onLeft onMatched).trans value

theorem assembled_values (comparison : Corresponds old new)
    (sub : CubeSub d e) (first : oldCover.holds sub) (next : newCover.holds sub) :
    old.assemble.value sub first = new.assemble.value sub next := by
  let left := old.pick sub first
  let right := new.pick sub next
  exact comparison.overlap sub left.val right.val left.property right.property

theorem assemble_eq (comparison : Corresponds old new) : HEq old.assemble new.assemble :=
  Partial.values_heq comparison.sameCover comparison.assembled_values

theorem pull (comparison : Corresponds old new) (sub : CubeSub d e) :
    Corresponds (old.pull sub) (new.pull sub) where
  sameCover := congrArg (fun cover => cover.pull sub) comparison.sameCover
  overlap next left right first after := comparison.overlap (sub.thenDo next) left right first after

theorem assemble_pull_eq (comparison : Corresponds old new) (sub : CubeSub d e) :
    HEq (old.assemble.pull sub) (new.assemble.pull sub) := by
  rw [← old.assemble_pull sub, ← new.assemble_pull sub]
  exact (comparison.pull sub).assemble_eq

end Corresponds

namespace Examples

open BoundSides (Dimension)

private def positive : Dimension 1 := .literal 0 true
private def negative : Dimension 1 := .literal 0 false
private def boundary : Extent 1 := Extent.formula (.join positive negative)

private def signedLine (region : Extent 1) : Partial (representable 1) region where
  value sub _ := Quot.mk _ sub
  natural _ _ _ _ := rfl
  congruent same _ _ := Quot.sound same

private def describe {n : Nat} (guards : Fin n → Dimension 1)
    (covered : ∀ {e} (sub : CubeSub 1 e), boundary.holds sub ↔
      ∃ index, (Extent.formula (guards index)).holds sub) :
    Presentation (representable 1) boundary where
  count := n
  branch index := Extent.formula (guards index)
  test index sub := ((guards index).subst sub).erase.holds []
  test_iff index sub := (Extent.formula_holds (guards index) sub).symm
  part index := signedLine (Extent.formula (guards index))
  covers := covered
  agrees _ _ _ _ _ := rfl

private def joined : Presentation (representable 1) boundary :=
  describe (n := 1) (fun _ => .join positive negative)
    (fun _ => ⟨fun active => ⟨0, active⟩, fun ⟨_, active⟩ => active⟩)

private def pieces (index : Fin 2) : Dimension 1 :=
  if index = 0 then negative else positive

private def split : Presentation (representable 1) boundary :=
  describe pieces (by
    intro e sub
    unfold boundary
    rw [← Extent.formula_union]
    change ((Extent.formula positive).holds sub ∨ (Extent.formula negative).holds sub) ↔ _
    constructor
    · rintro (inPositive | inNegative)
      · exact ⟨1, inPositive⟩
      · exact ⟨0, inNegative⟩
    · rintro ⟨index, active⟩
      have choice : index = 0 ∨ index = 1 := by omega
      rcases choice with rfl | rfl
      · exact Or.inr active
      · exact Or.inl active)

private def reverse : CubeSub 1 1 := fun index => .literal index false
private def lowerEndpoint : CubeSub 1 0 := fun _ => .bottom

#guard joined.count == 1 && split.count == 2
#guard (split.select lowerEndpoint).map Fin.val == some 0
#guard ((split.pull reverse).select lowerEndpoint).map Fin.val == some 1

/-- Reversing a split two-branch system changes the selected witness
while remaining equal to a single joined presentation of the line. -/
theorem split_reversal :
    HEq (joined.assemble.pull reverse) (split.assemble.pull reverse) :=
  (show Corresponds joined split from ⟨rfl, fun _ _ _ _ _ => rfl⟩).assemble_pull_eq reverse

end Examples
end NatCubical.Glue.Sections.FinitePartialSystems
