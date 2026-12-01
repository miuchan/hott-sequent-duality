import CubicalLocalSystemCoverChange

namespace NatCubical.Glue.Sections.ComposedKanInference.LocalSystems

open BoundSides (CubeSub)

variable {leftFamily rightFamily resultFamily : Family} {d : Nat}

/-- The written branches of a local cut pair two actual operands
only on the intersection of their guards. -/
def Branch.pair (rule : Binary leftFamily rightFamily resultFamily)
    (left : Branch leftFamily d) (right : Branch rightFamily d) : Branch resultFamily d :=
  ⟨.meet left.guard right.guard, .binary rule left.body right.body⟩

def System.binaryCut (rule : Binary leftFamily rightFamily resultFamily)
    (left : System leftFamily d) (right : System rightFamily d)
    (base : resultFamily.context.Code d) : System resultFamily d :=
  ⟨base, left.branches.flatMap fun first => right.branches.map (first.pair rule)⟩

theorem System.binaryCut_member (rule : Binary leftFamily rightFamily resultFamily)
    (left : System leftFamily d) (right : System rightFamily d) (base : resultFamily.context.Code d)
    (branch : Branch resultFamily d) :
    branch ∈ (System.binaryCut rule left right base).branches ↔
      ∃ first ∈ left.branches, ∃ next ∈ right.branches, first.pair rule next = branch := by
  simp only [System.binaryCut, List.mem_flatMap, List.mem_map]

private theorem Branch.pair_active (rule : Binary leftFamily rightFamily resultFamily)
    (first : Branch leftFamily d) (next : Branch rightFamily d) (sub : CubeSub d e) :
    (Extent.formula (first.pair rule next).guard).holds sub ↔
      (Extent.formula first.guard).holds sub ∧ (Extent.formula next.guard).holds sub := by
  change (Extent.formula (.meet first.guard next.guard)).holds sub ↔ _
  rw [← Extent.formula_intersection]

theorem System.binaryCut_face (rule : Binary leftFamily rightFamily resultFamily)
    (left : System leftFamily d) (right : System rightFamily d) (base : resultFamily.context.Code d) :
    Extent.formula (System.binaryCut rule left right base).face =
      (Extent.formula left.face).intersection (Extent.formula right.face) := by
  apply Extent.ext_holds
  intro e sub
  rw [(System.binaryCut rule left right base).face_active sub]
  change (∃ branch ∈ (System.binaryCut rule left right base).branches, (Extent.formula branch.guard).holds sub) ↔
    (Extent.formula left.face).holds sub ∧ (Extent.formula right.face).holds sub
  rw [left.face_active sub, right.face_active sub]
  constructor
  · rintro ⟨branch, present, active⟩
    obtain ⟨first, listed, next, available, rfl⟩ := (System.binaryCut_member rule left right base branch).mp present
    have onBoth := (Branch.pair_active rule first next sub).mp active
    exact ⟨⟨first, listed, onBoth.1⟩, ⟨next, available, onBoth.2⟩⟩
  · rintro ⟨⟨first, listed, onFirst⟩, ⟨next, available, onNext⟩⟩
    exact ⟨first.pair rule next, (System.binaryCut_member rule left right base _).mpr ⟨first, listed, next, available, rfl⟩,
      (Branch.pair_active rule first next sub).mpr ⟨onFirst, onNext⟩⟩

/-- The relational premise and the target index are checked on the
actual observations, independently of the choice of written branch. -/
structure BinaryCutValid (rule : Binary leftFamily rightFamily resultFamily)
    {left : System leftFamily d} {right : System rightFamily d}
    (leftValid : left.Valid) (rightValid : right.Valid) (base : resultFamily.context.Code d) : Prop where
  ready : ∀ {e} (sub : CubeSub d e)
    (inLeft : (Extent.formula left.face).holds sub) (inRight : (Extent.formula right.face).holds sub),
    rule.valid ((left.saved leftValid).value sub inLeft) ((right.saved rightValid).value sub inRight)
  over : ∀ {e} (sub : CubeSub d e)
    (inLeft : (Extent.formula left.face).holds sub) (inRight : (Extent.formula right.face).holds sub),
    resultFamily.type.family.projection.apply
        (rule.evaluate ((left.saved leftValid).value sub inLeft) ((right.saved rightValid).value sub inRight)
          (ready sub inLeft inRight)) =
      resultFamily.context.family.restrict (resultFamily.context.denote base) sub

namespace BinaryCutValid

variable {rule : Binary leftFamily rightFamily resultFamily}
variable {left : System leftFamily d} {right : System rightFamily d} {base : resultFamily.context.Code d}
variable {leftValid : left.Valid} {rightValid : right.Valid}

def value (cut : BinaryCutValid rule leftValid rightValid base) (sub : CubeSub d e)
    (inLeft : (Extent.formula left.face).holds sub) (inRight : (Extent.formula right.face).holds sub) :
    resultFamily.At e :=
  rule.evaluate ((left.saved leftValid).value sub inLeft) ((right.saved rightValid).value sub inRight)
    (cut.ready sub inLeft inRight)

private theorem eval_equal (rule : Binary leftFamily rightFamily resultFamily)
    {first next : leftFamily.At e} {other after : rightFamily.At e}
    (leftEq : first = next) (rightEq : other = after)
    (before : rule.valid first other) (later : rule.valid next after) :
    rule.evaluate first other before = rule.evaluate next after later := by
  subst next
  subst after
  rfl

private theorem branch_code (cut : BinaryCutValid rule leftValid rightValid base) (sub : CubeSub d e)
    {first : Branch leftFamily d} (listed : first ∈ left.branches)
    {next : Branch rightFamily d} (available : next ∈ right.branches)
    (onFirst : (Extent.formula first.guard).holds sub) (onNext : (Extent.formula next.guard).holds sub) :
    ∃ code, RecursiveMasks.inferAt (first.pair rule next).body sub = some code ∧
      resultFamily.codes.denote code =
        cut.value sub ((left.face_active sub).mpr ⟨first, listed, onFirst⟩)
          ((right.face_active sub).mpr ⟨next, available, onNext⟩) := by
  let inLeft := (left.face_active sub).mpr ⟨first, listed, onFirst⟩
  let inRight := (right.face_active sub).mpr ⟨next, available, onNext⟩
  obtain ⟨a, readFirst, _⟩ := leftValid.over first listed sub onFirst
  obtain ⟨b, readNext, _⟩ := rightValid.over next available sub onNext
  have firstExact := System.saved_on_branch leftValid sub inLeft listed onFirst readFirst
  have nextExact := System.saved_on_branch rightValid sub inRight available onNext readNext
  have ready : rule.valid (leftFamily.codes.denote a) (rightFamily.codes.denote b) := by
    rw [← firstExact, ← nextExact]
    exact cut.ready sub inLeft inRight
  let code := rule.code a b ready
  refine ⟨code, ?_, (rule.sound a b ready).trans ?_⟩
  · have checked := (rule.check_iff a b).mpr ready
    change (Term.binary rule (RecursiveMasks.lower first.body sub) (RecursiveMasks.lower next.body sub)).inferCode = some code
    change (RecursiveMasks.lower first.body sub).inferCode = some a at readFirst
    change (RecursiveMasks.lower next.body sub).inferCode = some b at readNext
    simp [Term.inferCode, readFirst, readNext, checked, code]
  · exact eval_equal rule firstExact.symm nextExact.symm ready (cut.ready sub inLeft inRight)

theorem valid (cut : BinaryCutValid rule leftValid rightValid base) :
    (System.binaryCut rule left right base).Valid := by
  constructor
  · intro branch listed e sub active
    obtain ⟨first, present, next, available, rfl⟩ := (System.binaryCut_member rule left right base branch).mp listed
    have support := (Branch.pair_active rule first next sub).mp active
    obtain ⟨code, ready, same⟩ := cut.branch_code sub present available support.1 support.2
    exact ⟨code, ready, (congrArg resultFamily.type.family.projection.apply same).trans (cut.over sub _ _)⟩
  · intro before beforeListed after afterListed e sub beforeActive afterActive
    obtain ⟨l, lIn, r, rIn, rfl⟩ := (System.binaryCut_member rule left right base before).mp beforeListed
    obtain ⟨l', l'In, r', r'In, rfl⟩ := (System.binaryCut_member rule left right base after).mp afterListed
    have beforeOn := (Branch.pair_active rule l r sub).mp beforeActive
    have afterOn := (Branch.pair_active rule l' r' sub).mp afterActive
    obtain ⟨a, readA, exactA⟩ := cut.branch_code sub lIn rIn beforeOn.1 beforeOn.2
    obtain ⟨b, readB, exactB⟩ := cut.branch_code sub l'In r'In afterOn.1 afterOn.2
    exact ⟨a, b, readA, readB, exactA.trans exactB.symm⟩

theorem saved (cut : BinaryCutValid rule leftValid rightValid base) (sub : CubeSub d e)
    (inLeft : (Extent.formula left.face).holds sub) (inRight : (Extent.formula right.face).holds sub)
    (active : (Extent.formula (System.binaryCut rule left right base).face).holds sub) :
    ((System.binaryCut rule left right base).saved cut.valid).value sub active =
      cut.value sub inLeft inRight := by
  obtain ⟨first, listed, onFirst⟩ := (left.face_active sub).mp inLeft
  obtain ⟨next, available, onNext⟩ := (right.face_active sub).mp inRight
  have member := (System.binaryCut_member rule left right base _).mpr ⟨first, listed, next, available, rfl⟩
  have supported := (Branch.pair_active rule first next sub).mpr ⟨onFirst, onNext⟩
  obtain ⟨code, ready, same⟩ := cut.branch_code sub listed available onFirst onNext
  exact (System.saved_on_branch cut.valid sub active member supported ready).trans same

variable {newLeft : System leftFamily d} {newRight : System rightFamily d}
variable {leftNew : newLeft.Valid} {rightNew : newRight.Valid}

private theorem transport_ready (cut : BinaryCutValid rule leftValid rightValid base)
    (leftChange : System.CoverChange leftValid leftNew) (rightChange : System.CoverChange rightValid rightNew)
    (sub : CubeSub d e) (inLeft : (Extent.formula left.face).holds sub)
    (inRight : (Extent.formula right.face).holds sub)
    (newOnLeft : (Extent.formula newLeft.face).holds sub) (newOnRight : (Extent.formula newRight.face).holds sub) :
    rule.valid ((newLeft.saved leftNew).value sub newOnLeft) ((newRight.saved rightNew).value sub newOnRight) := by
  rw [← leftChange.saved_values sub inLeft newOnLeft, ← rightChange.saved_values sub inRight newOnRight]
  exact cut.ready sub inLeft inRight

theorem transport (cut : BinaryCutValid rule leftValid rightValid base)
    (leftChange : System.CoverChange leftValid leftNew) (rightChange : System.CoverChange rightValid rightNew) :
    BinaryCutValid rule leftNew rightNew base where
  ready sub first next :=
    let inLeft := leftChange.sections.sameCover.symm ▸ first
    let inRight := rightChange.sections.sameCover.symm ▸ next
    cut.transport_ready leftChange rightChange sub inLeft inRight first next
  over sub first next := by
    let inLeft := leftChange.sections.sameCover.symm ▸ first
    let inRight := rightChange.sections.sameCover.symm ▸ next
    have equal := eval_equal rule (leftChange.saved_values sub inLeft first)
      (rightChange.saved_values sub inRight next) (cut.ready sub inLeft inRight)
      (cut.transport_ready leftChange rightChange sub inLeft inRight first next)
    exact (congrArg resultFamily.type.family.projection.apply equal).symm.trans (cut.over sub inLeft inRight)

/-- The heterogeneous binary cut respects independent splitting,
merging, or reordering of its two checked input covers. -/
theorem coverChange (cut : BinaryCutValid rule leftValid rightValid base)
    (leftChange : System.CoverChange leftValid leftNew) (rightChange : System.CoverChange rightValid rightNew) :
    System.CoverChange cut.valid (cut.transport leftChange rightChange).valid := by
  refine System.CoverChange.of_overlap
    (old := System.binaryCut rule left right base) (new := System.binaryCut rule newLeft newRight base) rfl ?_ ?_
  · rw [System.binaryCut_face, System.binaryCut_face]
    have leftCover : Extent.formula left.face = Extent.formula newLeft.face := leftChange.sections.sameCover
    have rightCover : Extent.formula right.face = Extent.formula newRight.face := rightChange.sections.sameCover
    rw [leftCover, rightCover]
  · intro e sub oldBranch oldListed newBranch newListed oldActive newActive
    obtain ⟨l, lIn, r, rIn, rfl⟩ := (System.binaryCut_member rule left right base oldBranch).mp oldListed
    obtain ⟨l', l'In, r', r'In, rfl⟩ := (System.binaryCut_member rule newLeft newRight base newBranch).mp newListed
    have oldOn := (Branch.pair_active rule l r sub).mp oldActive
    have newOn := (Branch.pair_active rule l' r' sub).mp newActive
    obtain ⟨a, readA, sameA⟩ := cut.branch_code sub lIn rIn oldOn.1 oldOn.2
    let next := cut.transport leftChange rightChange
    obtain ⟨b, readB, sameB⟩ := next.branch_code sub l'In r'In newOn.1 newOn.2
    have oldL := (left.face_active sub).mpr ⟨l, lIn, oldOn.1⟩
    have oldR := (right.face_active sub).mpr ⟨r, rIn, oldOn.2⟩
    have newL := (newLeft.face_active sub).mpr ⟨l', l'In, newOn.1⟩
    have newR := (newRight.face_active sub).mpr ⟨r', r'In, newOn.2⟩
    have equal := eval_equal rule (leftChange.saved_values sub oldL newL)
      (rightChange.saved_values sub oldR newR) (cut.ready sub oldL oldR) (next.ready sub newL newR)
    exact ⟨a, b, readA, readB, sameA.trans (equal.trans sameB.symm)⟩

end BinaryCutValid

namespace BinaryCutExample

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numerals := discreteFamily Nat

private def flagBranches : System flags 1 :=
  ⟨(), [⟨.literal 0 true, .given true⟩, ⟨.literal 0 false, .given false⟩]⟩

private def numeralBranches : System numerals 1 :=
  ⟨(), [⟨.top, .given 4⟩]⟩

private def changeAmount (flag : Bool) (n : Nat) : Nat := if flag then n + 1 else n - 1

private def guarded : Binary flags numerals numerals where
  valid flag amount := (if flag.2 then 4 else 1) ≤ (amount.2 : Nat)
  check flag amount := decide ((if flag then 4 else 1) ≤ (amount : Nat))
  check_iff _ _ := decide_eq_true_iff
  evaluate flag amount _ := ⟨(), changeAmount flag.2 amount.2⟩
  code flag amount _ := changeAmount flag amount
  sound _ _ _ := rfl
  valid_restrict ready _ := ready
  natural _ _ := rfl

private theorem flagValid : flagBranches.Valid := (flagBranches.check_iff).mp (by rfl)
private theorem numeralValid : numeralBranches.Valid := (numeralBranches.check_iff).mp (by rfl)

private theorem guardedCut : BinaryCutValid guarded flagValid numeralValid () where
  ready sub inFirst inNext := by
    have read := System.saved_on_branch numeralValid sub inNext
      (branch := ⟨.top, .given 4⟩) (by simp [numeralBranches]) (by rfl) rfl
    change (if ((flagBranches.saved flagValid).value sub inFirst).2 then 4 else 1) ≤
      (((numeralBranches.saved numeralValid).value sub inNext).2 : Nat)
    rw [read]
    change (if ((flagBranches.saved flagValid).value sub inFirst).2 then 4 else 1) ≤ (4 : Nat)
    cases ((flagBranches.saved flagValid).value sub inFirst).2 <;> decide
  over _ _ _ := rfl

private def combined : System numerals 1 :=
  System.binaryCut guarded flagBranches numeralBranches ()

private def lowerEndpoint : CubeSub 1 0 := fun _ => .bottom
private def upperEndpoint : CubeSub 1 0 := fun _ => .top

theorem combined_checked : combined.check = true := combined.check_iff.mpr guardedCut.valid

#guard combined.inferAt lowerEndpoint == some 3
#guard combined.inferAt upperEndpoint == some 5
#guard (combined.inferAt CubeSub.identity).isNone

end BinaryCutExample
end NatCubical.Glue.Sections.ComposedKanInference.LocalSystems
