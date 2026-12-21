import CubicalRecursiveCircleTypedCongruence

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile)
open SimpleFunctions (ReductionPath)

def RawNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ RawContextStep chart term next

private def RawRowsNormal (chart : Profile d) (rows : Rows d) : Prop :=
  ∀ next, ¬ RawRowStep chart rows next

mutual
  theorem RawSync.eq_of_rawNormal {chart : Profile d} {left right : Expr d} (move : RawSync chart left right) :
      RawNormal chart left → left = right :=
    match move with
    | .keep _ => fun _ => rfl
    | .contract move => fun normal => (normal _ move).elim
    | .hcomp cap rows => fun normal => by
      have caps := cap.eq_of_rawNormal (fun _ step => normal _ (.cap step))
      have sides := rows.eq_of_rawNormal (fun _ step => normal _ (.rows step))
      cases caps
      cases sides
      rfl
  termination_by structural move

  private theorem RawRowsSync.eq_of_rawNormal {chart : Profile d} {left right : Rows d}
      (move : RawRowsSync chart left right) : RawRowsNormal chart left → left = right :=
    match move with
    | .empty => fun _ => rfl
    | .cons face line rest => fun normal => by
      have lines := line.eq_of_rawNormal (fun _ step => normal _ (.line face step))
      have tails := rest.eq_of_rawNormal (fun _ step => normal _ (.tail face step))
      cases lines
      cases tails
      rfl
  termination_by structural move
end

private theorem singletonRows_frozen {chart face : Profile d} {line : Expr (d+1)}
    (frozen : RawNormal (liftProfile (chart ++ face)) line) : RawRowsNormal chart (.cons face line .empty) := by
  intro _ move
  cases move with
  | line _ move => exact frozen _ move
  | tail _ move => exact nomatch move

private theorem keepsRows (chart : Profile d) (rows : Rows d) : RawRowsSync chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail => .cons face (.keep line) (keepsRows chart tail)
termination_by structural rows

theorem dormant_frozen_rawSync_iff {chart face : Profile d} {cap result : Expr d} {line : Expr (d+1)}
    (dormant : ¬ Covers chart face) (frozen : RawNormal (liftProfile (chart ++ face)) line) :
    RawSync chart (.hcomp cap (.cons face line .empty)) result ↔
      ∃ nextCap, RawSync chart cap nextCap ∧ result = .hcomp nextCap (.cons face line .empty) := by
  constructor
  · intro move
    cases move with
    | keep => exact ⟨cap, .keep cap, rfl⟩
    | contract raw =>
      cases raw with
      | full member active =>
        simp only [Rows.entries, List.mem_singleton] at member
        obtain rfl := member
        exact (dormant active).elim
      | cap move => exact ⟨_, .contract move, rfl⟩
      | rows move => exact ((singletonRows_frozen frozen) _ move).elim
    | hcomp capMove rows =>
      have equal := rows.eq_of_rawNormal (singletonRows_frozen frozen)
      cases equal
      exact ⟨_, capMove, rfl⟩
  · rintro ⟨nextCap, move, rfl⟩
    exact .hcomp move (keepsRows _ _)

/-- In a dormant singleton box with a frozen open line, a simultaneous
    step is precisely a cap edit that preserves the unchanged lower
    equation on the line's own guard. No rooted conversion test is used. -/
theorem dormant_frozen_typedSync_iff {chart face : Profile d} {cap result : Expr d} {line : Expr (d+1)}
    (valid : SystemTyped (.hcomp cap (.cons face line .empty)))
    (dormant : ¬ Covers chart face) (frozen : RawNormal (liftProfile (chart ++ face)) line) :
    TypedEdit .synchronous chart (.hcomp cap (.cons face line .empty)) result ↔
      ∃ nextCap, TypedEdit .synchronous chart cap nextCap ∧
        SystemEq face nextCap (line.endpoint false) ∧ result = .hcomp nextCap (.cons face line .empty) := by
  have first := (systemTyped_hcomp_iff cap (.cons face line .empty)).mp valid
  constructor
  · intro step
    obtain ⟨nextCap, moved, rfl⟩ := (dormant_frozen_rawSync_iff dormant frozen).mp step.1.1
    have next := (systemTyped_hcomp_iff nextCap (.cons face line .empty)).mp step.2.2
    have diff : cap ≠ nextCap := by
      intro equal
      cases equal
      exact step.1.2 rfl
    exact ⟨nextCap, ⟨⟨moved, diff⟩, first.1.1, next.1.1⟩, (next.1.2 (face, line) List.mem_cons_self).2, rfl⟩
  · rintro ⟨nextCap, move, lower, rfl⟩
    have after : SystemTyped (.hcomp nextCap (.cons face line .empty)) := by
      apply (systemTyped_hcomp_iff _ _).mpr
      refine ⟨⟨move.2.2, ?_⟩, first.2⟩
      intro row member
      have validLine := (first.1.2 row member).1
      simp only [Rows.entries, List.mem_singleton] at member
      subst row
      exact ⟨validLine, lower⟩
    exact ⟨⟨(dormant_frozen_rawSync_iff dormant frozen).mpr ⟨nextCap, move.1.1, rfl⟩,
      fun equal => move.1.2 (Expr.hcomp.inj equal).1⟩, valid, after⟩

/-- Along every admitted finite path the frozen line remains literally
    unchanged, and the final cap still obeys its original lower equation. -/
theorem dormant_frozen_typedSync_path {chart face : Profile d} {cap result : Expr d} {line : Expr (d+1)}
    (valid : SystemTyped (.hcomp cap (.cons face line .empty)))
    (dormant : ¬ Covers chart face) (frozen : RawNormal (liftProfile (chart ++ face)) line)
    (path : TypedEditPath .synchronous chart (.hcomp cap (.cons face line .empty)) result) :
    ∃ nextCap, TypedEditPath .synchronous chart cap nextCap ∧
      SystemEq face nextCap (line.endpoint false) ∧ result = .hcomp nextCap (.cons face line .empty) := by
  have walks {first last : Expr d} (path : TypedEditPath .synchronous chart first last) :
      ∀ firstCap, first = .hcomp firstCap (.cons face line .empty) → SystemTyped first →
        ∃ nextCap, TypedEditPath .synchronous chart firstCap nextCap ∧
          SystemEq face nextCap (line.endpoint false) ∧ last = .hcomp nextCap (.cons face line .empty) := by
    induction path with
    | refl term =>
      intro firstCap shape typed
      subst term
      have lower := ((systemTyped_hcomp_iff _ _).mp typed).1.2 (face, line) List.mem_cons_self |>.2
      exact ⟨firstCap, .refl firstCap, lower, rfl⟩
    | more step _ ih =>
      intro firstCap shape typed
      cases shape
      obtain ⟨middleCap, capMove, _, after⟩ := (dormant_frozen_typedSync_iff typed dormant frozen).mp step
      obtain ⟨nextCap, capPath, lower, result⟩ := ih middleCap after step.2.2
      exact ⟨nextCap, .more capMove capPath, lower, result⟩
  exact walks path cap rfl valid

/-- Explore the finite reduction tree. Each child strictly decreases
    the existing syntax weight, and no branch is selected preferentially. -/
def synchronousNormalForms (chart : Profile d) (term : Expr d) : List (Expr d) :=
  let choices := typedEditCandidates .synchronous chart term
  if choices.isEmpty then [term]
  else choices.attach.flatMap (fun next => synchronousNormalForms chart next.val)
termination_by term.contextWeight
decreasing_by
  exact ((mem_typedEditCandidates_iff .synchronous chart term next.val).mp next.property).decreases

private theorem synchronousPath_cases {chart : Profile d} {term result : Expr d}
    (path : TypedEditPath .synchronous chart term result) :
    term = result ∨ ∃ next, TypedEdit .synchronous chart term next ∧
      TypedEditPath .synchronous chart next result := by
  cases path with
  | refl => exact .inl rfl
  | more move remaining => exact .inr ⟨_, move, remaining⟩

theorem mem_synchronousNormalForms_iff (chart : Profile d) (term result : Expr d) :
    result ∈ synchronousNormalForms chart term ↔
      TypedEditPath .synchronous chart term result ∧ TypedEditNormal .synchronous chart result := by
  rw [synchronousNormalForms.eq_def]
  dsimp only
  cases noCandidates : (typedEditCandidates .synchronous chart term).isEmpty with
  | true =>
    have noMoves : TypedEditNormal .synchronous chart term := by
      intro next move
      have member := (mem_typedEditCandidates_iff .synchronous chart term next).mpr move
      rw [List.isEmpty_iff.mp noCandidates] at member
      exact nomatch member
    simp only [ite_true, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.refl _, noMoves⟩
    · rintro ⟨path, _⟩
      exact (path.eq_of_normal noMoves).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.mem_flatMap]
    constructor
    · rintro ⟨next, _, reached⟩
      have move := (mem_typedEditCandidates_iff .synchronous chart term next.val).mp next.property
      obtain ⟨path, normal⟩ := (mem_synchronousNormalForms_iff chart next.val result).mp reached
      exact ⟨.more move path, normal⟩
    · rintro ⟨path, normal⟩
      rcases synchronousPath_cases path with same | ⟨next, move, remaining⟩
      · subst result
        obtain ⟨next, member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp noCandidates
        exact (normal next ((mem_typedEditCandidates_iff _ _ _ _).mp member)).elim
      · have member := (mem_typedEditCandidates_iff _ _ _ _).mpr move
        exact ⟨⟨next, member⟩, List.mem_attach _ _,
          (mem_synchronousNormalForms_iff chart next result).mpr ⟨remaining, normal⟩⟩
termination_by term.contextWeight
decreasing_by
  all_goals exact move.decreases

/-- Decide whether this particular typed input has a unique synchronous
    normal outcome modulo SystemEq. Global confluence is unnecessary. -/
def checkSynchronousAgreement (chart : Profile d) (term : Expr d) : Bool :=
  let results := synchronousNormalForms chart term
  checkSystemTyped term && results.all (fun left => results.all (fun right => checkSystemEq chart left right))

theorem checkSynchronousAgreement_iff (chart : Profile d) (term : Expr d) :
    checkSynchronousAgreement chart term = true ↔
      SystemTyped term ∧ ∀ left right,
        TypedEditPath .synchronous chart term left → TypedEditNormal .synchronous chart left →
        TypedEditPath .synchronous chart term right → TypedEditNormal .synchronous chart right →
        SystemEq chart left right := by
  simp only [checkSynchronousAgreement, Bool.and_eq_true, List.all_eq_true,
    mem_synchronousNormalForms_iff, checkSystemEq_iff, SystemTyped]
  constructor
  · intro checked
    exact ⟨checked.1, fun left right reachedLeft stableLeft reachedRight stableRight =>
      checked.2 left ⟨reachedLeft, stableLeft⟩ right ⟨reachedRight, stableRight⟩⟩
  · intro checked
    exact ⟨checked.1, fun left first right next =>
      checked.2 left right first.1 first.2 next.1 next.2⟩

namespace Examples

private def point (d : Nat) : Expr d := .atom .base
private def activeBox (d : Nat) : Expr d := .hcomp (point d) (.cons [] (point (d+1)) .empty)

private theorem singletonTyped (face : Profile d) {cap : Expr d} {line : Expr (d+1)}
    (capTyped : SystemTyped cap) (lineTyped : SystemTyped line)
    (lowerTyped : SystemTyped (line.endpoint false)) (upperTyped : SystemTyped (line.endpoint true))
    (lower : SystemEq face cap (line.endpoint false)) :
    SystemTyped (.hcomp cap (.cons face line .empty)) := by
  apply (systemTyped_hcomp_iff _ _).mpr
  refine ⟨⟨capTyped, ?_⟩, ?_⟩
  · intro row member
    simp only [Rows.entries, List.mem_singleton] at member
    subst row
    exact ⟨⟨lineTyped, lowerTyped, upperTyped⟩, lower⟩
  · intro left inLeft right inRight
    simp only [Rows.entries, List.mem_singleton] at inLeft inRight
    subst left
    subst right
    exact systemEq_refl _ _ lineTyped

private theorem activeTyped (d : Nat) : SystemTyped (activeBox d) :=
  singletonTyped [] (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem emptyTyped {cap : Expr d} (typed : SystemTyped cap) : SystemTyped (.hcomp cap .empty) :=
  (systemTyped_hcomp_iff _ _).mpr ⟨⟨typed, fun _ impossible => nomatch impossible⟩, fun _ impossible => nomatch impossible⟩

private def chart : Profile 1 := [(0, false)]
private def off : Profile 1 := [(0, true)]
private def free : Expr 1 := .hcomp (activeBox 1) .empty
private def delayedLine : Expr 2 := .hcomp (point 2) (.cons [(0, false)] (point 3) .empty)
private def blocked : Expr 1 := .hcomp (activeBox 1) (.cons off delayedLine .empty)
private def freeDone : Expr 1 := .hcomp (point 1) .empty

private theorem freeTyped : SystemTyped free := emptyTyped (activeTyped 1)
private theorem freeDoneTyped : SystemTyped freeDone := emptyTyped (systemTyped_atom _)

private theorem delayedTyped : SystemTyped delayedLine :=
  singletonTyped [(0, false)] (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem blockedTyped : SystemTyped blocked :=
  singletonTyped off (activeTyped 1) delayedTyped (activeTyped 1) (emptyTyped (systemTyped_atom _))
    (systemEq_refl _ _ (activeTyped 1))

private theorem offConsistent : CCHMGeometry.Consistent (BoundSides.signed off) :=
  (CCHMGeometry.consistentB_iff _).mp rfl

private theorem irrelevantSide {chart face : Profile d} {cap : Expr d} {line : Expr (d+1)}
    (typed : SystemTyped cap) (disjoint : ¬ CCHMGeometry.Consistent (BoundSides.signed (chart ++ face))) :
    SystemEq chart (.hcomp cap .empty) (.hcomp cap (.cons face line .empty)) := by
  refine .hcomp (systemEq_refl chart cap typed) ⟨?_, ?_⟩ ?_
  · intro _ impossible
    exact nomatch impossible
  · intro row member valid
    simp only [Rows.entries, List.mem_singleton] at member
    subst row
    exact (disjoint valid).elim
  · intro _ impossible
    exact nomatch impossible

private theorem freeBlocked_eq : SystemEq chart free blocked :=
  irrelevantSide (activeTyped 1) (fun valid => by
    have accepted := (CCHMGeometry.consistentB_iff _).mpr valid
    change false = true at accepted
    cases accepted)

private def freeLine : Expr 2 := free.reindex CubeSub.weaken
private def blockedLine : Expr 2 := blocked.reindex CubeSub.weaken
private def source : Expr 1 :=
  .hcomp free (.cons chart freeLine (.cons chart blockedLine .empty))

private theorem freeLineTyped : SystemTyped freeLine := systemTyped_reindex free freeTyped CubeSub.weaken
private theorem blockedLineTyped : SystemTyped blockedLine := systemTyped_reindex blocked blockedTyped CubeSub.weaken

private theorem lines_eq : SystemEq (liftProfile (chart ++ chart)) freeLine blockedLine := by
  apply irrelevantSide (activeTyped 2)
  intro consistent
  have accepted := (CCHMGeometry.consistentB_iff _).mpr consistent
  change false = true at accepted
  cases accepted

private theorem sourceTyped : SystemTyped source := by
  apply (systemTyped_hcomp_iff _ _).mpr
  refine ⟨⟨freeTyped, ?_⟩, ?_⟩
  · intro row member
    simp only [Rows.entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨⟨freeLineTyped, freeTyped, freeTyped⟩, systemEq_refl chart free freeTyped⟩
    · exact ⟨⟨blockedLineTyped, blockedTyped, blockedTyped⟩, freeBlocked_eq⟩
  · intro left leftIn right rightIn
    simp only [Rows.entries, List.mem_cons, List.not_mem_nil, or_false] at leftIn rightIn
    rcases leftIn with rfl | rfl <;> rcases rightIn with rfl | rfl
    · exact systemEq_refl _ _ freeLineTyped
    · exact lines_eq
    · exact lines_eq.symm
    · exact systemEq_refl _ _ blockedLineTyped

private theorem fromSingle {chart : Profile d} {left right : Expr d}
    (move : RawContextStep chart left right) (before : SystemTyped left) (after : SystemTyped right) :
    TypedEdit .synchronous chart left right := by
  have smaller := move.decreases
  refine ⟨⟨.contract move, ?_⟩, before, after⟩
  intro equal
  rw [equal] at smaller
  exact Nat.lt_irrefl _ smaller

private theorem rawActive (chart : Profile d) : RawContextStep chart (activeBox d) (point d) :=
  .full (wall := ([], point (d+1))) List.mem_cons_self (BoundSides.covers_empty chart)

private theorem toFree : TypedEditPath .synchronous chart source freeDone :=
  .more (fromSingle (.full (wall := (chart, freeLine)) List.mem_cons_self (fun _ present => present)) sourceTyped freeTyped)
    (.single (fromSingle (.cap (rawActive chart)) freeTyped freeDoneTyped))

private theorem toBlocked : TypedEditPath .synchronous chart source blocked :=
  .single (fromSingle (.full (wall := (chart, blockedLine)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ present => present)) sourceTyped blockedTyped)

private theorem rawNormal_of_empty {chart : Profile d} {term : Expr d}
    (empty : rawContextCandidates chart term = []) : RawNormal chart term := by
  intro next move
  have found := (mem_rawContextCandidates_iff chart term next).mpr move
  rw [empty] at found
  exact nomatch found

private theorem freeDoneNormal : TypedEditNormal .synchronous chart freeDone := by
  intro next move
  have equal := move.1.1.eq_of_rawNormal (rawNormal_of_empty rfl)
  exact move.1.2 equal

private theorem offNotFull : ¬ Covers chart off := by
  intro full
  have test := (BoundSides.coversB_iff chart off).mpr full
  change false = true at test
  cases test

private theorem delayedFrozen : RawNormal (liftProfile (chart ++ off)) delayedLine :=
  rawNormal_of_empty rfl

private theorem blockedNormal : TypedEditNormal .synchronous chart blocked := by
  intro next move
  obtain ⟨nextCap, capMove, lower, _⟩ := (dormant_frozen_typedSync_iff blockedTyped offNotFull delayedFrozen).mp move
  have member := (mem_rawSynchronousCandidates_iff chart (activeBox 1) nextCap).mpr capMove.1.1
  have only : rawSynchronousCandidates chart (activeBox 1) = [activeBox 1, activeBox 1, point 1] := rfl
  rw [only] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact capMove.1.2 rfl
  · exact capMove.1.2 rfl
  · change SystemEq off (.atom .base) (.hcomp (point 1) (.cons [] (point 2) .empty)) at lower
    cases lower with
    | empty impossible => exact impossible offConsistent

private theorem normalResultsDiffer : ¬ SystemEq chart freeDone blocked := by
  intro same
  have consistent : CCHMGeometry.Consistent (BoundSides.signed chart) := (CCHMGeometry.consistentB_iff _).mp rfl
  have compared : SystemEq chart (.hcomp (point 1) .empty) (.hcomp (activeBox 1) (.cons off delayedLine .empty)) := same
  cases compared with
  | empty impossible => exact impossible consistent
  | hcomp caps _ _ =>
    change SystemEq chart (.atom .base) (.hcomp (point 1) (.cons [] (point 2) .empty)) at caps
    cases caps with | empty impossible => exact impossible consistent

/-- Even simultaneous type-preserving reduction has a finite peak with
    two normal outputs that the extensional system comparison separates. -/
theorem parallel_not_confluent_modulo :
    ∃ (chart : Profile 1) (source left right : Expr 1),
      SystemTyped source ∧ TypedEditPath .synchronous chart source left ∧ TypedEditPath .synchronous chart source right ∧
      TypedEditNormal .synchronous chart left ∧ TypedEditNormal .synchronous chart right ∧ ¬ SystemEq chart left right :=
  ⟨chart, source, freeDone, blocked, sourceTyped, toFree, toBlocked, freeDoneNormal, blockedNormal, normalResultsDiffer⟩

#guard checkSystemTyped source
#guard (typedEditCandidates .synchronous chart blocked).isEmpty
#guard (typedEditCandidates .synchronous chart freeDone).isEmpty
#guard !(checkSystemEq chart freeDone blocked)
#guard checkSystemEq chart free blocked
#guard !(rawContextCandidates off (delayedLine.endpoint false)).isEmpty
#guard (rawContextCandidates (liftProfile (chart ++ off)) delayedLine).isEmpty

#guard !(checkSynchronousAgreement chart source)
#guard checkSynchronousAgreement chart free

end Examples

end NatCubical.DependentVectors.RecursiveCircle
