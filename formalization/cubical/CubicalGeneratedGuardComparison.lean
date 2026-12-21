import CubicalGeneratedGuards
import CubicalFiniteCubeEnumeration

namespace NatCubical.Glue.Sections.GeneratedGuard

open BoundSides (CubeSub Dimension)

def includedIn (source target : GeneratedGuard d) : Prop :=
  ∀ {e} (sub : CubeSub d e), source.extent.holds sub → target.extent.holds sub

private def boundedInclusion (source target : GeneratedGuard d) : Bool :=
  FiniteCubeEnumeration.allCubeMaps d target.distinctionBound fun sub =>
    !source.check sub || target.check sub

private theorem boundedInclusion_iff (source target : GeneratedGuard d) :
    boundedInclusion source target = true ↔ includedIn source target := by
  rw [includedIn, inclusion_iff_bounded]
  unfold boundedInclusion
  rw [FiniteCubeEnumeration.allCubeMaps_iff]
  constructor
  · intro all sub active
    obtain ⟨representative, member, same⟩ := FiniteCubeEnumeration.cubeMaps_complete sub
    have tested := all representative member
    rw [check_congruent source same, check_congruent target same,
      (source.check_iff sub).mpr active] at tested
    exact (target.check_iff sub).mp tested
  · intro included sub _
    cases test : source.check sub with
    | false => rfl
    | true => exact (target.check_iff sub).mpr (included sub ((source.check_iff sub).mp test))

private def emptyAtVertices (guard : GeneratedGuard d) : Bool :=
  FiniteCubeEnumeration.allCubeMaps d 0 fun sub => !guard.check sub

private theorem emptyAtVertices_sound (guard : GeneratedGuard d) (empty : emptyAtVertices guard = true)
    (sub : CubeSub d e) : ¬guard.extent.holds sub := by
  intro active
  let atZero : CubeSub e 0 := fun _ => .bottom
  have witness := guard.check_stable ((guard.check_iff sub).mpr active) atZero
  obtain ⟨representative, member, same⟩ := FiniteCubeEnumeration.cubeMaps_complete (sub.thenDo atZero)
  have all := (FiniteCubeEnumeration.allCubeMaps_iff ..).mp empty
  have absent := all representative member
  rw [guard.check_congruent same, witness] at absent
  exact Bool.noConfusion absent

/-- Skip the full search when the target is generically true or the source
is already empty on every vertex. Otherwise use the counterexample bound. -/
def checkInclusion (source target : GeneratedGuard d) : Bool :=
  target.check CubeSub.identity || emptyAtVertices source || boundedInclusion source target

theorem checkInclusion_iff (source target : GeneratedGuard d) :
    checkInclusion source target = true ↔ includedIn source target := by
  simp only [checkInclusion, Bool.or_eq_true, boundedInclusion_iff]
  constructor
  · rintro ((full | empty) | bounded) e sub active
    · have found := target.extent.stable ((target.check_iff _).mp full) sub
      rw [cube_left_identity] at found
      exact found
    · exact (emptyAtVertices_sound source empty sub active).elim
    · exact bounded sub active
  · exact Or.inr

def checkEquality (first next : GeneratedGuard d) : Bool :=
  if first.distinctionBound ≤ next.distinctionBound then
    checkInclusion next first && checkInclusion first next
  else
    checkInclusion first next && checkInclusion next first

theorem checkEquality_iff (first next : GeneratedGuard d) :
    checkEquality first next = true ↔ first.extent = next.extent := by
  have order : checkEquality first next = true ↔ includedIn first next ∧ includedIn next first := by
    unfold checkEquality
    split
    · simp only [Bool.and_eq_true, checkInclusion_iff, and_comm]
    · simp only [Bool.and_eq_true, checkInclusion_iff]
  rw [order]
  constructor
  · intro ⟨forward, reverse⟩
    exact Extent.ext_holds (fun sub => ⟨forward sub, reverse sub⟩)
  · intro equal
    exact ⟨fun sub active => equal ▸ active, fun sub active => equal.symm ▸ active⟩

def equalUnder (mask : Dimension d) (first next : GeneratedGuard d) : Bool :=
  checkEquality (.meet (.face mask) first) (.meet (.face mask) next)

theorem equalUnder_iff (mask : Dimension d) (first next : GeneratedGuard d) :
    equalUnder mask first next = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula mask).holds sub →
        (first.extent.holds sub ↔ next.extent.holds sub) := by
  rw [equalUnder, checkEquality_iff]
  constructor
  · intro same e sub active
    have chart := congrArg (fun (face : Extent d) => face.holds sub) same
    exact ⟨fun h => ((iff_of_eq chart).mp ⟨active, h⟩).2,
      fun h => ((iff_of_eq chart).mpr ⟨active, h⟩).2⟩
  · intro same
    apply Extent.ext_holds
    intro e sub
    exact ⟨fun h => ⟨h.1, (same sub h.1).mp h.2⟩,
      fun h => ⟨h.1, (same sub h.1).mpr h.2⟩⟩

section Examples

private def positiveName : Dimension 1 := .literal 0 true
private def negativeName : Dimension 1 := .literal 0 false

-- Checking only endpoint vertices would miss these two distinctions.
#guard !(checkInclusion (.implies negativeName (.face .bottom)) (.face positiveName))
#guard !(checkInclusion (.face .top) (.equal .bottom (.meet positiveName negativeName)))
#guard equalUnder positiveName (.face positiveName) (.face .top)

end Examples

end NatCubical.Glue.Sections.GeneratedGuard
