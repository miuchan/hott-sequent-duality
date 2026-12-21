import CubicalSignatureNativePathInputRule
import CubicalSignatureNativeDependentSortDisplays
import CubicalSignatureNativePointedRoofs
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeClockEndpoints

open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open SignatureNativePathInputRule (clockGuard newestClock)
open SignatureNativeRecursiveLoopCell (guard_iff)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeDependentSortDisplays (identitySort)

universe u

noncomputable section

private abbrev inhabitedSort := identitySort (unitFamily onePoint.{u+1})

/-- The actual clock face holds exactly on either whole constant signed name. -/
theorem clockGuard_iff {d : Nat} (time : (representable 1).At d) :
    clockGuard.{u}.Holds ⟨time⟩ ↔ ∃ side, time = endPosition side :=
  guard_iff (X := inhabitedSort.{u}) (⟨PUnit.unit, PUnit.unit⟩, time)

theorem endPosition_restrict {d e : Nat} (side : Bool) (sub : CubeSub d e) :
    (representable 1).restrict (endPosition side) sub = endPosition side := by
  cases side <;> rfl

/-- At the signed endpoints, a single fixed Boolean evaluation reads the sign. -/
def readSign {d : Nat} : (representable 1).At d → Bool :=
  Quot.lift (fun clock : CubeSub 1 d => (clock 0).erase.eval (fun _ => false))
    (fun _ _ same => same 0 (fun _ => false))

theorem readSign_end {d : Nat} (side : Bool) : readSign (endPosition (e := d) side) = side := by
  cases side <;> rfl

theorem readSign_recovers {d : Nat} (time : (representable 1).At d) (active : clockGuard.{u}.Holds ⟨time⟩) :
    time = endPosition (readSign time) := by
  obtain ⟨side, rfl⟩ := (clockGuard_iff.{u} time).mp active
  rw [readSign_end]

theorem readSign_restrict {d e : Nat} (time : (representable 1).At d) (active : clockGuard.{u}.Holds ⟨time⟩)
    (sub : CubeSub d e) : readSign ((representable 1).restrict time sub) = readSign time := by
  obtain ⟨side, rfl⟩ := (clockGuard_iff.{u} time).mp active
  simp only [endPosition_restrict, readSign_end]

theorem newestClock_close (d : Nat) (side : Bool) :
    (representable 1).restrict (newestClock d) (CubeSub.close side) = endPosition side := by
  cases side <;> rfl

theorem newestClock_lift {d e : Nat} (sub : CubeSub d e) :
    (representable 1).restrict (newestClock d) sub.lift = newestClock e :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeClockEndpoints
