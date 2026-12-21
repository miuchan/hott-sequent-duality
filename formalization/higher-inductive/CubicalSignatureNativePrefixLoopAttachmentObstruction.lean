import CubicalSignatureNativePrefixLoopAttachment
import CubicalPresheafFilling

namespace NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachmentObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopAttachment (Identify attachment projection)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePathInputRule (newestClock)
open SignatureNativeClockEndpoints (readSign readSign_end newestClock_close newestClock_lift)
open RelativeMapHomotopy (endPosition)

noncomputable section

universe u

private def clockEval {d : Nat} (valuation : CCHMGeometry.Literal → Bool) : (representable 1).At d → Bool :=
  Quot.lift (fun tick : CubeSub 1 d => (tick 0).erase.eval valuation) (fun _ _ equal => equal 0 valuation)

private theorem newest_not_end (d : Nat) (side : Bool) : newestClock d ≠ endPosition side := by
  intro impossible
  cases side
  · have seen := congrArg (clockEval (fun _ => true)) impossible
    exact Bool.noConfusion (show true = false from seen)
  · have seen := congrArg (clockEval (fun _ => false)) impossible
    exact Bool.noConfusion (show false = true from seen)

private def interior {d : Nat} (value : Quot (@Identify d)) : Option ((representable 1).At d) :=
  Quot.lift (fun tick => by
    classical
    exact if ∃ side, tick = endPosition side then none else some tick)
    (fun (left right : (representable 1).At d) (equal : Identify left right) => by
      classical
      cases equal with
      | endpoints first next =>
        rw [ite_eq_left (show ∃ side, endPosition first = endPosition side from ⟨first, rfl⟩),
          ite_eq_left (show ∃ side, endPosition next = endPosition side from ⟨next, rfl⟩)]) value

private theorem interior_newest (d : Nat) : interior (Quot.mk _ (newestClock d)) = some (newestClock d) := by
  classical
  change (if ∃ side, newestClock d = endPosition side then none else some (newestClock d)) = _
  rw [ite_eq_right fun ⟨side, equal⟩ => newest_not_end d side equal]

private theorem quotient_newest {d : Nat} {other : (representable 1).At (d+1)}
    (same : Quot.mk (@Identify (d+1)) other = Quot.mk _ (newestClock d)) : other = newestClock d := by
  classical
  have seen := (congrArg interior same).trans (interior_newest d)
  change (if ∃ side, other = endPosition side then none else some other) = _ at seen
  split at seen
  · cases seen
  · exact Option.some.inj seen

abbrev Base := onePoint.{1}

abbrev Circle := attachment Base

def loopCube (d : Nat) : Circle.At (d+1) := (PUnit.unit, Quot.mk _ (newestClock d))

private theorem loop_lift {d e : Nat} (sub : CubeSub d e) : Circle.restrict (loopCube d) sub.lift = loopCube e :=
  Prod.ext rfl (congrArg (Quot.mk _) (newestClock_lift sub))

private theorem loop_lower {e : Nat} (sub : CubeSub 1 e) (active : (Extent.newest 0 true).holds sub) :
    Circle.restrict (loopCube e) (CubeSub.close false) = Circle.restrict (loopCube 0) sub := by
  refine Prod.ext rfl ?_
  change Quot.mk (@Identify e) ((representable 1).restrict (newestClock e) (CubeSub.close false)) =
    Quot.mk _ ((representable 1).restrict (newestClock 0) sub)
  rw [newestClock_close]
  have atUpper : (representable 1).restrict (newestClock 0) sub = endPosition true := by
    apply Quot.sound
    intro coordinate valuation
    have only : coordinate = 0 := Fin.ext (by have bound := coordinate.isLt; omega)
    subst coordinate
    exact Extent.newest_evaluates true sub active valuation
  rw [atUpper]
  exact Quot.sound (Identify.endpoints false true)

/-- The lower edge traverses the loop, and the right edge traverses it
    again. Their intersection agrees only because the clock endpoints
    were identified in the attachment. -/
def horn : Box (projection Base) 1 where
  parameter := PUnit.unit
  extent := Extent.newest 0 true
  cap := loopCube 0
  side := {
    value {e} _ _ := loopCube e
    natural _ next _ _ := loop_lift next
    congruent _ _ _ := rfl }
  capAt := rfl
  sideAt _ _ := rfl
  lower sub active := loop_lower sub active

/-- A square in the raw attachment cannot have both of these sides.
    On each nonconstant side the original clock lift is unique, but the
    lifts would give opposite signs at their common corner. -/
theorem no_square (square : Circle.At 2)
    (lower : Circle.restrict square (CubeSub.close false) = loopCube 0)
    (right : Circle.restrict square (CubeSub.close true : CubeSub 1 0).lift = loopCube 0) : False := by
  rcases square with ⟨parameter, clock⟩
  induction clock using Quot.ind with
  | mk tick =>
    have low : (representable 1).restrict tick (CubeSub.close false) = newestClock 0 :=
      quotient_newest (congrArg Prod.snd lower)
    have high : (representable 1).restrict tick (CubeSub.close true : CubeSub 1 0).lift = newestClock 0 :=
      quotient_newest (congrArg Prod.snd right)
    have joined : endPosition (e := 0) true = endPosition false := calc
      _ = (representable 1).restrict ((representable 1).restrict tick (CubeSub.close false)) (CubeSub.close true) :=
        (newestClock_close 0 true).symm.trans (congrArg (fun name => (representable 1).restrict name (CubeSub.close true)) low.symm)
      _ = (representable 1).restrict ((representable 1).restrict tick (CubeSub.close true : CubeSub 1 0).lift) (CubeSub.close false) := by
        rw [(representable 1).compose, (representable 1).compose, CubeSub.lift_close]
      _ = _ := (congrArg (fun name => (representable 1).restrict name (CubeSub.close false)) high).trans
        (newestClock_close 0 false)
    have wrong := (readSign_end true).symm.trans ((congrArg readSign joined).trans (readSign_end false))
    exact Bool.noConfusion wrong

theorem not_kan : ¬ Nonempty (Kan Cofibrations.original (projection Base)) := by
  rintro ⟨kan⟩
  let filler := kan.cchmFilling
  let allowed := Extent.newest_allowed 0 true
  let square := filler.fill horn allowed
  exact no_square square (filler.lower horn allowed)
    (filler.onSide horn allowed (CubeSub.close true) (Extent.newest_close_active 0 true))

section Parameter

variable {A : Context.{u}} (vertex : A.At 0)

private def fixed {d : Nat} : A.At d := A.restrict vertex (Fin.elim0 : CubeSub 0 d)

private theorem fixed_restrict {d e : Nat} (sub : CubeSub d e) :
    A.restrict (fixed vertex) sub = fixed vertex :=
  (A.compose vertex Fin.elim0 sub).trans (congrArg (A.restrict vertex) (funext fun coordinate => coordinate.elim0))

private def fromBase : Map Circle (attachment A) where
  apply point := (fixed vertex, point.2)
  natural _ sub := Prod.ext (fixed_restrict vertex sub) rfl

private def forgetParameter (A : Context.{u}) : Map (attachment A) Circle where
  apply point := (PUnit.unit, point.2)
  natural _ _ := rfl

private def hornAt : Box (projection A) 1 where
  parameter := fixed vertex
  extent := horn.extent
  cap := (fromBase vertex).apply horn.cap
  side := {
    value sub active := (fromBase vertex).apply (horn.side.value sub active)
    natural sub next atFirst atNext := ((fromBase vertex).natural _ next.lift).trans
      (congrArg (fromBase vertex).apply (horn.side.natural sub next atFirst atNext))
    congruent same first next := congrArg (fromBase vertex).apply (horn.side.congruent same first next) }
  capAt := (fixed_restrict vertex (CubeSub.close false)).symm
  sideAt sub _ := (fixed_restrict vertex sub.lift).symm
  lower sub active := ((fromBase vertex).natural _ (CubeSub.close false)).trans
    ((congrArg (fromBase vertex).apply (horn.lower sub active)).trans ((fromBase vertex).natural _ sub).symm)

/-- The missing horn persists over any original arity with an actual
    generalized parameter. Degenerating one vertex gives its fixed line. -/
theorem not_kan_over {d : Nat} (parameter : A.At d) : ¬ Nonempty (Kan Cofibrations.original (projection A)) := by
  rintro ⟨kan⟩
  let vertex : A.At 0 := A.restrict parameter (fun _ : Fin d => .bottom)
  let box := hornAt vertex
  let filler := kan.cchmFilling
  let allowed := Extent.newest_allowed 0 true
  let square := filler.fill box allowed
  let discard := forgetParameter A
  have lower := congrArg discard.apply (filler.lower box allowed)
  have right := congrArg discard.apply (filler.onSide box allowed (CubeSub.close true) (Extent.newest_close_active 0 true))
  exact no_square (discard.apply square)
    ((discard.natural square (CubeSub.close false)).trans lower)
    ((discard.natural square (CubeSub.close true : CubeSub 1 0).lift).trans right)

end Parameter

end
end NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachmentObstruction
