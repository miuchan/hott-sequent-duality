import CubicalSignatureNativeSignedSpanCylinder

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinderInterior

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open RelativeMapHomotopy (endPosition)
open SignatureNativePathInputRule (newestClock)
open SignatureNativeClockEndpoints (readSign readSign_end newestClock_close endPosition_restrict)
open SignatureNativeAttachmentCylinder (atClock)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativePrefixCellAttachment (pushout cell)
open SignatureNativeSignedSpanCylinder (Clock total signed track project project_signed project_track)

universe u
noncomputable section

variable {A : Context.{u}} {E : Bool → Context.{u}} (leg : ∀ side, Map A (E side))

/-- A clock cube whose entire generalized name is different from
    both signed endpoint names. -/
abbrev OffSign {d : Nat} (time : (representable 1).At d) :=
  ∀ side : Bool, time ≠ endPosition side

private abbrev lower := pushout (atClock A false) (leg false)
private abbrev lowerTrack := cell (atClock A false) (leg false)

private def readLower {d : Nat} (time : (representable 1).At d) (away : OffSign time)
    (x : (lower leg).At d) : Option (A.At d) := by
  classical
  refine Quot.lift (fun raw : (E false).At d ⊕ (Product A Clock.{u}).At d =>
    match raw with
    | .inl _ => none
    | .inr point => if point.2.down = time then some point.1 else none) ?_ x
  intro _ _ same
  cases same
  exact (ite_eq_right (away false).symm).symm

private theorem lower_atTrack {d : Nat} (time : (representable 1).At d) (away : OffSign time)
    (x : A.At d) : readLower leg time away ((lowerTrack leg).apply (x, ⟨time⟩)) = some x := by
  classical
  change (if time = time then some x else none) = some x
  exact ite_eq_left rfl

private theorem lower_atUpper {d : Nat} (time : (representable 1).At d) (away : OffSign time)
    (x : A.At d) : readLower leg time away ((lowerTrack leg).apply ((atClock A true).apply x)) = none := by
  classical
  change (if endPosition true = time then some x else none) = none
  exact ite_eq_right (away true).symm

private def read {d : Nat} (time : (representable 1).At d) (away : OffSign time)
    (x : (total leg).At d) : Option (A.At d) :=
  Quot.lift (fun raw : (E true).At d ⊕ (lower leg).At d =>
    match raw with
    | .inl _ => none
    | .inr lower => readLower leg time away lower) (fun _ _ same => by
      cases same
      exact (lower_atUpper leg time away _).symm) x

/-- At a fixed off-signed clock the apex cylinder injection is
    injective through both original pushout quotients. -/
theorem track_injective_offSign {d : Nat} (time : (representable 1).At d) (away : OffSign time) :
    Function.Injective (fun x : A.At d => (track leg).apply (x, ⟨time⟩)) := by
  intro a b same
  exact Option.some.inj ((lower_atTrack leg time away a).symm.trans
    ((congrArg (read leg time away) same).trans (lower_atTrack leg time away b)))

section Projection

variable {K : Context.{u}} (base : Map A K) (endBase : ∀ side, Map (E side) K)
  (fits : ∀ side, (leg side).thenMap (endBase side) = base)

/-- The entire raw projection on an apex cube retains the original
    base value and the exact generalized clock. -/
theorem track_projection {d : Nat} (a : A.At d) (time : (representable 1).At d) :
    (project leg base endBase fits).apply ((track leg).apply (a, ⟨time⟩)) = (base.apply a, time) :=
  congrArg (fun m => m.apply (a, ⟨time⟩)) (project_track leg base endBase fits)

/-- Every raw point whose projection is at an off-signed clock comes
    from an original apex cube at exactly that clock. The two seed
    representatives cannot occur, since they project to signed names. -/
theorem exists_track_offSign {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) :
    ∃ a : A.At d, (track leg).apply (a, ⟨time⟩) = x := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl upper =>
      have signedClock := congrArg (fun m => (m.apply upper).2) (project_signed leg base endBase fits true)
      exact ((away true) (clock.symm.trans signedClock)).elim
    | inr raw =>
      induction raw using Quot.ind with
      | mk raw =>
        cases raw with
        | inl lower =>
          have signedClock := congrArg (fun m => (m.apply lower).2) (project_signed leg base endBase fits false)
          exact ((away false) (clock.symm.trans signedClock)).elim
        | inr middle =>
          have timeEq : time = middle.2.down :=
            clock.symm.trans (congrArg Prod.snd (track_projection leg base endBase fits middle.1 middle.2.down))
          exact ⟨middle.1, congrArg (fun t => (track leg).apply (middle.1, ⟨t⟩)) timeEq⟩

/-- Read the unique original apex value of an off-signed point. -/
def offSignRead {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) : A.At d :=
  Classical.choose (exists_track_offSign leg base endBase fits x time away clock)

theorem offSignRead_track {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) :
    (track leg).apply (offSignRead leg base endBase fits x time away clock, ⟨time⟩) = x :=
  Classical.choose_spec (exists_track_offSign leg base endBase fits x time away clock)

theorem offSignRead_unique {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time)
    (a : A.At d) (reads : (track leg).apply (a, ⟨time⟩) = x) :
    offSignRead leg base endBase fits x time away clock = a :=
  track_injective_offSign leg time away ((offSignRead_track leg base endBase fits x time away clock).trans reads.symm)

theorem offSignRead_base {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) :
    base.apply (offSignRead leg base endBase fits x time away clock) = ((project leg base endBase fits).apply x).1 :=
  (congrArg Prod.fst (track_projection leg base endBase fits (offSignRead leg base endBase fits x time away clock) time)).symm.trans
    (congrArg (fun y => ((project leg base endBase fits).apply y).1) (offSignRead_track leg base endBase fits x time away clock))

/-- The actual off-signed normalization is unique and keeps the old
    base value. -/
theorem normalForm {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) :
    ∃ a : A.At d, (track leg).apply (a, ⟨time⟩) = x ∧
      base.apply a = ((project leg base endBase fits).apply x).1 ∧
      ∀ b : A.At d, (track leg).apply (b, ⟨time⟩) = x → a = b :=
  ⟨offSignRead leg base endBase fits x time away clock, offSignRead_track leg base endBase fits x time away clock,
    offSignRead_base leg base endBase fits x time away clock, offSignRead_unique leg base endBase fits x time away clock⟩

theorem restrictedClock {d e : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (clock : ((project leg base endBase fits).apply x).2 = time) (sub : CubeSub d e) :
    ((project leg base endBase fits).apply ((total leg).restrict x sub)).2 = (representable 1).restrict time sub :=
  (congrArg Prod.snd ((project leg base endBase fits).natural x sub)).symm.trans
    (congrArg ((representable 1).restrict · sub) clock)

/-- Restricting an off-signed point restricts its original apex
    value whenever the new clock remains off the two signs. -/
theorem offSignRead_restrict {d e : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) (sub : CubeSub d e)
    (away' : OffSign ((representable 1).restrict time sub)) :
    offSignRead leg base endBase fits ((total leg).restrict x sub) ((representable 1).restrict time sub)
      away' (restrictedClock leg base endBase fits x time clock sub) =
    A.restrict (offSignRead leg base endBase fits x time away clock) sub := by
  let a := offSignRead leg base endBase fits x time away clock
  apply offSignRead_unique
  exact ((track leg).natural (a, ⟨time⟩) sub).symm.trans
    (congrArg ((total leg).restrict · sub) (offSignRead_track leg base endBase fits x time away clock))

/-- If restriction enters a sign, its original leg is applied to
    the restricted apex. This reads the original boundary of a
    normalized trajectory without any chosen filler. -/
theorem offSignRead_restrict_signed {d e : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) (sub : CubeSub d e)
    (side : Bool) (onSide : (representable 1).restrict time sub = endPosition side) :
    (total leg).restrict x sub =
      (signed leg side).apply ((leg side).apply (A.restrict (offSignRead leg base endBase fits x time away clock) sub)) := by
  let a := offSignRead leg base endBase fits x time away clock
  have restricted := ((track leg).natural (a, ⟨time⟩) sub).symm.trans
    (congrArg ((total leg).restrict · sub) (offSignRead_track leg base endBase fits x time away clock))
  have read : (track leg).apply (A.restrict a sub, ⟨(representable 1).restrict time sub⟩) = (total leg).restrict x sub := restricted
  exact read.symm.trans ((congrArg (fun t => (track leg).apply (A.restrict a sub, ⟨t⟩)) onSide).trans
    (congrArg (fun m => m.apply (A.restrict a sub)) (SignatureNativeSignedSpanCylinder.track_signed leg side)))

section Move

variable {K' A' : Context.{u}} {E' : Bool → Context.{u}} (leg' : ∀ side, Map A' (E' side))
  (base' : Map A' K') (endBase' : ∀ side, Map (E' side) K')
  (fits' : ∀ side, (leg' side).thenMap (endBase' side) = base')
  (change : Map K K') (middle : Map A A') (ends : ∀ side, Map (E side) (E' side))
  (commutes : ∀ side, (leg side).thenMap (ends side) = middle.thenMap (leg' side))
  (middle_over : middle.thenMap base' = base.thenMap change)
  (ends_over : ∀ side, (ends side).thenMap (endBase' side) = (endBase side).thenMap change)

private abbrev move := SignatureNativeSignedSpanCylinder.map leg leg' middle ends commutes

include middle_over ends_over in
theorem movedClock {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (clock : ((project leg base endBase fits).apply x).2 = time) :
    ((project leg' base' endBase' fits').apply ((move leg leg' middle ends commutes).apply x)).2 = time :=
  (congrArg (fun map => (map.apply x).2) (SignatureNativeSignedSpanCylinder.map_over
    leg base endBase fits leg' base' endBase' fits' change middle ends commutes middle_over ends_over)).trans clock

/-- The exact off-signed apex name of a raw moved point is the
    original middle span map applied to its previous name. -/
theorem offSignRead_map {d : Nat} (x : (total leg).At d) (time : (representable 1).At d)
    (away : OffSign time) (clock : ((project leg base endBase fits).apply x).2 = time) :
    offSignRead leg' base' endBase' fits' ((move leg leg' middle ends commutes).apply x) time away
      (movedClock leg base endBase fits leg' base' endBase' fits' change middle ends commutes middle_over ends_over x time clock) =
    middle.apply (offSignRead leg base endBase fits x time away clock) := by
  let a := offSignRead leg base endBase fits x time away clock
  apply offSignRead_unique
  have reads := congrArg (fun m => m.apply (a, ⟨time⟩))
    (SignatureNativeSignedSpanCylinder.map_track leg leg' middle ends commutes)
  exact reads.symm.trans (congrArg (move leg leg' middle ends commutes).apply (offSignRead_track leg base endBase fits x time away clock))

end Move

end Projection

theorem newestClock_offSign (d : Nat) : OffSign (newestClock d) := by
  intro side h
  let face : CubeSub (d+1) d := CubeSub.close (!side)
  have clock := (newestClock_close d (!side)).symm.trans
    ((congrArg ((representable 1).restrict · face) h).trans (endPosition_restrict side face))
  have impossible := (readSign_end (!side)).symm.trans ((congrArg readSign clock).trans (readSign_end side))
  cases side <;> contradiction

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinderInterior
