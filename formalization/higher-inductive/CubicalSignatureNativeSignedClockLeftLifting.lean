import CubicalSignatureNativeAttachmentCylinder
import CubicalSignatureNativeKanLeftFrobenius
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeSignedClockLeftLifting

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock newestClock)
open SignatureNativeClockEndpoints (newestClock_lift newestClock_close)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeAttachmentCylinder (clockEnd atClock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeKanLeftFrobenius (of_square)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

section Clock

variable {A D : Context.{u}}

private def present (A : Context.{u}) : Map A (paths (Product A Clock.{u})) where
  apply {d} point := (A.restrict point CubeSub.weaken, ⟨newestClock d⟩)
  natural point sub := Prod.ext (restrict_weaken_lift A point sub)
    (congrArg ULift.up (newestClock_lift sub))

private def eval (map : Map A (paths D)) : Map (Product A Clock.{u}) D where
  apply point := Quot.lift (fun time => D.restrict (map.apply point.1) (substituteNewest (time 0)))
    (fun _ _ same => D.congruent _ (substituteNewest_equiv (same 0))) point.2.down
  natural point sub := by
    obtain ⟨parameter, ⟨time⟩⟩ := point
    induction time using Quot.ind with
    | mk time =>
      change D.restrict (D.restrict (map.apply parameter) (substituteNewest (time 0))) sub =
        D.restrict (map.apply (A.restrict parameter sub)) (substituteNewest ((time 0).subst sub))
      rw (config := {transparency := .default}) [D.compose, substituteNewest_restrict, ← D.compose]
      exact congrArg (fun path => D.restrict path (substituteNewest ((time 0).subst sub))) (map.natural parameter sub)

private theorem present_end (side : Bool) : (present A).thenMap (endpoint (Product A Clock.{u}) side) = atClock A side :=
  Map.equal_of_apply_eq fun {d} point => Prod.ext (restrict_weaken_close A point side)
    (congrArg ULift.up (newestClock_close d side))

private theorem eval_end (map : Map A (paths D)) (side : Bool) :
    (atClock A side).thenMap (eval map) = map.thenMap (endpoint D side) := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side <;> rfl

private theorem uncurry_goal (map : Map (Product A Clock.{u}) D) :
    eval ((present A).thenMap (applyPaths map)) = map := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨parameter, ⟨time⟩⟩
  induction time using Quot.ind with
  | mk time =>
    let whole : (Product A Clock.{u}).At (d+1) := (A.restrict parameter CubeSub.weaken, ⟨newestClock d⟩)
    let sub := substituteNewest (time 0)
    change D.restrict (map.apply whole) sub = map.apply (parameter, ⟨Quot.mk _ time⟩)
    refine (map.natural whole sub).trans (congrArg map.apply (Prod.ext ?_ ?_))
    · change A.restrict (A.restrict parameter CubeSub.weaken) sub = parameter
      exact (A.compose _ _ _).trans
        ((congrArg (A.restrict parameter) (FibreAxes.weaken_specialize (time 0))).trans (A.identity parameter))
    · apply congrArg ULift.up
      apply congrArg (Quot.mk _)
      funext axis
      exact Fin.cases rfl (fun impossible => impossible.elim0) axis

private theorem eval_post {V : Context.{u}} (map : Map A (paths D)) (move : Map D V) :
    (eval map).thenMap move = eval (map.thenMap (applyPaths move)) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨parameter, ⟨time⟩⟩
  induction time using Quot.ind with
  | mk time =>
    exact (move.natural (map.apply parameter) (substituteNewest (time 0))).symm

end Clock

section Lift

variable (A : Context.{u}) {U V : Context.{u}} (over : Map U V)
  (goal : Map (Product A Clock.{u}) V) (cap : Map A U)
  (square : cap.thenMap over = (atClock A false).thenMap goal)

private abbrev goalLine := (present A).thenMap (applyPaths goal)

include square in
private theorem cap_fits {d : Nat} (point : A.At d) :
    (endpoint V false).apply ((goalLine A goal).apply point) = over.apply (cap.apply point) :=
  ((goal.natural ((present A).apply point) (CubeSub.close false)).trans
    (congrArg goal.apply (congrArg (fun map => map.apply point) (present_end (A := A) false)))).trans
      (congrArg (fun map => map.apply point) square).symm

private def request : Map A ((endpoint V false).pullback over) where
  apply point := ⟨(cap.apply point, (goalLine A goal).apply point), cap_fits A over goal cap square point⟩
  natural point sub := Subtype.ext (Prod.ext (cap.natural point sub) ((goalLine A goal).natural point sub))

/-- A single original clock endpoint lifts against any chosen original
    Kan map, at any exterior parameter presheaf. -/
theorem lowerLifts : Lifts (atClock A false) := by
  intro S T projection kan cap whole agrees
  let filling := (relativeLowerUniform projection kan).contractedFibres
  let entered := request A projection whole cap agrees
  let line := entered.thenMap filling.centre
  have exact : line.thenMap (relativeLower projection) = entered :=
    Map.equal_of_apply_eq fun point => filling.sectionAt (entered.apply point)
  have target : line.thenMap (applyPaths projection) = goalLine A whole :=
    Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.2) (congrArg (fun map => map.apply point) exact)
  have source : line.thenMap (endpoint S false) = cap :=
    Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.1) (congrArg (fun map => map.apply point) exact)
  exact ⟨eval line, (eval_end line false).trans source,
    (eval_post line projection).trans ((congrArg eval target).trans (uncurry_goal whole))⟩

end Lift

section Faces

variable (A : Context.{u})

private abbrev face := pullFace (single false) (snd A Clock.{u})

private def onFace : Map A (faceContext (face A)) where
  apply point := ⟨(atClock A false).apply point, (single_holds.{u} false ⟨endPosition false⟩).mpr rfl⟩
  natural _ _ := rfl

private def offFace : Map (faceContext (face A)) A :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

private def guardIso : Iso A (faceContext (face A)) where
  forward := onFace A
  backward := offFace A
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl
    (ULift.ext ((single_holds.{u} false point.val.2).mp point.property).symm))

/-- The actual lower truth locus of the original clock carries the
    left-lifting test, with no fibrancy assumption on the input. -/
theorem guardLifts : Lifts (inclusion (face A)) :=
  of_square (atClock A false) (inclusion (face A)) (guardIso A)
    ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩ rfl (lowerLifts A)

end Faces
section BaseChange

private def unitProduct : Iso (Product onePoint.{u+1} Clock.{u}) Clock.{u} where
  forward := snd _ _
  backward := ⟨fun point => (PUnit.unit, point), fun _ _ => rfl⟩
  backward_forward point := by
    rcases point with ⟨⟨⟩, clock⟩
    rfl
  forward_backward _ := rfl

theorem clockEndLifts : Lifts (clockEnd.{u} false) :=
  of_square (atClock onePoint.{u+1} false) (clockEnd.{u} false)
    ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩ unitProduct rfl
    (lowerLifts onePoint.{u+1})

variable {S : Context.{u}} (profile : Map S Clock.{u})

private abbrev hold := pullFace (single false) profile
private abbrev literal := (clockEnd.{u} false).pullback profile

private def nameFace : Map (literal profile) (faceContext (hold profile)) where
  apply point := ⟨point.val.1, (single_holds.{u} false (profile.apply point.val.1)).mpr
    (congrArg ULift.down point.property.symm)⟩
  natural _ _ := rfl

private def fromFace : Map (faceContext (hold profile)) (literal profile) where
  apply point := ⟨(point.val, PUnit.unit), ULift.ext
    ((single_holds.{u} false (profile.apply point.val)).mp point.property).symm⟩
  natural _ _ := rfl

private def pulledFace : Iso (literal profile) (faceContext (hold profile)) where
  forward := nameFace profile
  backward := fromFace profile
  backward_forward point := by
    apply Subtype.ext
    change (point.val.1, PUnit.unit) = point.val
    rcases point with ⟨⟨value, ⟨⟩⟩, _⟩
    rfl
  forward_backward _ := rfl

/-- An original signed guard also lifts under any chosen original Kan
    change of its clock profile. -/
theorem profileLifts (relative : Kan Cofibrations.original profile) : Lifts (inclusion (hold profile)) :=
  of_square ((clockEnd.{u} false).pullbackProjection profile) (inclusion (hold profile)) (pulledFace profile)
    ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩ rfl
    (SignatureNativeKanLeftFrobenius.pullback (clockEnd.{u} false) profile clockEndLifts relative)

end BaseChange

end
end NatCubical.Glue.Sections.SignatureNativeSignedClockLeftLifting
