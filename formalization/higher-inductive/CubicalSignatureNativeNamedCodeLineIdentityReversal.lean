import CubicalSignatureNativePrefixIdentityReversal
import CubicalSignatureNativeMixedCodeLineNamedExtension
import CubicalSignatureNativePrefixCodeLinePathLegs

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeLineIdentityReversal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixUniversePaths (apex left right trajectory apex_ext)
open SignatureNativePrefixCodeLineLimits (SignedArrow)
open SignatureNativePrefixCodeLineNamedPathComparison (realigned displayIso include_lower include_trajectory)
open SignatureNativePrefixCodeLineNamedPaths (lower upper diagram)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice withNamed wholeTotal)
open SignatureNativeMixedCodeLineExtension (Cones)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativePrefixIdentityReversal (Reversals ofGenerated)
open SignatureNativeGuardedPathReversal (reversePath reversePath_map)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open BrownMappingPaths (paths applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (reversal : Reversals old) (arity : Generated old.paths S)
  (motion : ∀ side, Motions (ends side)) (named : ∀ side, Naming (ends side) (motion side))
  (signs : ∀ (X : old.models.Obj) side, Reverses (old.models.id X) (reversal.flip X) (total (ends side) (motion side)))

variable (X : Model ends)

private abbrev f := Arrow.id X
private abbrev chosen := realigned (f X) motion named
private abbrev chart := displayIso (f X) motion named
private abbrev oldPath := old.paths (old.models.id X.old)

include arity in
private theorem cylinder_reverses : Reverses (old.models.id X.old) (reversal.flip X.old) (cylinder S) :=
  Map.equal_of_apply_eq fun {d} point => Prod.ext
    (congrArg (fun read => read.apply point.1) (ofGenerated reversal arity X.old))
    (((representable 1).compose point.2 CubeSub.weaken (reverseLineSub d)).trans
      (congrArg ((representable 1).restrict point.2) (reverseLine_weaken d))).symm

private def native : SignatureNativePrefixUniversePathReversal.Reversal X.native :=
  ⟨reversal.flip X.old, reversal.involutive X.old, reversal.left X.old, cylinder_reverses reversal arity X⟩

private abbrev raw := (native reversal arity X).lift

private def conjugate : SignatureNativePrefixUniverseModels.Arrow (chosen motion named X).native (chosen motion named X).native where
  old := (raw reversal arity X).old
  value := ⟨(chart motion named X).backward.thenMap
      ((raw reversal arity X).value.value.thenMap (chart motion named X).forward),
    fun point => (raw reversal arity X).value.over ((chart motion named X).backward.apply point)⟩

private theorem conjugate_reads :
    (conjugate reversal arity motion named X).value.value.thenMap (chart motion named X).backward =
    (chart motion named X).backward.thenMap (raw reversal arity X).value.value :=
  Map.equal_of_apply_eq fun point => (chart motion named X).backward_forward
    ((raw reversal arity X).value.value.apply ((chart motion named X).backward.apply point))

private abbrev backSign (side : Bool) :=
  ((chosen motion named X).includeEnd side).value.thenMap (chart motion named X).backward
private abbrev changeSign (side : Bool) := ((ends side).change (reversal.flip X.old)).value
private abbrev first (side : Bool) := (backSign motion named X side).thenMap (raw reversal arity X).value.value
private abbrev next (side : Bool) := (changeSign reversal X side).thenMap (backSign motion named X side)

private theorem sign_base (side : Bool) {d : Nat} (point : ((ends side).family (oldPath X).apex).family.total.At d) :
    (apex (f X).native).projection.apply ((first reversal arity motion named X side).apply point) =
      (apex (f X).native).projection.apply ((next reversal motion named X side).apply point) := by
  let incl := (chosen motion named X).includeEnd side
  let prior := ((ends side).family (oldPath X).apex).family.projection.apply point
  let changed := (ends side).change (reversal.flip X.old)
  exact (((raw reversal arity X).value.over ((backSign motion named X side).apply point)).trans
    (congrArg ((cylinder S).change (reversal.flip X.old)).apply (incl.over point))).trans
    ((congrArg (fun map => map.apply prior) ((signed S side).natural (reversal.flip X.old))).trans
      (((incl.over (changed.value.apply point)).trans
        (congrArg ((signed S side).map (oldPath X).apex).apply (changed.over point))).symm))

private theorem sign_cap (side : Bool) :
    (first reversal arity motion named X side).thenMap (left (f X).native).value.value =
      (next reversal motion named X side).thenMap (left (f X).native).value.value := by
  let base := ((ends side).map_comp (reversal.flip X.old) (oldPath X).left).symm.trans
    (congrArg (fun arrow => ((ends side).change arrow).value) (reversal.left X.old))
  have reads : (backSign motion named X side).thenMap (right (f X).native).value.value =
      ((ends side).change (oldPath X).right).value.thenMap (X.includeEnd side).value :=
    (upper (f X) motion named).atEnd side
  exact (congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow (apex (f X).native) X.native =>
    (backSign motion named X side).thenMap arrow.value.value) (native reversal arity X).lift_left).trans
    (reads.trans
      ((congrArg (fun map => map.thenMap (X.includeEnd side).value) base.symm).trans
        (congrArg (changeSign reversal X side).thenMap (include_lower (f X) motion named side)).symm))

include signs in
private theorem sign_whole (side : Bool) :
    (first reversal arity motion named X side).thenMap (trajectory (f X).native) =
      (next reversal motion named X side).thenMap (trajectory (f X).native) := by
  let inc := (X.includeEnd side).value
  let read := (motion side).value (old.models.id X.old)
  exact (congrArg (backSign motion named X side).thenMap (native reversal arity X).lift_trajectory).trans
    ((congrArg (fun map => map.thenMap (reversePath X.native.total)) (include_trajectory (f X) motion named side)).trans
      ((congrArg read.thenMap (reversePath_map inc).symm).trans
        ((congrArg (fun map => map.thenMap (applyPaths inc)) (signs X.old side).symm).trans
          (congrArg (changeSign reversal X side).thenMap (include_trajectory (f X) motion named side)).symm)))

include signs in
private theorem sign_reads (side : Bool) :
    first reversal arity motion named X side = next reversal motion named X side :=
  Map.equal_of_apply_eq fun point => apex_ext (f X).native (sign_base reversal arity motion named X side point)
    (congrArg (fun map => map.apply point) (sign_cap reversal arity motion named X side))
    (congrArg (fun map => map.apply point) (sign_whole reversal arity motion named signs X side))

include signs in
private theorem conjugate_signed :
    SignedArrow (chosen motion named X) (chosen motion named X) (conjugate reversal arity motion named X) := by
  intro side
  apply Map.equal_of_apply_eq
  intro d point
  let introFace := (chosen motion named X).includeEnd side
  let a := (conjugate reversal arity motion named X).value.value.apply (introFace.value.apply point)
  let b := introFace.value.apply ((changeSign reversal X side).apply point)
  have same : (chart motion named X).backward.apply a = (chart motion named X).backward.apply b :=
    (congrArg (fun map => map.apply (introFace.value.apply point)) (conjugate_reads reversal arity motion named X)).trans
      (congrArg (fun map => map.apply point) (sign_reads reversal arity motion named signs X side))
  exact ((chart motion named X).forward_backward a).symm.trans
    ((congrArg (chart motion named X).forward.apply same).trans ((chart motion named X).forward_backward b))

/-- Reverse the actual realigned path. The time direction of the
    named path is reversed while both signed code-line inclusions
    read the prescribed older arrow literally. -/
def flip : Arrow (chosen motion named X) (chosen motion named X) :=
  ⟨conjugate reversal arity motion named X, conjugate_signed reversal arity motion named signs X⟩

theorem flip_involutive :
    (flip reversal arity motion named signs X).thenMap (flip reversal arity motion named signs X) =
      Arrow.id (chosen motion named X) := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext (reversal.involutive X.old)
  apply Map.equal_of_apply_eq
  intro d point
  let current := (chart motion named X).backward.apply point
  let move := (raw reversal arity X).value.value
  have redo : move.apply (move.apply current) = current :=
    congrArg (fun arrow => arrow.value.value.apply current) (native reversal arity X).lift_involutive
  exact (congrArg (fun value => (chart motion named X).forward.apply (move.apply value))
    ((chart motion named X).backward_forward (move.apply current))).trans
    ((congrArg (chart motion named X).forward.apply redo).trans ((chart motion named X).forward_backward point))

theorem flip_left :
    (flip reversal arity motion named signs X).thenMap (lower (f X) motion named) = upper (f X) motion named := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext (reversal.left X.old)
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (left (f X).native).value.value.apply
    (congrArg (fun map => map.apply point) (conjugate_reads reversal arity motion named X))).trans
    (congrArg (fun arrow => arrow.value.value.apply ((chart motion named X).backward.apply point))
      (native reversal arity X).lift_left)

theorem flip_trajectory :
    ((flip reversal arity motion named signs X).native.value.value.thenMap (chart motion named X).backward).thenMap
      (trajectory (f X).native) =
    ((chart motion named X).backward.thenMap (trajectory (f X).native)).thenMap (reversePath X.native.total) :=
  (congrArg (fun map => map.thenMap (trajectory (f X).native)) (conjugate_reads reversal arity motion named X)).trans
    (congrArg (chart motion named X).backward.thenMap (native reversal arity X).lift_trajectory)

variable (terminal : TerminalChoice old ends) (cones : Cones old ends)

private abbrev installed := withNamed old ends terminal motion named cones

/-- The originally chosen named prefix retains the old two native
    motions and the strict involution on its realigned path diagrams. -/
def reversals : Reversals (installed motion named terminal cones) where
  flip X := flip reversal arity motion named signs X
  involutive X := flip_involutive reversal arity motion named signs X
  left X := flip_left reversal arity motion named signs X
  index X := reversal.index X.old
  total X := reversal.total X.old

theorem wholeTotal_reverses :
    Reverses (P := (installed motion named terminal cones).paths)
      (Arrow.id X) ((reversals reversal arity motion named signs terminal cones).flip X)
      (wholeTotal old ends terminal motion named cones) :=
  flip_trajectory reversal arity motion named signs X

include reversal arity signs in
theorem upperMarked :
    (installed motion named terminal cones).Marked ((installed motion named terminal cones).paths (Arrow.id X)).right := by
  let new := installed motion named terminal cones
  let data := reversals reversal arity motion named signs terminal cones
  exact (congrArg (fun move => new.Marked move) (data.left X)).mp
    (new.composeMarked (new.isoMarked (f := data.flip X)
      ⟨data.flip X, data.involutive X, data.involutive X⟩) (new.leftMarked (Arrow.id X)))

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeLineIdentityReversal
