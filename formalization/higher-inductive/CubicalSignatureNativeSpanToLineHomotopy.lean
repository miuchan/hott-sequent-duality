import CubicalSignatureNativeSpanToLineEvaluation
import CubicalSignatureNativeSignedLineHomotopy
import CubicalSignatureNativeEndpointSpanReedyReplacement

namespace NatCubical.Glue.Sections.SignatureNativeSpanToLineHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line spans transportSpan)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate)
open SignatureNativeMarkedSpanGlueRealization (realize)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativeSpanToLineEvaluation (sample sample_over sample_natural sample_signed
  apexPoint apexPoint_over apexPoint_signed toLine toLine_apply)
open SignatureNativeSignedLineHomotopy (maps homotopy_equal)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {S : EndpointSpan ends} {Y : Line ends}

private abbrev target := transportSpan ends Y

section Sampling

variable (motion : RelativeMapHomotopy (joint S).value (joint (target (Y := Y))).value)

private theorem motion_leg (side : Bool) {d : Nat} (point : S.apex.family.total.At d) :
    ((target (Y := Y)).leg side).value.apply (motion.line point) =
      (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken :=
  (congrArg (fun map => map.value.apply (motion.line point)) (joint_coordinate (target (Y := Y)) side)).symm.trans
    ((congrArg (endpointProjection side).value.apply (motion.lineAt point)).trans
      (((endpointProjection side).value.natural ((joint S).value.apply point) CubeSub.weaken).symm.trans
        (congrArg ((ends side).family.total.restrict · CubeSub.weaken)
          (congrArg (fun map => map.value.apply point) (joint_coordinate S side)))))

private theorem motion_base {d : Nat} (point : S.apex.family.total.At d) :
    (motion.line point).1 = A.restrict point.1 CubeSub.weaken :=
  (((target (Y := Y)).leg false).over (motion.line point)).symm.trans
    ((congrArg (ends false).family.projection.apply (motion_leg motion false point)).trans
      (((ends false).family.projection.natural ((S.leg false).value.apply point) CubeSub.weaken).symm.trans
        (congrArg (A.restrict · CubeSub.weaken) ((S.leg false).over point))))

private abbrev atTarget := (spans ends).id (target (Y := Y))

/-- Sample the actual apex homotopy at the original variable clock,
    holding that clock constant in the new deformation direction. -/
def realizedHomotopy : RelativeMapHomotopy (realize S).whole.family.projection Y.whole.family.projection where
  line point := sample (atTarget (Y := Y)) (motion.line ((apexPoint S).apply point))
    ((representable 1).restrict point.1.2 CubeSub.weaken)
  lineAt point := (sample_over _ _ _).trans (Prod.ext
    ((motion_base motion ((apexPoint S).apply point)).trans (congrArg (A.restrict · CubeSub.weaken) (apexPoint_over S point))) rfl)
  natural point sub := by
    let changed := ((realize S).whole.family.total.restrict point sub)
    let time := (representable 1).restrict point.1.2 CubeSub.weaken
    let clockAfter := (representable 1).restrict time sub.lift
    have pathAfter := (motion.natural ((apexPoint S).apply point) sub).trans
      (congrArg motion.line ((apexPoint S).natural point sub))
    exact (sample_natural _ _ _ sub.lift).trans
      ((congrArg (sample (atTarget (Y := Y)) · clockAfter) pathAfter).trans
        (congrArg (sample (atTarget (Y := Y)) (motion.line ((apexPoint S).apply changed)))
          (restrict_weaken_lift (representable 1) point.1.2 sub)))

theorem realizedHomotopy_atEnd (side : Bool) (f : SpanMove ends S (target (Y := Y)))
    (reads : (motion.atEnd side).value = f.value.value) :
    ((realizedHomotopy motion).atEnd side).value = (toLine f).whole.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let x := (apexPoint S).apply point
  let time := (representable 1).restrict point.1.2 CubeSub.weaken
  refine (sample_natural (atTarget (Y := Y)) (motion.line x) time (CubeSub.close side)).trans ?_
  exact (congrArg (sample (atTarget (Y := Y)) · ((representable 1).restrict time (CubeSub.close side)))
    (congrArg (fun map => map.apply x) reads)).trans
      ((congrArg (sample (atTarget (Y := Y)) (f.value.value.apply x))
        (restrict_weaken_close (representable 1) point.1.2 side)).trans (toLine_apply f point).symm)

theorem realizedHomotopy_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (realizedHomotopy motion).line (((realize S).include side).value.apply point) =
      Y.whole.family.total.restrict ((Y.include side).value.apply point) CubeSub.weaken := by
  let source := ((realize S).include side).value.apply point
  let input := (apexPoint S).apply source
  let time := (representable 1).restrict source.1.2 CubeSub.weaken
  have fixed : time = endPosition side :=
    (congrArg ((representable 1).restrict · CubeSub.weaken)
      (congrArg Prod.snd (((realize S).include side).over point))).trans (by cases side <;> rfl)
  have reads := congrArg ((S.leg side).value.apply) (apexPoint_signed S side point)
  have split := congrArg (fun map => map.value.apply point) (section_leg S side)
  exact (congrArg (sample (atTarget (Y := Y)) (motion.line input)) fixed).trans
    ((sample_signed (atTarget (Y := Y)) side (motion.line input)).trans
      ((congrArg (Y.include side).value.apply ((motion_leg motion side input).trans
        (congrArg ((ends side).family.total.restrict · CubeSub.weaken) (reads.trans split)))).trans
        ((Y.include side).value.natural point CubeSub.weaken).symm))

end Sampling

/-- Realized strict line refinements respect actual homotopies of their
    input span maps over the complete signed endpoint pair. -/
theorem toLine_homotopy_equal (f g : SpanMove ends S (target (Y := Y)))
    (motion : RelativeMapHomotopy (joint S).value (joint (target (Y := Y))).value)
    (starts : (motion.atEnd false).value = f.value.value) (endsAt : (motion.atEnd true).value = g.value.value) :
    (maps ends).map (toLine f) = (maps ends).map (toLine g) :=
  homotopy_equal (toLine f) (toLine g) (realizedHomotopy motion)
    (realizedHomotopy_atEnd motion false f starts) (realizedHomotopy_atEnd motion true g endsAt)
    (realizedHomotopy_signed motion)

end
end NatCubical.Glue.Sections.SignatureNativeSpanToLineHomotopy
