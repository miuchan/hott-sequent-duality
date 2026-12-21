import CubicalSignatureNativeSignedPathMarkAction
import CubicalSignatureNativeVerticalPathReplacementMark

namespace NatCubical.Glue.Sections.SignatureNativeVerticalSignedPathMarkAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Arrow)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeCodeLineFixedFibre (fixedEnds installMove install read)
open SignatureNativeSignedMappingPathFactor (middle left right)
open SignatureNativeSignedMappingPathPullback (toPath toPath_trajectory totalPullback)
open SignatureNativeSignedPathFunctor (identity lower pathLine)
open SignatureNativeVaryingSignedPathNaming (readPath)
open SignatureNativeVaryingSignedPathFunctor (paths map_reads triplesMap pack_triplesMap)
open SignatureNativeSignedPathEvaluationPullback (choose evaluation choose_apex_earlier)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeSignedPathMarkAction (action actionUniform action_left action_reads)
open SignatureNativeMixedCodeLineExtension (Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SignatureNativeUniverseMappingPaths (pack unpack_pack)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S} {old : P.models.Obj}
  {X Y X' Y' : Line (fixedEnds ends old)} {f : Move (fixedEnds ends old) X Y} {g : Move (fixedEnds ends old) X' Y'}

private abbrev installed (h : Move (fixedEnds ends old) X Y) := (installMove h).val
private abbrev selected (h : Move (fixedEnds ends old) X Y) := choose (installed h) false

private def exact {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    TotalPullback (installed a).native.value.value ((evaluation ends false).component (install ends old Y)).native.value.value
      (left a).whole.value (toPath a).whole.value :=
  totalPullback a

private def toFixed {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    Map (selected a).line.apex.native.total (middle a).whole.family.total :=
  (exact a).lift (selected a).line.left.native.value.value (selected a).line.right.native.value.value (selected a).total.square

private def fromFixed {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    Map (middle a).whole.family.total (selected a).line.apex.native.total :=
  (selected a).total.lift (left a).whole.value (toPath a).whole.value (exact a).square

private theorem toFixed_left {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (toFixed a).thenMap (left a).whole.value = (selected a).line.left.native.value.value :=
  (exact a).lift_left _ _ _

private theorem toFixed_right {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (toFixed a).thenMap (toPath a).whole.value = (selected a).line.right.native.value.value :=
  (exact a).lift_right _ _ _

private theorem fromFixed_left {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (fromFixed a).thenMap (selected a).line.left.native.value.value = (left a).whole.value :=
  (selected a).total.lift_left _ _ _

private theorem fromFixed_right {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (fromFixed a).thenMap (selected a).line.right.native.value.value = (toPath a).whole.value :=
  (selected a).total.lift_right _ _ _

private theorem from_to {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (fromFixed a).thenMap (toFixed a) = Map.identityMap _ :=
  (exact a).hom_ext
    ((congrArg (fromFixed a).thenMap (toFixed_left a)).trans (fromFixed_left a))
    ((congrArg (fromFixed a).thenMap (toFixed_right a)).trans (fromFixed_right a))

private theorem to_from {X Y : Line (fixedEnds ends old)} (a : Move (fixedEnds ends old) X Y) :
    (toFixed a).thenMap (fromFixed a) = Map.identityMap _ :=
  (selected a).total.hom_ext
    ((congrArg (toFixed a).thenMap (fromFixed_left a)).trans (toFixed_left a))
    ((congrArg (toFixed a).thenMap (fromFixed_right a)).trans (toFixed_right a))

variable (source : Move (fixedEnds ends old) X X') (target : Move (fixedEnds ends old) Y Y')
  (commutes : (category (fixedEnds ends old)).thenDo source g = (category (fixedEnds ends old)).thenDo f target)

private theorem name_trajectory {d : Nat} (p : (middle f).whole.family.total.At d) :
    ((pack g.whole).apply ((SignatureNativeSignedMappingPathFactor.read g).value.apply
      ((action source target commutes).whole.value.apply p))).val.2 =
    target.whole.value.apply
      ((pack f.whole).apply ((SignatureNativeSignedMappingPathFactor.read f).value.apply p)).val.2 := by
  have hit := congrArg (fun m => (pack g.whole).apply (m.value.apply p)) (action_reads source target commutes)
  refine (congrArg (fun pair => pair.val.2) hit).trans ?_
  exact congrArg (fun pair : (SignatureNativeUniverseMappingPaths.literal g.whole).At d => pair.val.2)
    (SignatureNativeMappingPathBaseChange.packed (SignatureNativeSignedPathMarkAction.ambientSquare source target commutes)
      ((SignatureNativeSignedMappingPathFactor.read f).value.apply p))

private theorem action_path :
    (action source target commutes).whole.value.thenMap (toPath g).whole.value =
      (toPath f).whole.value.thenMap ((paths ends).map (installed target)).native.value.value := by
  apply Map.equal_of_apply_eq
  intro d p
  apply SignatureNativeSignedMappingPathFactor.read_injective (identity Y')
  apply Function.LeftInverse.injective (unpack_pack (identity Y').whole)
  apply Subtype.ext
  apply Prod.ext
  · have firstG := congrArg (fun m => m.whole.value.apply ((action source target commutes).whole.value.apply p))
      (SignatureNativeSignedMappingPathPullback.square g)
    have firstF := congrArg (fun m => target.whole.value.apply (m.whole.value.apply p))
      (SignatureNativeSignedMappingPathPullback.square f)
    have tuple := congrArg (fun m => m.whole.value.apply p) (action_left source target commutes)
    have law := congrArg (fun m => m.whole.value.apply ((left f).whole.value.apply p)) commutes
    have pathLaw := congrArg (fun m => m.native.value.value.apply ((toPath f).whole.value.apply p))
      ((SignatureNativeVaryingSignedPathFunctor.lower ends).natural (installed target))
    exact firstG.symm.trans ((congrArg g.whole.value.apply tuple).trans
      (law.trans (firstF.trans pathLaw.symm)))
  · have reads := congrArg (fun point => ((pack (identity Y').whole).apply point).val.2)
      (map_reads (installed target) ((toPath f).whole.value.apply p))
    have placed := congrArg (fun tuple => tuple.val.2)
      (pack_triplesMap (installed target) ((SignatureNativeSignedMappingPathFactor.read (identity Y)).value.apply
        ((toPath f).whole.value.apply p)))
    exact (toPath_trajectory g ((action source target commutes).whole.value.apply p)).trans
      ((name_trajectory source target commutes p).trans
        ((congrArg target.whole.value.apply (toPath_trajectory f p)).symm.trans
          (placed.symm.trans reads.symm)))

variable (actual : Arrow (selected f).line.apex (selected g).line.apex)
  (commutesLeft : actual.thenMap (selected g).line.left = (selected f).line.left.thenMap (installed source))
  (commutesRight : actual.thenMap (selected g).line.right =
    (selected f).line.right.thenMap ((paths ends).map (installed target)))

include commutesLeft commutesRight in
theorem chart_commutes :
    actual.native.value.value.thenMap (toFixed g) =
      (toFixed f).thenMap (action source target commutes).whole.value := by
  apply (exact g).hom_ext
  · exact (congrArg actual.native.value.value.thenMap (toFixed_left g)).trans
      ((congrArg (fun m => m.native.value.value) commutesLeft).trans
        (((congrArg (fun m => m.thenMap source.whole.value) (toFixed_left f)).symm).trans
          ((congrArg (toFixed f).thenMap (congrArg (fun m => m.whole.value) (action_left source target commutes))).symm)))
  · exact (congrArg actual.native.value.value.thenMap (toFixed_right g)).trans
      ((congrArg (fun m => m.native.value.value) commutesRight).trans
        (((congrArg (fun m => m.thenMap ((paths ends).map (installed target)).native.value.value) (toFixed_right f)).symm).trans
          ((congrArg (toFixed f).thenMap (action_path source target commutes)).symm)))

set_option maxHeartbeats 1000000 in
/-- Transfer uniformity from the actual fixed signed path action to
the chosen varying pullback, retaining both exact triangles. -/
def uniform (sourceUniform : UniformFillers (over := source.whole.value) Cofibrations.original)
    (targetKan : Kan Cofibrations.original target.whole.value) :
    UniformFillers (over := actual.native.value.value) Cofibrations.original := by
  let move := (action source target commutes).whole.value
  have equal := chart_commutes source target commutes actual commutesLeft commutesRight
  exact UniformFillers.retract (larger := move) {
    intoDomain := toFixed f
    backDomain := fromFixed f
    intoBase := toFixed g
    backBase := fromFixed g
    intoSquare p := (congrArg (fun m => m.apply p) equal).symm
    backSquare p := by
      let q := actual.native.value.value.apply ((fromFixed f).apply p)
      have both := congrArg (fun m => (fromFixed g).apply (m.apply ((fromFixed f).apply p))) equal
      exact (congrArg (fun m => m.apply q) (to_from g)).symm.trans (both.trans
        (congrArg (fun point => (fromFixed g).apply (move.apply point))
          (congrArg (fun m => m.apply p) (from_to f))))
    domainCancel p := congrArg (fun m => m.apply p) (to_from f)
    baseCancel p := congrArg (fun m => m.apply p) (to_from g) }
    (actionUniform source target commutes sourceUniform targetKan)

include commutes commutesLeft commutesRight in
theorem marked (sourceUniform : UniformFillers (over := source.whole.value) Cofibrations.original)
    (targetKan : Kan Cofibrations.original target.whole.value)
    (overId : HEq actual.native.old (P.models.id (selected f).line.apex.old)) :
    Marked P ends actual :=
  SignatureNativeVerticalPathReplacementMark.vertical_marked actual
    ((choose_apex_earlier (installed f) false).trans (choose_apex_earlier (installed g) false).symm) overId
    (uniform source target commutes actual commutesLeft commutesRight sourceUniform targetKan)

end
end NatCubical.Glue.Sections.SignatureNativeVerticalSignedPathMarkAction
