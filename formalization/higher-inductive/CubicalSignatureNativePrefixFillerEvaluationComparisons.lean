import CubicalSignatureNativePrefixFillerComparisons

namespace NatCubical.Glue.Sections.SignatureNativePrefixFillerEvaluationComparisons

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (endpointMorphism pathMorphism pathShape)
open SignatureNativePrefixFillerArities (fillers argument whole upper reversedFill reverse upper_over reversedFill_base)
open SignatureNativePrefixFillerMotiveBaseChange (selected selected_argument)
open SignatureNativePrefixFillerComparisons (Choices)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S V Q : Shape P} (over : Morphism V Q) (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
  (kan : ∀ X, Kan Cofibrations.original (over.map X))

/-- Use the very filler selected by the original Kan at every native
    argument. Its space of alternatives carries uniform original lifts. -/
def chosen : Choices (argument over cap trace starts) where
  value X := selected over cap trace starts X (kan X)
  reads X := selected_argument over cap trace starts X (kan X)
  uniform X := SignatureNativePrefixFillerArities.argumentUniform over cap trace starts X (kan X)

variable {X Y : C.Obj} (f : C.Hom X Y)

private abbrev resultIndex := trace.thenMap (endpointMorphism Q true)

/-- The actual chosen `J` is natural up to a relative path at the
    declared upper result. Both ends evaluate complete chosen fillers. -/
def jArrow : RelativeMapHomotopy ((S.change f).thenMap ((resultIndex trace).map Y)) (over.map Y) :=
  evaluate (S.change f) ((chosen over cap trace starts kan).arrow f)
    ((upper over cap trace starts).map Y) ((resultIndex trace).map Y)
    (congrArg (fun move => move.map Y) (upper_over over cap trace starts))

theorem jArrow_end (side : Bool) : ((jArrow over cap trace starts kan f).atEnd side).value =
    if side then (S.change f).thenMap ((selected over cap trace starts Y (kan Y)).thenMap ((upper over cap trace starts).map Y))
    else ((selected over cap trace starts X (kan X)).thenMap ((upper over cap trace starts).map X)).thenMap (V.change f) := by
  refine (evaluate_end (S.change f) ((chosen over cap trace starts kan).arrow f)
    ((upper over cap trace starts).map Y) ((resultIndex trace).map Y) _ side).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map => map.thenMap ((upper over cap trace starts).map Y))
      ((chosen over cap trace starts kan).arrow_end f false)).trans
        (congrArg (selected over cap trace starts X (kan X)).thenMap ((upper over cap trace starts).natural f).symm)
  | true =>
    exact congrArg (fun map => map.thenMap ((upper over cap trace starts).map Y))
      ((chosen over cap trace starts kan).arrow_end f true)

private abbrev reversedIndex := trace.thenMap (reverse Q)

/-- For a reflexive trace, the same comparison retains the whole beta
    line. The base includes the original reversed trace, in all degrees. -/
def betaArrow : RelativeMapHomotopy ((S.change f).thenMap ((reversedIndex trace).map Y)) (applyPaths (over.map Y)) :=
  evaluate (S.change f) ((chosen over cap trace starts kan).arrow f)
    ((reversedFill over cap trace starts).map Y) ((reversedIndex trace).map Y)
    (congrArg (fun move => move.map Y) (reversedFill_base over cap trace starts))

theorem betaArrow_end (side : Bool) : ((betaArrow over cap trace starts kan f).atEnd side).value =
    if side then (S.change f).thenMap ((selected over cap trace starts Y (kan Y)).thenMap ((reversedFill over cap trace starts).map Y))
    else ((selected over cap trace starts X (kan X)).thenMap ((reversedFill over cap trace starts).map X)).thenMap
      (applyPaths (V.change f)) := by
  refine (evaluate_end (S.change f) ((chosen over cap trace starts kan).arrow f)
    ((reversedFill over cap trace starts).map Y) ((reversedIndex trace).map Y) _ side).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map => map.thenMap ((reversedFill over cap trace starts).map Y))
      ((chosen over cap trace starts kan).arrow_end f false)).trans
        (congrArg (selected over cap trace starts X (kan X)).thenMap ((reversedFill over cap trace starts).natural f).symm)
  | true =>
    exact congrArg (fun map => map.thenMap ((reversedFill over cap trace starts).map Y))
      ((chosen over cap trace starts kan).arrow_end f true)

/-- The upper evaluation of the comparison of whole model trajectories
    retains the original outer path in the result index. -/
def jMotion : RelativeMapHomotopy ((S.motion f).thenMap (applyPaths ((resultIndex trace).map Y)))
    (applyPaths (over.map Y)) :=
  evaluate (S.motion f) ((chosen over cap trace starts kan).motion f)
    (applyPaths ((upper over cap trace starts).map Y)) (applyPaths ((resultIndex trace).map Y))
    (congrArg (fun move : Morphism (fillers over cap trace starts) Q => applyPaths (move.map Y)) (upper_over over cap trace starts))

theorem jMotion_end (side : Bool) : ((jMotion over cap trace starts kan f).atEnd side).value =
    if side then (S.motion f).thenMap
      (applyPaths ((selected over cap trace starts Y (kan Y)).thenMap ((upper over cap trace starts).map Y)))
    else ((selected over cap trace starts (P f).apex (kan (P f).apex)).thenMap
      ((upper over cap trace starts).map (P f).apex)).thenMap (V.motion f) := by
  refine (evaluate_end (S.motion f) ((chosen over cap trace starts kan).motion f)
    (applyPaths ((upper over cap trace starts).map Y)) (applyPaths ((resultIndex trace).map Y)) _ side).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map => map.thenMap (applyPaths ((upper over cap trace starts).map Y)))
      ((chosen over cap trace starts kan).motion_end f false)).trans
        (congrArg (selected over cap trace starts (P f).apex (kan (P f).apex)).thenMap
          ((upper over cap trace starts).preserves f).symm)
  | true =>
    exact congrArg (fun map => map.thenMap (applyPaths ((upper over cap trace starts).map Y)))
      ((chosen over cap trace starts kan).motion_end f true)

/-- The beta comparison along whole model motion retains all three
    coordinates: the original fill, model motion, and comparison. -/
def betaMotion : RelativeMapHomotopy ((S.motion f).thenMap (applyPaths ((reversedIndex trace).map Y)))
    (applyPaths (applyPaths (over.map Y))) :=
  evaluate (S.motion f) ((chosen over cap trace starts kan).motion f)
    (applyPaths ((reversedFill over cap trace starts).map Y)) (applyPaths ((reversedIndex trace).map Y))
    (congrArg (fun move : Morphism (fillers over cap trace starts) (pathShape Q) => applyPaths (move.map Y))
      (reversedFill_base over cap trace starts))

theorem betaMotion_end (side : Bool) : ((betaMotion over cap trace starts kan f).atEnd side).value =
    if side then (S.motion f).thenMap
      (applyPaths ((selected over cap trace starts Y (kan Y)).thenMap ((reversedFill over cap trace starts).map Y)))
    else ((selected over cap trace starts (P f).apex (kan (P f).apex)).thenMap
      ((reversedFill over cap trace starts).map (P f).apex)).thenMap ((pathShape V).motion f) := by
  refine (evaluate_end (S.motion f) ((chosen over cap trace starts kan).motion f)
    (applyPaths ((reversedFill over cap trace starts).map Y)) (applyPaths ((reversedIndex trace).map Y)) _ side).trans ?_
  cases side with
  | false =>
    exact (congrArg (fun map => map.thenMap (applyPaths ((reversedFill over cap trace starts).map Y)))
      ((chosen over cap trace starts kan).motion_end f false)).trans
        (congrArg (selected over cap trace starts (P f).apex (kan (P f).apex)).thenMap
          ((reversedFill over cap trace starts).preserves f).symm)
  | true =>
    exact congrArg (fun map => map.thenMap (applyPaths ((reversedFill over cap trace starts).map Y)))
      ((chosen over cap trace starts kan).motion_end f true)

end
end NatCubical.Glue.Sections.SignatureNativePrefixFillerEvaluationComparisons
