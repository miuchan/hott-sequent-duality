import CubicalSignatureNativeRaisedStructuralComparisons
import CubicalSignatureNativeRawBoundaryReindex

namespace NatCubical.Glue.Sections.SignatureNativeRaisedRawBoundarySubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart composeChart)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch ParameterMatch comparisonChart guardChart faceUp result_matches)
open SignatureNativeRaisedStructuralComparisons (composition_reads)
open SignatureNativePrefixRecursiveCellTower (Endofunctor Move)
open SignatureNativePrefixRawArityMonos (Comparison compatible)
open SignatureNativeWrittenBinderCharts (resultComparison)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeRawBoundaryExpressions (under thenMap compatibleLeft compatibleRight)
open SignatureNativeRawSubstitutionExpressions (pair restrict comparison_ext)
open SignatureNativeRawBoundaryReindex (guardCut)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeGuardedCellFilling (pullFace)

universe u

noncomputable section

variable {A : Context.{u}}

section Compose

variable {F G H : Endofunctor A} {F' G' H' : Endofunctor (raised A)}
  {before : Chart F F'} {middle : Chart G G'} {after : Chart H H'}
  {first : Comparison F G} {first' : Comparison F' G'}
  {next : Comparison G H} {next' : Comparison G' H'}

/-- Compose the very substitutions of the original raw boundary
compiler. The two whole readback squares paste strictly. -/
theorem then_reads (firstReads : ComparisonMatch before middle first first')
    (nextReads : ComparisonMatch middle after next next') :
    ComparisonMatch before after (thenMap first next) (thenMap first' next') :=
  composition_reads firstReads nextReads

end Compose

section Under

variable {I F G : Endofunctor A} {I' F' G' : Endofunctor (raised A)}
  (inner : Chart I I') {before : Chart F F'} {after : Chart G G'}
  {comparison : Comparison F G} {comparison' : Comparison F' G'}

/-- Substituting the actual generated inner arity into a raw boundary
commutes with promotion. Its entire inner carrier is retained, rather
than substituting only an index or chosen vertex. -/
theorem under_reads (agrees : ComparisonMatch before after comparison comparison') :
    ComparisonMatch (composeChart inner before) (composeChart inner after)
      (under I comparison) (under I' comparison') := by
  intro X
  change (before.name (I.obj X)).thenDo
      ((F'.map (inner.name X)).thenDo (comparison'.value (I'.obj (raiseObject X)))) =
    (raiseMove (comparison.value (I.obj X))).thenDo
      ((after.name (I.obj X)).thenDo (G'.map (inner.name X)))
  rw [← comparison'.natural (inner.name X)]
  change ((before.name (I.obj X)).thenDo (comparison'.value (raiseObject (I.obj X)))).thenDo
      (G'.map (inner.name X)) = _
  rw [agrees]
  rfl

end Under

section Pair

variable {F L R D : Endofunctor A} {F' L' R' D' : Endofunctor (raised A)}
  {before : Chart F F'} {leftChart : Chart L L'} {rightChart : Chart R R'} {common : Chart D D'}
  {left : Comparison L D} {left' : Comparison L' D'}
  {right : Comparison R D} {right' : Comparison R' D'}
  (leftReads : ComparisonMatch leftChart common left left')
  (rightReads : ComparisonMatch rightChart common right right')

private abbrev pairChart := comparisonChart leftChart common rightChart left right left' right' leftReads rightReads

theorem compatibleLeft_reads :
    ComparisonMatch (pairChart leftReads rightReads) leftChart (compatibleLeft left right) (compatibleLeft left' right') :=
  fun _ => rfl

theorem compatibleRight_reads :
    ComparisonMatch (pairChart leftReads rightReads) rightChart (compatibleRight left right) (compatibleRight left' right') :=
  fun _ => rfl

/-- Read the actual dependent pair of original raw arguments. Once its
typed equality over the common comparison is available above, no
further equation on the whole paired value is needed. -/
theorem pair_reads {prior : Comparison F L} {prior' : Comparison F' L'}
    {operand : Comparison F R} {operand' : Comparison F' R'}
    (priorReads : ComparisonMatch before leftChart prior prior')
    (operandReads : ComparisonMatch before rightChart operand operand')
    (agrees : thenMap prior left = thenMap operand right)
    (agrees' : thenMap prior' left' = thenMap operand' right') :
    ComparisonMatch before (pairChart leftReads rightReads)
      (pair left right prior operand agrees) (pair left' right' prior' operand' agrees') := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (congrArg (fun move => move.val.apply point) (priorReads X))
    (congrArg (fun move => move.val.apply point) (operandReads X)))

end Pair

section ResultPair

variable {F L R : Endofunctor A} {F' L' R' : Endofunctor (raised A)}

private theorem over_result {B : Context.{u}} {F L R : Endofunctor B} (left : Comparison F L) (right : Comparison F R) :
    thenMap left (resultComparison L) = thenMap right (resultComparison R) :=
  comparison_ext fun X => Subtype.ext ((left.value X).property.trans (right.value X).property.symm)

/-- For raw dependent pairing over the declared result index, the
common comparison equation follows from the original slice types. -/
def pairAtResult (left : Comparison F L) (right : Comparison F R) :
    Comparison F (compatible (resultComparison L) (resultComparison R)) :=
  pair (resultComparison L) (resultComparison R) left right (over_result left right)

/-- The higher pair over the actual result requires no extra higher
equality witness, since both already preserve that result. -/
theorem pairAtResult_reads {source : Chart F F'} {leftChart : Chart L L'} {rightChart : Chart R R'}
    {left : Comparison F L} {left' : Comparison F' L'} {right : Comparison F R} {right' : Comparison F' R'}
    (leftReads : ComparisonMatch source leftChart left left') (rightReads : ComparisonMatch source rightChart right right') :
    ComparisonMatch source
      (comparisonChart leftChart (SignatureNativeRaisedStructuralCharts.fixed ⟨A, Map.identityMap A⟩) rightChart
        (resultComparison L) (resultComparison R) (resultComparison L') (resultComparison R')
        (result_matches leftChart) (result_matches rightChart))
      (pairAtResult left right) (pairAtResult left' right') :=
  pair_reads (result_matches leftChart) (result_matches rightChart) leftReads rightReads (over_result left right)
    (over_result left' right')

end ResultPair

section Guard

variable {F G : Endofunctor A} {F' G' : Endofunctor (raised A)}
  {before : Chart F F'} {after : Chart G G'} {K Q : Context.{u}}
  {old : Parameter F K} {new : Parameter G Q}
  {old' : Parameter F' (raised K)} {new' : Parameter G' (raised Q)}
  (oldReads : ParameterMatch before old old') (newReads : ParameterMatch after new new')
  {cut : Comparison F G} {cut' : Comparison F' G'}
  (cutReads : ComparisonMatch before after cut cut')

include cutReads

/-- Promotion commutes with restricting the original raw cut to its
actual written source and target guards. -/
theorem restrict_reads (source : Guard K) (target : Guard Q)
    (preserve : ∀ X {d} (point : (F.obj X).total.At d), source.Holds ((old.map X).apply point) →
      target.Holds ((new.map X).apply ((cut.value X).val.apply point)))
    (preserve' : ∀ X {d} (point : (F'.obj X).total.At d), (faceUp source).Holds ((old'.map X).apply point) →
      (faceUp target).Holds ((new'.map X).apply ((cut'.value X).val.apply point))) :
    ComparisonMatch (guardChart before old old' oldReads source) (guardChart after new new' newReads target)
      (restrict cut old new source target preserve) (restrict cut' old' new' (faceUp source) (faceUp target) preserve') := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (congrArg (fun move => move.val.apply ⟨point.down.val⟩) (cutReads X))

/-- Specialize the guarded cut along the actual substituted external
profile. The promoted guard is the pullback by that same raised map. -/
theorem guardCut_reads (profile : Map K Q) (face : Guard Q)
    (square : ∀ X, (cut.value X).val.thenMap (new.map X) = (old.map X).thenMap profile)
    (square' : ∀ X, (cut'.value X).val.thenMap (new'.map X) = (old'.map X).thenMap (raisedMap profile)) :
    ComparisonMatch (guardChart before old old' oldReads (pullFace face profile)) (guardChart after new new' newReads face)
      (guardCut cut old new profile square face) (guardCut cut' old' new' (raisedMap profile) square' (faceUp face)) := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (congrArg (fun move => move.val.apply ⟨point.down.val⟩) (cutReads X))

end Guard

end
end NatCubical.Glue.Sections.SignatureNativeRaisedRawBoundarySubstitution
