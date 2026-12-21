import CubicalSignatureNativeRigidProfileLines
import CubicalSignatureNativeRelativeProfileComparison
import CubicalSignatureNativeMarkedTransportRowReduction
import CubicalSignatureNativeVaryingMarkedTransportRows

namespace NatCubical.Glue.Sections.SignatureNativeRigidProfileRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeCodeLineFixedFibre (fixedEnds)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeRigidProfileModels (RigidEndpoints evaluated fromSpans intoSpans spanUnit spanUnit_marked span_round)
open SignatureNativeRigidProfileLines (fromLines intoLines lineUnit lineUnit_marked line_round throughSpans)
open SignatureNativeVaryingRigidProfileLines (actionMatchingUniform)
open SignatureNativeRelativeProfileComparison (Chart rowInverse hammockInverse)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (mapMappingSpace)
open BrownDenominators (UniformFillers)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : RigidEndpoints S)

private abbrev endpoints := evaluated E
private abbrev profile := SignatureNativeRigidProfileModels.marks E
private abbrev earlierLines := SignatureNativeVaryingMarkedTransportRows.lineMarks (endpoints E)
private abbrev earlierSpans := SignatureNativeVaryingMarkedTransportRows.spanMarks (endpoints E)
private abbrev originalLines := SignatureNativeMarkedTransportRowLifts.lineMarks (endpoints E)
private abbrev originalSpans := SignatureNativeMarkedTransportRowLifts.spanMarks (endpoints E)

private def coarseLineChart : Chart (earlierLines E) (profile E) where
  read := fromLines E
  install := intoLines E
  keep_read _ mark := mark
  keep_install _ mark := mark
  unit := lineUnit E
  unit_marked X := (lineUnit_marked E X).1
  round := line_round E

private def coarseSpanChart : Chart (earlierSpans E) (profile E) where
  read := fromSpans E
  install := intoSpans E
  keep_read _ mark := mark
  keep_install _ mark := mark
  unit := spanUnit E
  unit_marked X := (spanUnit_marked E X).1
  round := span_round E

/-- The actual coarse classification row compares in every vertical
degree over an arbitrary horizontal shape. Neither the earlier
horizontal arrows nor their endpoint actions need be marked. -/
def coarseRowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map
      (SignatureNativeMarkedTransportRowReduction.onRows (endpoints E) J)) :=
  rowInverse (coarseLineChart E) (coarseSpanChart E) (transport (endpoints E))
    (fun _ mark => mark) (throughSpans E) J

/-- For earlier marks, actual varying signed transport preserves the
full reduced hammock for any actual endpoints in the line category. -/
def coarseHammockInverse (X Y : Model (endpoints E)) :
    Inverse (nativeRealization.functor.map
      (mapMappingSpace (M := earlierLines E) (earlierSpans E) (transport (endpoints E))
        (SignatureNativeVaryingMarkedTransportRows.transport_earlier_marked (endpoints E)) X Y)) :=
  hammockInverse (coarseLineChart E) (coarseSpanChart E) (transport (endpoints E))
    (fun _ mark => mark) (throughSpans E) X Y

/-- The original matching marks require relative uniform fillers for
the actual lower map along earlier marked arrows only. The upper
action has no additional filler premise. -/
abbrev LowerFills :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := SignatureNativeCodeLineTableMatching.matching (E.change false f)) Cofibrations.original

variable (fills : LowerFills E)

private def originalLineChart : Chart (originalLines E) (profile E) where
  read := fromLines E
  install := intoLines E
  keep_read _ mark := mark.1
  keep_install {X Y} f mark := ⟨mark, ⟨actionMatchingUniform
    (ends := fixedEnds (endpoints E) X.old) (target := fixedEnds (endpoints E) Y.old)
    (S.change f.old) (E.change false f.old)
    X.profile Y.profile (fills f.old mark)⟩⟩
  unit := lineUnit E
  unit_marked := lineUnit_marked E
  round := line_round E

private def originalSpanChart : Chart (originalSpans E) (profile E) where
  read := fromSpans E
  install := intoSpans E
  keep_read _ mark := mark.1
  keep_install f mark := ⟨mark, ⟨fills f.old mark⟩⟩
  unit := spanUnit E
  unit_marked := spanUnit_marked E
  round := span_round E

private theorem keep {X Y : Model (endpoints E)} (f : Arrow X Y) (mark : (originalLines E).weak f) :
    (originalSpans E).weak ((transport (endpoints E)).map f) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked (endpoints E) f mark

/-- The original marked varying classification comparison for
vertically rigid endpoint displays varying independently by model and sign. -/
def originalRowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map
      (SignatureMarkedDiagramRows.map J (originalLines E) (originalSpans E) (transport (endpoints E)) (keep E))) :=
  rowInverse (originalLineChart E fills) (originalSpanChart E fills) (transport (endpoints E))
    (keep E) (throughSpans E) J

/-- The original varying transport map induces an equivalence on
the actual original unsaturated reduced hammocks, of every length
and degree. The actual endpoint displays may vary with the earlier
model and can have nontrivial monodromy. -/
def originalHammockInverse (X Y : Model (endpoints E)) :
    Inverse (nativeRealization.functor.map
      (mapMappingSpace (originalSpans E) (transport (endpoints E)) (keep E) X Y)) :=
  hammockInverse (originalLineChart E fills) (originalSpanChart E fills) (transport (endpoints E))
    (keep E) (throughSpans E) X Y

end
end NatCubical.Glue.Sections.SignatureNativeRigidProfileRows
