import CubicalSignatureNativeSpanToLineEvaluation
import CubicalSignatureNativeVariableClockHomotopy
import CubicalSignatureNativeSignedMappingPathFactor
import CubicalSignatureNativeFixedCodeLineHypercovers
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativeSignedLineRefinementInverse

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (Line Move category transportSpan transportMove)
open SignatureNativeCodeLinePullbacks (reindexArrow reindexArrow_then reindexMarked)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeLineVariableClockEvaluation (evaluate)
open SignatureNativeVariableClockHomotopy (evaluateQuasiInverse)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open SignatureNativeUniverseMappingPaths (last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection.Localization (includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

/-- Cancel an actual relative quasi-inverse on the left of a strict
    composite, with both homotopies over the original base. -/
def cancelLeft {B : Context.{u}} {X Y Z : Model B} {a : Arrow X Y} {f : Arrow Y Z}
    (left : QuasiInverse a) (composite : QuasiInverse (a.thenFamily f)) : QuasiInverse f := by
  let undo := composite.inverse.thenFamily a
  exact ⟨undo,
    (left.counit.reverse.post (f.thenFamily undo)).append Y.kan
      (((composite.unit.pre left.inverse).post a).append Y.kan left.counit),
    composite.counit⟩

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : Line ends} (f : Move ends X Y)

private abbrev shift := reindexArrow (intervalDrop A) (transportMove ends f).value
private abbrev lower := reindexArrow (intervalDrop A) ((transportSpan ends Y).leg false)

private theorem lowerTriangle : (shift f).thenFamily (lower (Y := Y)) =
    reindexArrow (intervalDrop A) ((transportSpan ends X).leg false) :=
  (reindexArrow_then (intervalDrop A) (transportMove ends f).value ((transportSpan ends Y).leg false)).symm.trans
    (congrArg (reindexArrow (intervalDrop A)) ((transportMove ends f).commutes false))

private def shiftedQuasiInverse : QuasiInverse (shift f) :=
  QuasiInverse.ofUniformTriangle (f := shift f) (g := lower (Y := Y))
    ((lowerTriangle f).symm ▸ Classical.choice (reindexMarked (intervalDrop A)
      ((transportSpan ends X).leg false) ((transportSpan ends X).cover false)))
    (Classical.choice (reindexMarked (intervalDrop A) ((transportSpan ends Y).leg false)
      ((transportSpan ends Y).cover false)))

/-- Exact evaluation of the whole named clock gives an ambient
    relative homotopy inverse for every strict signed refinement. -/
def quasiInverse : QuasiInverse f.whole :=
  cancelLeft (evaluateQuasiInverse X)
    ((SignatureNativeSpanToLineEvaluation.evaluation_natural f) ▸
      (shiftedQuasiInverse f).thenMap (evaluateQuasiInverse Y))

def lastUniform : UniformFillers (over := (last f.whole).value) Cofibrations.original :=
  (quasiInverse f).lastUniform

/-- Every strict fixed-signed comparison is inverted at the original
    signed-line marks. The supported inverse fixes both signs. -/
def inverse :
    Inverse ((includeMaps (D := category ends) SignatureNativeFixedCodeLineHypercovers.marks).map f) :=
  SignatureNativeSignedMappingPathFactor.inverse f (lastUniform f)

/-- The comparison acts by an actual simplicial homotopy equivalence
    on target roof nerves over any fixed signed source. -/
def roofInverse (source : Line ends) :=
  SignatureRoofPostLocalization.ofInverse (C := category ends) SignatureNativeFixedCodeLineHypercovers.marks
    source (SignatureNativeFixedCodeLineHypercovers.hypercovers ends) f (inverse f)

end
end NatCubical.Glue.Sections.SignatureNativeSignedLineRefinementInverse
