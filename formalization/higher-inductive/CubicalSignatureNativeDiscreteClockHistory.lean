import CubicalSignatureNativeDiscreteClockUniformity

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteClockHistory

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeMixedCheckedClockHistory (History)
open SignatureNativeStationaryGraphReceipts (labelArrow labelHistoryReceipts)
open SignatureNativeDiscreteClockObstruction (GraphFill)
open SignatureNativeDiscreteClockUniformity (uniformOfBijective)
open SignatureNativeClockPrescriptionForPaths (cofibrations)
open SignatureNativeUniverseMappingPaths (trajectory readTriples)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open DependentProduct (ArgumentSection)

universe u

noncomputable section

set_option maxHeartbeats 1200000

private abbrev P (B : Context.{u}) := Prefix.native B
private abbrev E (B : Context.{u}) := native (P B).paths

/-- Start at the actual native index expression. The lexical context
    initially retains only the original parameters of the native model. -/
def indexSite (B : Context.{u}) : Site (P B).paths (Scope.empty B) where
  input := indices (P B).paths
  generated := .index
  parameter := {
    map X := X.index.family.projection
    natural f := Map.equal_of_apply_eq fun point => (f.index.over point).symm
    preserves f := Map.equal_of_apply_eq fun point =>
      (((trajectory f.index).lineAt ((readTriples f.index).value.apply point)).trans
        (congrArg (B.restrict · CubeSub.weaken) ((readTriples f.index).over point))).symm }
  chart X := X.index.family.projection
  over _ := rfl

variable {B : Context.{u}} {I J : SignatureNativeUniverseRoofs.Model B} {L M : Type u}
  (move : SignatureNativeUniverseRoofs.Arrow I J) (relabel : L → M)
  {host : Host.{u}} {scope : Scope.{u}} {finish : Site (P B).paths scope}
  (history : History host (indexSite B) finish)

private abbrev f := labelArrow move relabel

/-- The original clock fillers suffice at the actual index site.
    Every subsequent typed opening obtains its graph lifting receipt
    directly from the discrete labelled target. -/
def contractedAtIndex (fill : GraphFill move relabel) :=
  History.contractedChoices history (E B).endpoint (E B).motions (f move relabel)
    (ArgumentSection.ofUniform (fill.original move relabel)) fill (labelHistoryReceipts move relabel history)

/-- A bijective labelling supplies the actual anchor and ambient
    uniformity at the original index site and the graph tests at every
    later positive, external or identity opening. -/
def contractedOfBijective (bijective : Function.Injective relabel ∧ Function.Surjective relabel) :=
  contractedAtIndex move relabel history
    (uniformOfBijective move relabel bijective (cofibrations (P B) (f move relabel)))

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteClockHistory
