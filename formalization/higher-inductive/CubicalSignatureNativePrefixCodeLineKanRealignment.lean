import CubicalSignatureNativeSignedKanRealignment
import CubicalSignatureNativePrefixCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineKanRealignment

open SignatureIdentityCompiler (Context)

universe u

noncomputable section

section Matching

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone)
open SignatureNativePrefixCodeLinePairPullback (Operations comparison prescribed)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCylinders (signed)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)

universe x y

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y Z : Model ends}
  (a : Arrow X Z) (b : Arrow Y Z) (cone : Pullback (D := C) a.native.old b.native.old)
  (chosen : Kan Cofibrations.original (matchingMap b.native))
  (arityCone : AtPullback S cone) (earlier : ∀ side, EndpointCone a b cone side)

private abbrev ordinary := SignatureNativePrefixCodeLinePairPullback.whole a b cone chosen

/-- The actual matched whole family gets strict chosen endpoint operations
    on its original pair of signed restrictions. -/
def operations : Operations a b cone chosen arityCone earlier where
  kan := kan (ordinary a b cone chosen).family (prescribed a b cone) (comparison a b cone chosen arityCone earlier)
  ends_exact side :=
    atEnd (ordinary a b cone chosen).family (prescribed a b cone) (comparison a b cone chosen arityCone earlier) side

end Matching

section Prefix

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue
  (EndpointSupport Repairs matchingCone markedCone matchingEndpoints markedEndpoints)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)

variable {B : Context.{u}} (prior : Prefix B) {S : Shape prior.paths} (ends : Bool → Endpoint S)
  (arity : prior.Supported S) (support : ∀ side, EndpointSupport prior (ends side))

/-- Both chosen native matching cones admit the synthesized repair.
    Neither the original selected endpoint Kan nor the original marked
    pullback request is changed. -/
def repairs : Repairs prior ends arity support where
  matching a b fib :=
    operations a b (matchingCone prior a b fib) fib.2 (arity a.native.old b.native.old fib.1)
      (matchingEndpoints prior support a b fib)
  marked a b mark :=
    operations a b (markedCone prior a b mark) (Classical.choice mark.2).kan
      (markedSupport prior S arity a.native.old b.native.old mark.1)
      (markedEndpoints prior support a b mark)

end Prefix

section Source

open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativePrefixCodeLineCertificates (PathRequirements arity matching compile)
open SignatureNativeCheckedMixedTelescope (Checked lineEnds lineBind)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (low : CodeDerivation host site first) (high : CodeDerivation host site last)
  (lowLeaves : low.LeafMotions) (highLeaves : high.LeafMotions)
  (lowInputs : Requirements low lowLeaves) (highInputs : Requirements high highLeaves)
  (lowPaths : PathRequirements low) (highPaths : PathRequirements high)

/-- Compile both actual written endpoints with the synthesized signed Kan
    operations on the ordinary and marked native pullbacks. -/
def checkedLine : Endpoints P (lineEnds low.evaluate high.evaluate) :=
  compile low high lowLeaves highLeaves lowInputs highInputs lowPaths highPaths
    (repairs P (lineEnds low.evaluate high.evaluate) (arity (site := site))
      (matching low high lowLeaves highLeaves lowInputs highInputs))

def checkedTape :
    Checked host site [.codeIdentity first last]
      (lineBind (checkedLine low high lowLeaves highLeaves lowInputs highInputs lowPaths highPaths)) :=
  .line low high (checkedLine low high lowLeaves highLeaves lowInputs highInputs lowPaths highPaths) (.nil _)

end Source

section DeclaredExample

open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativeCheckedMixedTelescope (Checked lineHeader lineBind)

variable {B : Context.{u}} {P : Prefix B} (host : Host.{u}) {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev older := (CodeDerivation.fresh (host := host) (P := P) site).retainUniverse
private abbrev newer := CodeDerivation.fresh (host := host) (P := P.adjoinUniverse site.input) (freshSite site)
private abbrev laterPrefix := (P.adjoinUniverse site.input).adjoinUniverse (freshSite site).input
private abbrev line := checkedLine (newer host site) (older host site)
  PUnit.unit PUnit.unit PUnit.unit PUnit.unit True.intro True.intro

/-- Two independently chosen native universes followed by a checked line
    with distinct retained lexical endpoints. -/
def twoUniversesAndLine :
    Checked host site [.typeUniverse, .typeUniverse, .codeIdentity (.variable 0) (.variable 1)]
      (lineBind (line host site)) :=
  .sort (.sort (.line (newer host site) (older host site) (line host site) (.nil _)))

theorem twoUniversesAndLine_checks :
    checkSignature host scope [.typeUniverse, .typeUniverse, .codeIdentity (.variable 0) (.variable 1)] =
      some (((scope.bind .universeType).bind .universeType).bind
        (lineHeader (old := laterPrefix site) (site := freshSite (freshSite site))
          (newer host site).evaluate (older host site).evaluate).type) :=
  (twoUniversesAndLine host site).checks

end DeclaredExample

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineKanRealignment
