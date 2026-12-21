import CubicalSignatureNativeCheckedMixedTelescope
import CubicalSignatureNativePrefixPointedUniverseFree

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPointedUniverse

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseSource (bind)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration unitTerminal)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint freshUniverse_paths)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointTotals (ofExact projection total)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixGuardedEndpoints (Rule Model category)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativeMixedCodeLineEvaluated (declared)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial nerveContraction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u})

abbrev universePrefix : Prefix B := P.adjoinUniverse site.input
abbrev freshTree := CodeDerivation.fresh (P := P) (host := host) site
private abbrev leaves : (freshTree site host).LeafMotions := PUnit.unit
abbrev motion := (freshTree site host).motions (leaves site host)

abbrev boundary : Boundary (old := universePrefix site) (freshTree site host).evaluate (motion site host) :=
  Boundary.unconstrained (old := universePrefix site) (freshTree site host).evaluate (motion site host)

/-- The checked signature of a universe and a point in it requires no
    user-supplied endpoint or cone evidence. The actual universe supplies it. -/
def declaration : Declaration (old := universePrefix site) (freshTree site host).evaluate (motion site host) (boundary site host) where
  naming := ofExactPaths _ (freshUniverse_paths host site)
  fibres := unitTerminal (boundary site host) <|
    congrArg (fun entry => entry.family (universePrefix site).terminal.obj) (freshUniverse_endpoint host site)
  support :=
    (freshUniverse_endpoint host site).symm ▸ P.universe_total_supported (P.generated_supported site.generated)

abbrev installed := SignatureNativePrefixGuardedEndpointSource.next (declaration site host)
abbrev finish := SignatureNativePrefixGuardedEndpointSource.bind (declaration site host)

def written : List RawType := [.typeUniverse, .decode (.variable 0)]

def telescope : Checked (P := P) (Q := installed site host) host site written (finish site host) :=
  .sort (.field (freshTree site host) (leaves site host) (boundary site host) (declaration site host) (.nil _))

theorem checked :
    checkSignature host scope written =
      some (SignatureNativePrefixGuardedEndpointSource.finish (old := universePrefix site) (freshTree site host).evaluate) :=
  (telescope site host).checks

theorem length : (telescope site host).models.length = 2 :=
  (telescope site host).length

private def pointRule {entry : Endpoint (weaken site.input site.input)} (exact : ExactPaths entry) :
    Rule entry (ofExact entry exact) where
  profile := scope.base
  input := weaken site.input site.input
  parameter := (bind site).parameter
  face := empty scope.base
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

private def initialFor {entry : Endpoint (weaken site.input site.input)}
    (same : entry = declared P site.input) (exact : ExactPaths entry)
    {source : P.models.Obj} (prior : Initial (D := P.models) source) :
    Σ result : Model (pointRule site exact), Initial (D := category (pointRule site exact)) result := by
  cases same
  exact ⟨SignatureNativePrefixPointedUniverseFree.Profile.freeAt P site.input (bind site).parameter source,
    SignatureNativePrefixPointedUniverseFree.Profile.initial P site.input (bind site).parameter prior⟩

/-- The model of the actual raw two-declaration telescope is strictly
    initial over the initial bare model. The free construction chooses
    the pointed unit family for the previously introduced universe. -/
def initial {source : P.models.Obj} (prior : Initial (D := P.models) source) :
    Σ result : (installed site host).models.Obj, Initial (D := (installed site host).models) result :=
  initialFor site (freshUniverse_endpoint host site) (freshUniverse_paths host site) prior

/-- Contract the actual marked-roof nerve of maps out of the checked
    pointed universe to any model of the same evaluated signature. -/
def roofContraction {source : P.models.Obj} (prior : Initial (D := P.models) source)
    (target : (installed site host).models.Obj) :=
  nerveContraction (initial site host prior).2 (installed site host).Marked
    ((installed site host).identityMarked (initial site host prior).1) target

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPointedUniverse
