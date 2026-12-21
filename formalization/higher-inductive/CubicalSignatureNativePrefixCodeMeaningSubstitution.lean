import CubicalSignatureNativePrefixInfinitaryCodeSemantics
import CubicalSignatureNativePrefixTermExpressions
import CubicalSignatureNativePrefixUniverseSource

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeMeaningSubstitution

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixUniverseSource (bind universeEntry reads_universe reads_old)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Substitution

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope target : Scope.{u}}
  {site : Site P.paths scope} {into : Site P.paths target} {source written : RawTerm}
  (prior : Meaning host into source) (sub : Substitution site into)
  {code : Term scope.total russellUniverse.{u}}
  (checked : RawTerm.code host scope written = some code)
  (compatibility : code.name = sub.lexical.thenMap prior.code.name)

abbrev earlierEndpoint : Endpoint site.input :=
  SignatureNativePrefixCodeLineEndpointSubstitution.reindex prior.endpoint sub.arity

include compatibility in
theorem substituted_names (X : P.models.Obj) :
    ((earlierEndpoint prior sub).family X).classify = (site.chart X).thenMap code.name :=
  (SignatureNativeCodeLineGeometry.classify_reindex (prior.endpoint.family X) (sub.arity.map X)).trans
    ((congrArg (sub.arity.map X).thenMap (Russell.classify_decodeFibrant _)).trans
      ((congrArg (fun chart => chart.thenMap prior.code.name) (sub.chart X)).symm.trans
        (congrArg (site.chart X).thenMap compatibility.symm)))

/-- Pull the original interpreted code along the evaluated substitution.
    Its strict maps are the actual Cartesian lifts of the earlier maps. -/
def along : Meaning host site written :=
  ⟨code, checked, Action.ofEndpoint site (earlierEndpoint prior sub) (substituted_names prior sub compatibility)⟩

theorem along_endpoint :
    (along prior sub checked compatibility).endpoint = earlierEndpoint prior sub :=
  Action.ofEndpoint_exact site (earlierEndpoint prior sub) (substituted_names prior sub compatibility)

theorem along_paths (exact : ExactPaths prior.endpoint) : ExactPaths (along prior sub checked compatibility).endpoint :=
  (along_endpoint prior sub checked compatibility).symm ▸
    SignatureNativePrefixCodeLineEndpointSubstitution.exactPaths prior.endpoint sub.arity exact

section Variable

variable (slot : Nat) (body : Meaning host into (.variable slot))
  (weakens : ScopeWeakening target scope) (fits : weakens.map = sub.lexical)

include fits in
private theorem shifted :
    ∃ moved, RawTerm.code host scope (.variable (slot + weakens.offset)) = some moved ∧
      moved.name = sub.lexical.thenMap body.code.name := by
  obtain ⟨moved, check, name⟩ := weakens.variable_code body.checked
  exact ⟨moved, check, name.trans (congrArg (fun map => map.thenMap body.code.name) fits)⟩

/-- A retained written variable is read through its actual lexical offset,
    and inherits the old action on the evaluated retained arity. -/
def shiftVariable : Meaning host site (.variable (slot + weakens.offset)) :=
  let found := Classical.choose_spec (shifted sub slot body weakens fits)
  along body sub found.1 found.2

theorem shiftVariable_endpoint :
    (shiftVariable sub slot body weakens fits).endpoint = earlierEndpoint body sub :=
  let found := Classical.choose_spec (shifted sub slot body weakens fits)
  along_endpoint body sub found.1 found.2

end Variable
end Substitution

section Universe

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (host : Host.{u}) (site : Site P scope)

abbrev freshSite := bind site

/-- The fresh universe selects the actual declared family and fibre map
    in the extended native model. -/
def freshEndpoint : Endpoint (freshSite site).input where
  family X := X.family
  change f := f.value
  map_id _ := rfl
  map_comp _ _ := rfl

def freshUniverse : Meaning host (freshSite site) (.variable 0) :=
  ⟨(universeEntry (scope := scope)).code, (universeEntry (scope := scope)).read host,
    Action.ofEndpoint (freshSite site) (freshEndpoint site) (fun X => (reads_universe site X).symm)⟩

theorem freshUniverse_endpoint : (freshUniverse host site).endpoint = freshEndpoint site :=
  Action.ofEndpoint_exact (freshSite site) (freshEndpoint site) (fun X => (reads_universe site X).symm)

theorem freshUniverse_paths : ExactPaths (freshUniverse host site).endpoint :=
  (freshUniverse_endpoint host site).symm ▸
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {host site} {slot : Nat} (older : Meaning host site (.variable slot))

private theorem retained_read :
    ∃ code : Term (scope.bind .universeType).total russellUniverse.{u},
      RawTerm.code host (scope.bind .universeType) (.variable (slot + 1)) = some code ∧
      code.name = (baseProjection (scope := scope) .universeType).thenMap older.code.name :=
  (ScopeWeakening.bind scope .universeType).variable_code older.checked

private def olderEndpoint : Endpoint (freshSite site).input where
  family X := older.endpoint.family X.old
  change f := older.endpoint.change f.old
  map_id X := older.endpoint.map_id X.old
  map_comp f g := older.endpoint.map_comp f.old g.old

private theorem present {code : Term (scope.bind .universeType).total russellUniverse.{u}}
    (name : code.name = (baseProjection (scope := scope) .universeType).thenMap older.code.name)
    (X : SignatureNativePrefixUniverseModels.Model site.input) :
    ((olderEndpoint older).family X).classify = ((freshSite site).chart X).thenMap code.name :=
  (Russell.classify_decodeFibrant _).trans
    ((congrArg (fun atSite => atSite.thenMap older.code.name) (reads_old site X)).symm.trans
      (congrArg ((freshSite site).chart X).thenMap name.symm))

/-- Earlier universe variables survive an actual extension by a further
    universe. The recovered lexical offset uses the old variable's own check. -/
def retainUniverse : Meaning host (freshSite site) (.variable (slot + 1)) :=
  let accepted := Classical.choose_spec (retained_read older)
  ⟨Classical.choose (retained_read older), accepted.1,
    Action.ofEndpoint (freshSite site) (olderEndpoint older) (present older accepted.2)⟩

theorem retainUniverse_endpoint : (retainUniverse older).endpoint = olderEndpoint older :=
  let accepted := Classical.choose_spec (retained_read older)
  Action.ofEndpoint_exact (freshSite site) (olderEndpoint older) (present older accepted.2)

theorem retainUniverse_paths (paths : ExactPaths older.endpoint) : ExactPaths (retainUniverse older).endpoint :=
  (retainUniverse_endpoint older).symm ▸
    ⟨fun f => paths.family f.old, fun f => paths.lower f.old, fun f => paths.upper f.old, fun f => paths.graph f.old⟩

end Universe
end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeMeaningSubstitution
