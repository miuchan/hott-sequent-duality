import CubicalSignatureNativePrefixUniverseShapes
import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureNativeAlgebraFieldMaps

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseSource

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixUniverseModels (Model)
open SignatureNativePrefixUniverseShapes (paths weaken weakenMap weakenGenerated)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope)

/-- Choose an actual varying small family on the compiled arity and
    write its classifier into the original lexical universe binder. -/
def bind : Site (paths site.input) (scope.bind .universeType) where
  input := weaken site.input site.input
  generated := weakenGenerated site.input site.generated
  parameter := weakenMap site.input site.parameter
  chart X := (universeGraph (site.chart X.old) X.family.classify).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters)
    (universeGraph (site.chart X.old) X.family.classify).lift_over).trans (site.over X.old)

theorem binding_checks (host : Host.{u}) :
    RawType.elaborate host scope .typeUniverse = some .universeType := rfl

theorem reads_old (X : Model site.input) :
    ((bind site).chart X).thenMap (baseProjection (scope := scope) .universeType) = site.chart X.old :=
  (universeGraph (site.chart X.old) X.family.classify).lift_over

def universeEntry : CodeEntry (scope.bind .universeType) 0 := CodeEntry.fresh scope

theorem checks_universe_variable (host : Host.{u}) :
    RawTerm.code host (scope.bind .universeType) (.variable 0) = some (universeEntry (scope := scope)).code :=
  (universeEntry (scope := scope)).read host

theorem reads_universe (X : Model site.input) :
    ((bind site).chart X).thenMap (universeEntry (scope := scope)).code.name = X.family.classify :=
  CodeEntry.fresh_name (universeGraph (site.chart X.old) X.family.classify)

/-- Decoding the fresh written variable at the actual chart gives the very
    chosen model family, including its chosen composition. -/
theorem decoded_universe (X : Model site.input) :
    Russell.decodeFibrant (((bind site).chart X).thenMap (universeEntry (scope := scope)).code.name) = X.family := by
  rw [reads_universe]
  exact Russell.decodeFibrant_classify X.family

theorem reads_older_code {slot : Nat} (entry : CodeEntry scope slot) (X : Model site.input) :
    ((bind site).chart X).thenMap (entry.weaken .universeType).code.name =
      (site.chart X.old).thenMap entry.code.name :=
  (congrArg ((bind site).chart X).thenMap (entry.weaken_name .universeType)).trans
    (congrArg (fun map => map.thenMap entry.code.name) (reads_old site X))

section FreshMember

variable (X : Model site.input)

private abbrev writtenCode := (universeEntry (scope := scope)).code
private abbrev decoded := Russell.decodeFibrant (writtenCode (scope := scope)).name

private theorem freshFamily :
    (decoded (scope := scope)).reindex ((bind site).chart X) = X.family :=
  (Russell.decodeFibrant_reindex _ _).trans (decoded_universe site X)

private def changeNamed {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    Map F.family.total G.family.total := same ▸ Map.identityMap _

private theorem changeNamed_over {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    (changeNamed same).thenMap G.family.projection = F.family.projection := by
  cases same
  rfl

private theorem changeNamed_classify {T : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} T} (same : F = G) :
    (changeNamed same).thenMap (Russell.classifyTotal G).value = (Russell.classifyTotal F).value := by
  cases same
  rfl

/-- The chosen new sort itself forms the actual positive argument chart
    for the written fresh universe variable in the following scope. -/
def memberChart :
    Map X.total ((scope.bind TypeForm.universeType).decoded (writtenCode (scope := scope))).total :=
  (changeNamed (freshFamily site X).symm).thenMap
    (((decoded (scope := scope)).family.reindexFamilyMap ((bind site).chart X)).value)

theorem member_chart_base :
    (memberChart site X).thenMap (decoded (scope := scope)).family.projection =
      X.projection.thenMap ((bind site).chart X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let changed := changeNamed (freshFamily site X).symm
  exact (((decoded (scope := scope)).family.reindexFamilyMap ((bind site).chart X)).over (changed.apply point)).trans
    (congrArg ((bind site).chart X).apply
      (congrArg (fun map => map.apply point) (changeNamed_over (freshFamily site X).symm)))

theorem member_chart_payload :
    (memberChart site X).thenMap (Russell.decoded.reindexFamilyMap (writtenCode (scope := scope)).name).value =
      (Russell.classifyTotal X.family).value :=
  let changed := changeNamed (freshFamily site X).symm
  (congrArg changed.thenMap
    (SignatureKaposiKovacsDisplayedPathOverChange.classify_relative
      (writtenCode (scope := scope)).name ((bind site).chart X))).symm.trans
    (changeNamed_classify (freshFamily site X).symm)

end FreshMember

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseSource
