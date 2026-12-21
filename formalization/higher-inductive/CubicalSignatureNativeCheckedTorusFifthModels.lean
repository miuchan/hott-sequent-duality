import CubicalSignatureNativeCheckedTorusFifthLocal
import CubicalSignatureNativeCheckedTorusWedge
import CubicalSignatureNativeTorusDeclaredRelationCoherence

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed declaration checkedSite scope_exact universe_endpoint admitted)
open SignatureNativeCheckedTorus (prefixRead)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusReachedSite (chart)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativePrefixGuardedFieldReference (retained retained_family)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap ambientLift)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u x y

noncomputable section

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

private theorem name_through {A S T : Context.{u}} (chart : Map A S)
    (forget : Map S T) (prior : Map A T) (before : Map T russellUniverse.{u})
    (after : Map S russellUniverse.{u}) (weakens : after = forget.thenMap before)
    (drops : chart.thenMap forget = prior) :
    chart.thenMap after = prior.thenMap before :=
  (congrArg chart.thenMap weakens).trans (congrArg (fun (map : Map A T) => map.thenMap before) drops)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private abbrev Models := (installed site host converts).models.Obj

variable (X : Models site host converts)

private abbrev prev := SignatureNativeCheckedTorusPrefix.universeRead site host converts
private abbrev formed := SignatureNativePrefixGuardedEndpointSource.formed
  (SignatureNativeCheckedTorusPrefix.loopCode site host converts)

private theorem previous_domain : ∃ found, RawTerm.code host
    (SignatureNativePrefixGuardedEndpointSource.finish (SignatureNativeCheckedTorusPrefix.loopCode site host converts))
    (.variable 3) = some found ∧
    found.name = (SignatureKaposiKovacsDisplayedTelescope.baseProjection (formed site host converts)).thenMap
      (prev site host converts).code.name :=
  (SignatureKaposiKovacsDisplayedLocalCodes.ScopeWeakening.bind _ (formed site host converts)).variable_code
    (prev site host converts).checked

private theorem model_family : (prev site host converts).endpoint.family X.old = (display site host converts X).family :=
  (congrArg (fun ep => ep.family X.old) (universe_endpoint site host converts)).trans
    (SignatureNativeCheckedLoopDisplays.displayed site host X.old.old)

abbrev actualChart := (SignatureNativeCheckedTorusPrefix.finish site host converts).chart X

/-- Transport the original four-slot reader into the compiler's
    native finish scope. The scope equality is the checked telescope's. -/
def checkedReader : SignatureNativeTorusCompositeSource.PrefixRead host
    (SignatureNativePrefixGuardedEndpointSource.finish (SignatureNativeCheckedTorusPrefix.loopCode site host converts)) :=
  (scope_exact site host converts).symm ▸ prefixRead scope host

/-- The stored universe at a varying native model is exactly the
    reindexing of the original fourth-scope Russell family. -/
theorem chosen_family :
    (Russell.decodeFibrant (checkedReader site host converts).domain.name).reindex (actualChart site host converts X) =
      (display site host converts X).family := by
  obtain ⟨stored, found, weakens⟩ := previous_domain site host converts
  have parsed := congrArg Term.name (Option.some.inj ((checkedReader site host converts).domainAt.symm.trans found))
  have drops := SignatureNativePrefixGuardedEndpointSource.bind_old (declaration site host converts) X
  have name := name_through (actualChart site host converts X) _ _ (prev site host converts).code.name
    (checkedReader site host converts).domain.name (parsed.trans weakens) drops
  exact (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant name).trans (((prev site host converts).decodes X.old).symm.trans
      (model_family site host converts X)))

/-- The actual chosen native total reads in the original four-slot
    decoder over the actual reached arity chart. -/
abbrev lexical := ambientMap (Russell.decodeFibrant (checkedReader site host converts).domain.name)
  (display site host converts X).family (actualChart site host converts X) (chosen_family site host converts X)

abbrev lift := ambientLift (Russell.decodeFibrant (checkedReader site host converts).domain.name)
  (display site host converts X).family (actualChart site host converts X) (chosen_family site host converts X)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthModels
