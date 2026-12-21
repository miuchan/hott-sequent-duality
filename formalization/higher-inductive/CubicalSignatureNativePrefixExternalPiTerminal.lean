import CubicalSignatureNativePrefixExternalPiPathInverse
import CubicalSignatureNativePrefixDecodedDeclarationCertificates
import CubicalSignatureNativePrefixMemberIdentityTerminal

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiTerminal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExternalEndpointArguments (opened readOpened)
open SignatureNativePrefixExternalPiPathProbes (Arg Body Compact)
open SignatureNativePrefixExternalPiMotions (productMotions)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong toTerminalFibres)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePointedRoofs (unitFamily)
open DependentProduct (Section)
open SmallDisplayedProducts (encodeMap decodeMap decodeMap_encodeMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Singleton

variable {A I : Context.{u}} (body : Fibrant.{u+1,u} I)

def unit (known : body = unitFamily I) : SingletonAlong body.family.projection (Map.identityMap I) := by
  cases known
  refine ⟨fun point => ⟨⟨point, PUnit.unit⟩, rfl⟩, ?_⟩
  rintro d point ⟨first, ⟨⟩⟩ ⟨next, ⟨⟩⟩ atFirst atNext
  exact Sigma.ext (atFirst.trans atNext.symm) HEq.rfl

variable (fibre : SingletonAlong body.family.projection (Map.identityMap I)) (read : Map A I)

private abbrev lifted := body.family.reindexLift read

/-- A singleton in each strict fibre stays a singleton in the literal
    pullback, independently of the chosen Kan operations. -/
def reindex : SingletonAlong (body.reindex read).family.projection (Map.identityMap A) where
  chosen point :=
    let known := fibre.chosen (read.apply point)
    ⟨(lifted body read).lift point known.val known.property,
      (lifted body read).lift_parameter point known.val known.property⟩
  thin := by
    intro d point first next left right
    apply (lifted body read).ext (left.trans right.symm)
    exact fibre.thin (read.apply point)
      (((body.family.reindexFamilyMap read).over _).trans (congrArg read.apply left))
      (((body.family.reindexFamilyMap read).over _).trans (congrArg read.apply right))

end Singleton

section Product

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) (X : C.Obj)
  (fibre : SingletonAlong (body.family X).family.projection (Map.identityMap ((opened site domain).input.space X)))

private abbrev upperFibre : SingletonAlong (Body site domain body X).projection
    (Map.identityMap (Arg site domain X).total) :=
  reindex (body.family X) fibre (readOpened site domain X)

private def sectionAt {d : Nat} (parameter : (site.input.space X).At d) :
    Section (Arg site domain X).projection (Body site domain body X).projection parameter where
  apply _ arg _ := ((upperFibre site domain body X fibre).chosen arg).val
  atArgument _ arg _ := ((upperFibre site domain body X fibre).chosen arg).property
  natural _ arg _ next _ := (upperFibre site domain body X fibre).sectionMap.natural arg next
  congruent _ _ _ _ := rfl

/-- At each exterior cube the actual compact product has the unique
    function obtained by using the unique body value at every argument. -/
def compactSingleton : SingletonAlong ((Compact site domain body).family X).family.projection
    (Map.identityMap (site.input.space X)) where
  chosen parameter := ⟨(decodeMap (Arg site domain X) (Body site domain body X)).apply
    ⟨parameter, sectionAt site domain body X fibre parameter⟩, rfl⟩
  thin := by
    intro d parameter first next atFirst atNext
    let encode := encodeMap (Arg site domain X) (Body site domain body X)
    let decode := decodeMap (Arg site domain X) (Body site domain body X)
    have sameBase : (encode.apply first).1 = (encode.apply next).1 := atFirst.trans atNext.symm
    have sameValue : encode.apply first = encode.apply next := by
      refine Sigma.ext sameBase (Section.dependent_ext sameBase ?_)
      intro e sub arg onFirst onNext
      exact (upperFibre site domain body X fibre).thin arg
        ((encode.apply first).2.atArgument sub arg onFirst)
        ((encode.apply next).2.atArgument sub arg onNext)
    exact (decodeMap_encodeMap _ _ first).symm.trans
      ((congrArg decode.apply sameValue).trans (decodeMap_encodeMap _ _ next))

end Product

section Declaration

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope}
  {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {written : RawTerm}
  (selected : host.external.type scope.base token = some domain)
  (body : Meaning host (opened site domain) written) (motion : Motions body.endpoint)

def productSingleton (X : P.models.Obj)
    (fibre : SingletonAlong (body.endpoint.family X).family.projection
      (Map.identityMap ((opened site domain).input.space X))) :
    SingletonAlong ((product selected body).endpoint.family X).family.projection (Map.identityMap (site.input.space X)) :=
  (product_endpoint selected body).symm ▸ compactSingleton site domain body.endpoint X fibre

private def moveNaming {S : Shape P.paths} {first next : Endpoint S} (same : first = next)
    (moves : Motions first) (named : Naming first moves) : Naming next (same ▸ moves) := by
  cases same
  exact named

/-- A checked external product inherits full native path naming and
    terminal fibres from its body. Only its own matching pullback law is
    needed to install the original decoded declaration at any guard. -/
def declaration (bodyCertificate : Certificate (P := P) body.endpoint motion)
    (support : EndpointSupport P (product selected body).endpoint)
    (boundary : Boundary (product selected body) (productMotions selected body motion)) :
    Declaration (product selected body) (productMotions selected body motion) boundary where
  naming := moveNaming (product_endpoint selected body).symm _
    (SignatureNativePrefixExternalPiPathInverse.naming site domain body.endpoint motion bodyCertificate.naming)
  fibres := toTerminalFibres boundary.rule P.terminal.obj
    (productSingleton selected body P.terminal.obj (unit _ bodyCertificate.terminal))
  support := support

end Declaration

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiTerminal
