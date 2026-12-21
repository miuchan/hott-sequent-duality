import CubicalSignatureCubicalSingularProducts
import CubicalSignatureNativePrefixLexicalSites

namespace NatCubical.Glue.Sections.SignatureNativeExternalSingularProduct

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureCubicalElementsAdjunction (elements elementMap)
open SignatureCubicalSingularProducts (source target comparison comparison_over)
open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (domain : Fibrant.{u+1,u} scope.base)
  (model : P.models.Obj)

/-- The actual projection installed by the original external binder.
    Its source is the original opened arity, with no change of slots. -/
def parameter :
    Map ((site.externalBinder domain).input.space model) (site.input.space model) :=
  (oldInput site.parameter domain).map model

variable {E : Simplicial.{u+1}}
  (q : Simplicial.Map E (elements ((site.externalBinder domain).input.space model)))

/-- For a simplicial family represented by its relative singular
    display, the native small-external binder's dependent product
    agrees strictly with the corresponding simplicial product. -/
def externalProduct : Iso (source (parameter site domain model) q).total
    (target (parameter site domain model) q).total :=
  comparison (parameter site domain model) q

theorem externalProduct_over :
    (externalProduct site domain model q).forward.thenMap (target (parameter site domain model) q).project =
      (source (parameter site domain model) q).project :=
  comparison_over (parameter site domain model) q

end
end NatCubical.Glue.Sections.SignatureNativeExternalSingularProduct
