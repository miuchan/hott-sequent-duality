import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignatureNativePrefixGeneratedUniformity

namespace NatCubical.Glue.Sections.SignatureNativeMixedRecipeUniformity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism projection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Positive Opening Checked)
open SignatureNativePrefixGeneratedUniformity (Native)
open SignatureNativePrefixCompatibleUniformity (decodedUniform externalBindUniform)
open SignatureNativePrefixRelativeInputUniformity (identityUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}
  {X Y : P.models.Obj} (f : P.models.Hom X Y) (base : Native (carrier := P.carrier) f)

namespace Positive

variable {scope : Scope.{u}} {site : Site P.paths scope} {written : SignatureKaposiKovacsSyntax.RawTerm}
  {code : SignatureSurface.Term scope.total russellUniverse.{u}}

/-- A checked positive argument opens either the actual native matching
    fibre or the complete two-ended relative identity input over it. -/
def uniform (input : Positive host site written code)
    (previous : UniformFillers (over := site.input.change f) Cofibrations.original) :
    UniformFillers (over := input.opened.input.change f) Cofibrations.original := by
  cases input with
  | fibre read => exact decodedUniform f read.index previous base.relative
  | relative read lower upper =>
    let ends := SignatureNativePrefixSourceIdentity.ends read lower upper
    have typed : ∀ side, (ends side).thenMap (projection P.paths) = read.index :=
      fun side => Morphism.ext (funext fun W => SignatureNativePrefixSourceIdentity.typed read lower upper W side)
    exact identityUniform (projection P.paths) f read.index ends typed previous base.relative

end Positive

namespace Opening

/-- Follow the compiler's actual binder derivation. Mixed positive and
    external binders require no independent test on an intermediate arity. -/
def uniform :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    Opening host P recipe site last atLast → UniformFillers (over := site.input.change f) Cofibrations.original →
      UniformFillers (over := atLast.input.change f) Cofibrations.original
  | _, _, _, _, _, _, _, _, _, _, .done _ _, source => source
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ input inner, source =>
      uniform inner (Positive.uniform f base input source)
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ inner, source =>
      uniform inner (externalBindUniform f site.parameter domain source)

end Opening

variable {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

/-- A marked native strict map carries chosen uniform lifts on the actual
    terminal arity returned by the checked mixed binder compiler. -/
def computed_arity (compiled : Checked (host := host) site written)
    (source : UniformFillers (over := site.input.change f) Cofibrations.original) :
    UniformFillers (over := compiled.result.atLast.input.change f) Cofibrations.original :=
  Opening.uniform f base compiled.result.opening source

end
end NatCubical.Glue.Sections.SignatureNativeMixedRecipeUniformity
