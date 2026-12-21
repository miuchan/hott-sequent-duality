import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignatureNativePrefixTestArities

namespace NatCubical.Glue.Sections.SignatureNativeMixedRecipeTestArity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixExternalBindings (externalProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Positive Opening Lowered Checked)
open SignatureNativePrefixTestArities (Tests Rules OldTests DisplayFibration Derived Homotopical relativeIdentity preserves)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {test : Tests.{u}} {old : OldTests (C := P.models)}

namespace Positive

variable (rules : Rules test P.paths) (carrier : DisplayFibration test (projection P.paths))
  {scope : Scope.{u}} {site : Site P.paths scope} {written : SignatureKaposiKovacsSyntax.RawTerm}
  {code : SignatureSurface.Term scope.total russellUniverse.{u}}

/-- Both positive binder readings are homotopical arities. Ordinary
    members use the dependent projection, and identity members use the
    compatible two-endpoint corner of that same display. -/
def derived (input : Positive host site written code) (source : Derived test P.paths old site.input) :
    Derived test P.paths old input.opened.input := by
  cases input with
  | fibre read =>
    exact .compatible read.index (projection P.paths) (.inr carrier) source .total .index
  | relative read lower upper =>
    let ends := SignatureNativePrefixSourceIdentity.ends read lower upper
    have typed : ∀ side, (ends side).thenMap (projection P.paths) = read.index :=
      fun side => Morphism.ext (funext fun X => SignatureNativePrefixSourceIdentity.typed read lower upper X side)
    exact relativeIdentity rules (projection P.paths) read.index ends typed carrier source .total .index

end Positive

namespace Opening

/-- Only the actual external domains visited by the native compiler need
    relative test-fibrancy witnesses. -/
def ExternalTests (test : Tests.{u}) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    Opening host P recipe site last atLast → Prop
  | _, _, _, _, _, _, _, _, _, _, .done _ _ => True
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ _ inner => ExternalTests test inner
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) _ _ _ inner =>
      test.relative domain.family.projection ∧ ExternalTests test inner

variable (rules : Rules test P.paths) (carrier : DisplayFibration test (projection P.paths))

/-- The actual computed binder sequence determines the derived arity
    certificate, without a test proof attached to each intermediate site. -/
def derived :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    (steps : Opening host P recipe site last atLast) → ExternalTests test steps →
    Derived test P.paths old site.input → Derived test P.paths old atLast.input
  | _, _, _, _, _, _, _, _, _, _, .done _ _, _, source => source
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ input inner, external, source =>
      derived inner external (Positive.derived rules carrier input source)
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ inner, external, source =>
      derived inner external.2
        (.compatible site.parameter (externalProjection (P := P.paths) domain) (.inr (fun _ => external.1))
          source (.fixed _) (.fixed _))

end Opening

variable (rules : Rules test P.paths) (carrier : DisplayFibration test (projection P.paths))
  (index : Homotopical test old (indices P.paths)) (total : Homotopical test old (totals P.paths))
  {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

include rules carrier index total in
/-- Reaching any successful raw compiler result supplies the preservation
    theorem for its actual terminal argument shape from the binder data. -/
theorem computed_arity (compiled : Checked (host := host) site written)
    (source : Derived test P.paths old site.input)
    (external : Opening.ExternalTests test compiled.result.opening) :
    Homotopical test old compiled.result.atLast.input :=
  preserves rules index total (Opening.derived rules carrier compiled.result.opening external source)

end
end NatCubical.Glue.Sections.SignatureNativeMixedRecipeTestArity
