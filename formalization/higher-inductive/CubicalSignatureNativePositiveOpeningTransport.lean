import CubicalSignatureNativeExpandedIntervalProofContinuation
import CubicalSignatureNativePrefixTermExpressions

namespace NatCubical.Glue.Sections.SignatureNativeMixedRecipeCompiler.Positive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
  (binder : Positive host site written code)

/-- Both fibre and relative positive binders use the checked projection
    from their actual opened arity and lexical scope. -/
def substitution : Substitution binder.opened site :=
  ⟨binder.prior, (Russell.decodeFibrant code.name).family.projection, binder.chart_prior⟩

/-- A positive binder adds one recursive variable over the same
    external parameters. -/
noncomputable def scopeChange (scope : Scope.{u}) (code : Term scope.total russellUniverse.{u}) :
    ScopeChange scope (scope.decoded code) where
  base := Map.identityMap scope.base
  rename := weakeningRenaming (ScopeWeakening.decoded scope code)
  parameters := rfl

theorem substitution_lexical : binder.substitution.lexical = (scopeChange scope code).rename.change := rfl

/-- The newly opened scope has the old external parameters at the same
    names, pulled back along the earlier native arity. -/
theorem parameter_prior (X : P.models.Obj) :
    binder.opened.parameter.map X = (binder.prior.map X).thenMap (site.parameter.map X) := by
  cases binder <;> rfl

theorem scopeChange_index (scope : Scope.{u}) (code : Term scope.total russellUniverse.{u}) (slot : Nat) :
    (scopeChange scope code).rename.index slot = slot + 1 := rfl

end
end NatCubical.Glue.Sections.SignatureNativeMixedRecipeCompiler.Positive
