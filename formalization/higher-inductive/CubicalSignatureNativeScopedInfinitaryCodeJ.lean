import CubicalSignatureNativeResolvedInfinitaryCodeJ
import CubicalSignatureNativeScopedCodeJClosure

namespace NatCubical.Glue.Sections.SignatureNativeScopedInfinitaryCodeJ

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeLocalLexicalFrame (Frame)
open SignatureNativeSequentialArgumentSpine (Refinement)
open SignatureNativeScopedCodeJClosure (ScopedResult)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeSupportedBasedCodeMotive (Universe Center CallPath)
open SignatureNativeSupportedExternalMotive (opened externalProduct)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureNativeResolvedInfinitaryCodeJ (Actual)
open SignatureLexicalChartReindex (observeMember)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host lexicalHost : Host.{u}} {rootScope : Scope.{u}}
    {site : SignatureNativePrefixLexicalSites.Site P.paths rootScope} {prior : Selection site}
    (frame : Frame prior)
    {U : Universe P} {start method reached bodySource proof : RawTerm} {typeToken token : Nat}
    {found : Elimination lexicalHost frame.scope start (.infinitaryProduct typeToken bodySource) method reached proof}
    {center : Center frame.supportedSite U found.first}
    {domain : Fibrant.{u+1,u} frame.scope.base}
    {body : Body lexicalHost (opened (SignatureNativeSupportedBasedCodeMotive.opened center) domain) bodySource}
    {domainAt : lexicalHost.external.type frame.scope.base typeToken = some domain}
    {prepared : Prepared found center (externalProduct
      (SignatureNativeSupportedBasedCodeMotive.opened center) domain body domainAt)}
    {selected : Selected lexicalHost frame.scope
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached proof) token}
    (applied : Actual found center body domainAt prepared selected)

private abbrev next := Refinement.ofSection prior prepared.resolution prepared.supported
  prepared.select prepared.select_over

variable {originalFunction : RawTerm} {originalToken : Nat}
  (original : Selected host rootScope originalFunction originalToken)

/-- Carry the checked small application and its codomain into a later
    binder on the whole accumulated resolution. The comparison is at
    the original syntactic occurrence on the original site. -/
def close
    (originalRead : ∀ X, (prior.select X).thenMap ((frame.chart X).thenMap (observeMember selected.member)) =
      (site.chart X).thenMap (observeMember original.member)) :
    ScopedResult host site (.infinitaryApply originalFunction originalToken) where
  chosen := (next frame (prepared := prepared)).selection
  localValue := ⟨frame.reindex (next frame (prepared := prepared)).selection prepared.resolution.toArgument,
    Term.named selected.code, applied.outcome.payload, applied.outcome.payload_name⟩
  code := original.code
  member := original.member
  checked := by rw [original.checked]; rfl
  observes X := (congrArg (prior.select X).thenMap (applied.outcome.payload_observes X)).trans (originalRead X)

def readWith {α : Type v} (path : CallPath found center)
    (stored : SignatureNativeCommonArgumentSpine.LocalPayload prior.resolution.arity)
    (accept : ∀ prepared : Prepared found center (externalProduct
        (SignatureNativeSupportedBasedCodeMotive.opened center) domain body domainAt),
      Actual found center body domainAt prepared selected →
      (∀ X, (prior.select X).thenMap ((frame.chart X).thenMap (observeMember selected.member)) =
        (site.chart X).thenMap (observeMember original.member)) → α) : Option α := by
  classical
  let formed := externalProduct (SignatureNativeSupportedBasedCodeMotive.opened center) domain body domainAt
  exact if same : ∀ X, (prior.select X).thenMap ((frame.chart X).thenMap (observeMember selected.member)) =
     (site.chart X).thenMap (observeMember original.member) then
    (SignatureNativeSupportedCodeJMethod.prepare found center formed path stored).bind fun prepared =>
      (SignatureNativeResolvedInfinitaryCodeJ.readActual found center body domainAt prepared.native selected).map fun applied =>
        accept prepared.native applied same
  else none

/-- Read the application as another binder using the actual earlier
    resolved method, keeping the application on the new resolution. -/
def read (path : CallPath found center) (stored : SignatureNativeCommonArgumentSpine.LocalPayload prior.resolution.arity) :
    Option (ScopedResult host site (.infinitaryApply originalFunction originalToken)) :=
  readWith frame (body := body) (domainAt := domainAt) (selected := selected) original path stored
    fun _ applied same => close frame applied original same

end
end NatCubical.Glue.Sections.SignatureNativeScopedInfinitaryCodeJ
