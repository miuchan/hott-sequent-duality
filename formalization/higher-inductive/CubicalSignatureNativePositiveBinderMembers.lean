import CubicalSignatureNativeInstalledDecodedSpineCarrier
import CubicalSignatureNativeRawMemberSlotEnvironment
import CubicalSignatureNativePositiveRelativeFresh

namespace NatCubical.Glue.Sections.SignatureNativePositiveBinderMembers

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Substitution Member)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeDecodedBinderReplay (shift)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativeInstalledDecodedSpines (ResultName)
open SignatureNativeInstalledDecodedSpineCarrier (memberRead memberRead_fits resultCode)
open SignatureNativeRawMemberSlotTransport (MemberRead reindex)
open SignatureNativeRawMemberSlotEnvironment (Slots)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

def change (code : Term scope.total russellUniverse.{u}) : ScopeChange scope (scope.decoded code) :=
  ⟨Map.identityMap scope.base, weakeningRenaming (ScopeWeakening.decoded scope code), rfl⟩

section Fresh

variable {annotation : RawTerm} (domain : CodeRead host site annotation)

private abbrev bound := site.positiveBinder domain.code domain.index domain.agrees

include converts external applications identity in
private theorem name_exists : Nonempty (ResultName host (scope.decoded domain.code) (Member.fresh domain).code) := by
  obtain ⟨code, checked, named⟩ :=
    (rechecks converts external applications annotation (change domain.code) identity).code domain.code domain.checked
  exact ⟨⟨shift annotation, code, checked, named⟩⟩

def resultName : ResultName host (scope.decoded domain.code) (Member.fresh domain).code :=
  Classical.choice (name_exists converts external applications identity domain)

/-- The new local contains the actual native second projection of the
    fibre opening, rather than a separately chosen member. -/
def fresh : MemberRead host (bound domain) (.variable 0) :=
  memberRead (Member.fresh domain) (resultName converts external applications identity domain)

theorem fresh_fits : SignatureNativeRawMemberCarrierBridge.Fits (fresh converts external applications identity domain)
    (resultCode (Member.fresh domain) (resultName converts external applications identity domain)) :=
  memberRead_fits _ _

end Fresh

section Transport

variable {annotation : RawTerm} {code : Term scope.total russellUniverse.{u}} (binder : Positive host site annotation code)

def substitution : Substitution binder.opened site :=
  ⟨binder.prior, (Russell.decodeFibrant code.name).family.projection, binder.chart_prior⟩

/-- Reindex an original member through the same projection as its
    original binder opening. This covers both fibre and relative arities. -/
def carry {address : Nat} (member : MemberRead host site (.variable address)) :
    MemberRead host binder.opened (.variable (address + 1)) :=
  reindex member (change code) (substitution binder) rfl converts external applications identity

def slots (before : Slots host site) : Slots host binder.opened where
  memberAt
    | 0 => match binder with
      | .fibre domain => some (fresh converts external applications identity domain)
      | .relative domain lower upper =>
        some (SignatureNativePositiveRelativeFresh.fresh domain lower upper converts external applications identity)
    | address + 1 => (before.memberAt address).map (carry converts external applications identity binder)

theorem slots_older (before : Slots host site) (address : Nat) :
    (slots converts external applications identity binder before).memberAt (address + 1) =
      (before.memberAt address).map (carry converts external applications identity binder) := rfl

theorem slots_fibre (before : Slots host site) (domain : CodeRead host site annotation) :
    (slots converts external applications identity (.fibre domain) before).memberAt 0 =
      some (fresh converts external applications identity domain) := rfl

theorem slots_relative (before : Slots host site) (domain : CodeRead host site annotation)
    {first last : RawTerm} (lower : SignatureNativePrefixSourceIdentity.Endpoint domain first)
    (upper : SignatureNativePrefixSourceIdentity.Endpoint domain last) :
    (slots converts external applications identity (.relative domain lower upper) before).memberAt 0 =
      some (SignatureNativePositiveRelativeFresh.fresh domain lower upper converts external applications identity) := rfl

end Transport

end
end NatCubical.Glue.Sections.SignatureNativePositiveBinderMembers
