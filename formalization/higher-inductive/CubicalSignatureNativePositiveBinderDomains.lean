import CubicalSignatureNativeRawMemberSlotIdentityCompiler
import CubicalSignatureNativeMixedIndexSearch

namespace NatCubical.Glue.Sections.SignatureNativePositiveBinderDomains

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativeRawMemberCarrierBridge (Fits toMember toMember_index)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotIdentityCompiler (State readMemberAtState)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeRawAutomaticDomains (checkedDomainsAtIndices indexCandidates mem_checkedDomainsAtIndices)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- Check the whole native endpoint section and the original source conversion. -/
def readEndpoint {domain source : RawTerm} (code : CodeRead host site domain) (member : MemberRead host site source) :
    Option (Endpoint code source) := by
  classical
  exact if fits : Fits member code then
    let native := toMember member code fits
    (host.atMember code.code native.lexical).attach.map fun converted =>
      native.endpoint code converted.property
        (fun X => congrArg (fun map => map.map X) (toMember_index member code fits))
  else none

private def atRelative {domain first last : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope (.memberIdentity domain first last) = some code)
    (lower : MemberRead host site first) (upper : MemberRead host site last) (type : CodeRead host site domain) :
    Option (Positive host site (.memberIdentity domain first last) code) :=
  match readEndpoint type lower, readEndpoint type upper with
  | some a, some b =>
    let selected := Positive.relative type a b
    let same := Option.some.inj (selected.checked.symm.trans checked)
    some (same ▸ selected)
  | _, _ => none

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (choices : Choices B host) (converts : ConversionReplay host.identity host.identity)
  (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
  (state : State host site)

/-- Recover a relative arity from the actual earlier endpoint reads and
    the generated indices for their checked ambient domain. -/
def relatives : {source : RawTerm} → {code : Term scope.total russellUniverse.{u}} →
    RawTerm.code host scope source = some code → List (Positive host site source code)
  | .memberIdentity domain first last, _, checked =>
    let sources := (RawTerm.code host scope domain).attach
    let lower := readMemberAtState choices converts external applications state first
    let upper := readMemberAtState choices converts external applications state last
    match sources, lower, upper with
    | some type, some a, some b =>
      (checkedDomainsAtIndices type.property (indexCandidates site.generated)).filterMap (atRelative checked a b)
    | _, _, _ => []
  | _, _, _ => []

def candidates {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code) : List (Positive host site source code) :=
  SignatureNativeMixedIndexSearch.candidates (site := site) (choices.binders state.codes) checked ++
    relatives choices converts external applications state checked

theorem relative_mem {domain first last : RawTerm} (type : CodeRead host site domain)
    (inArity : type.index ∈ indexCandidates site.generated)
    {lower : MemberRead host site first} {upper : MemberRead host site last}
    (lowerAt : readMemberAtState choices converts external applications state first = some lower)
    (upperAt : readMemberAtState choices converts external applications state last = some upper)
    {a : Endpoint type first} {b : Endpoint type last}
    (readsA : readEndpoint type lower = some a) (readsB : readEndpoint type upper = some b) :
    Positive.relative type a b ∈
      candidates choices converts external applications state (Positive.relative type a b).checked := by
  apply List.mem_append_right _
  simp only [relatives, Option.attach_eq_some _ ⟨type.code, type.checked⟩, lowerAt, upperAt]
  apply List.mem_filterMap.mpr
  refine ⟨type, (mem_checkedDomainsAtIndices type.checked _ type).mpr inArity, ?_⟩
  simp only [atRelative, readsA, readsB]

end
end NatCubical.Glue.Sections.SignatureNativePositiveBinderDomains
