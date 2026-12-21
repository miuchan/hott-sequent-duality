import CubicalSignatureNativeSupportedInfinitaryMember

namespace NatCubical.Glue.Sections.SignatureNativeSupportedRetainedInfinitaryMember

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedExternalMotive (opened externalProduct)
open SignatureNativeRawSmallApplicationRead (Selected read)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeSupportedInfinitaryMember (enter openCompact readCompact readCompact_replays)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} (site : Site P scope)

/-- A written small Π retains the actual external domain and native
    codomain used to construct its checked parent. -/
structure Formation (host : Host.{u}) (site : Site P scope) where
  token : Nat
  domain : Fibrant.{u+1,u} scope.base
  externalAt : host.external.type scope.base token = some domain
  source : RawTerm
  body : Body host (opened site domain) source

namespace Formation

variable {site} (formed : Formation host site)

def written : RawTerm := .infinitaryProduct formed.token formed.source

def parent : Body host site formed.written := externalProduct site formed.domain formed.body formed.externalAt

def ofBody {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {source : RawTerm}
    (externalAt : host.external.type scope.base token = some domain)
    (body : Body host (opened site domain) source) : Formation host site := ⟨token, domain, externalAt, source, body⟩

variable {function : RawTerm} {token : Nat} (selected : Selected host scope function token)

/-- A native codomain belongs to this cut only when its parent is the
    function's checked product and the selected external zone agrees. -/
def atCut : Option ((source : RawTerm) × Body host (opened site selected.external) source) := by
  classical
  exact selected.functionValue.eraseCore.bind fun functionValue =>
    match functionValue with
    | .member name _ =>
      if same : formed.domain = selected.external then
        if formed.parent.code.name = name then some ⟨formed.source, same ▸ formed.body⟩ else none
      else none
    | _ => none

theorem atCut_replays {name : Map scope.total russellUniverse.{u}} {member : SignatureSurface.MemberAt name}
    (memberAt : selected.functionValue.eraseCore = some (.member name member))
    (same : formed.domain = selected.external) (parentAt : formed.parent.code.name = name) :
    formed.atCut selected = some ⟨formed.source, same ▸ formed.body⟩ := by
  classical
  simp only [atCut, memberAt, Option.bind_some, dite_eq_left same, ite_eq_left parentAt]

theorem atCut_exact {retained : (source : RawTerm) × Body host (opened site selected.external) source}
    (accepted : formed.atCut selected = some retained) :
    ∃ (same : formed.domain = selected.external) (member : SignatureSurface.MemberAt formed.parent.code.name),
      selected.functionValue.eraseCore = some (.member formed.parent.code.name member) ∧
      retained = ⟨formed.source, same ▸ formed.body⟩ := by
  classical
  unfold atCut at accepted
  obtain ⟨functionValue, original, checked⟩ := Option.bind_eq_some_iff.mp accepted
  cases functionValue with
  | code _ | codePath _ _ => cases checked
  | member name member =>
    change (if same : formed.domain = selected.external then
      if formed.parent.code.name = name then some ⟨formed.source, same ▸ formed.body⟩ else none
    else none) = some retained at checked
    split at checked
    · rename_i same
      split at checked
      · rename_i parentAt
        exact ⟨same, parentAt ▸ member, by cases parentAt; exact original, (Option.some.inj checked).symm⟩
      · cases checked
    · cases checked

end Formation

abbrev BodyReader := (domain : Fibrant.{u+1,u} scope.base) → (source : RawTerm) →
  Option (Body host (opened site domain) source)

/-- Retain formation at the point where the written Π is built, with
    its actual checked child under the real external binder. -/
def readFormation (readBody : BodyReader (host := host) site) :
    (written : RawTerm) → Option {formed : Formation host site // formed.written = written}
  | .infinitaryProduct token source =>
    (host.external.type scope.base token).attach.bind fun domain =>
      (readBody domain.val source).map fun child => ⟨Formation.ofBody domain.property child, rfl⟩
  | _ => none

theorem readFormation_replays (readBody : BodyReader (host := host) site) {token : Nat}
    {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm} {body : Body host (opened site domain) source}
    (externalAt : host.external.type scope.base token = some domain) (actual : readBody domain source = some body) :
    readFormation site readBody (.infinitaryProduct token source) = some ⟨Formation.ofBody externalAt body, rfl⟩ := by
  rw [readFormation, Option.attach_eq_some _ ⟨domain, externalAt⟩, Option.bind_some, actual, Option.map_some]

/-- Open the exact retained parent of the reached function before
    evaluating the actual ordered small cut. -/
def readFormed (formed : Formation host site) (fn : LocalPayload site.input) (function : RawTerm) (token : Nat) :
    Option (LocalPayload site.input) :=
  readCompact site (fun selected => formed.atCut selected) fn function token

theorem readFormed_replays (formed : Formation host site) (fn : LocalPayload site.input) {function : RawTerm} {token : Nat}
    {selected : Selected host scope function token} (cut : read host scope function token = some selected)
    {name : Map scope.total russellUniverse.{u}} {member : SignatureSurface.MemberAt name}
    (memberAt : selected.functionValue.eraseCore = some (.member name member))
    (same : formed.domain = selected.external) (parentAt : formed.parent.code.name = name)
    {original : LocalPayload (opened site selected.external).input}
    (openedAt : openCompact site (same ▸ formed.body) fn = some original)
    (observes : let result := original.pull (enter site selected.argument)
      ∀ X, (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member)) :
    readFormed site formed fn function token = some (original.pull (enter site selected.argument)) :=
  readCompact_replays site _ fn cut (formed.atCut_replays selected memberAt same parentAt) openedAt observes

theorem readFormed_exact (formed : Formation host site) (fn : LocalPayload site.input) {function : RawTerm} {token : Nat}
    {result : LocalPayload site.input} (accepted : readFormed site formed fn function token = some result) :
    ∃ (selected : Selected host scope function token) (same : formed.domain = selected.external)
      (member : SignatureSurface.MemberAt formed.parent.code.name)
      (original : LocalPayload (opened site selected.external).input),
      read host scope function token = some selected ∧
      selected.functionValue.eraseCore = some (.member formed.parent.code.name member) ∧
      openCompact site (same ▸ formed.body) fn = some original ∧
      ∀ X, (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member) := by
  have observed := SignatureNativeSupportedInfinitaryMember.readCompact_observes site (fun selected => formed.atCut selected)
    fn accepted
  unfold readFormed readCompact at accepted
  obtain ⟨selected, found, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨bodySource, body⟩, aligned, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨same, member, code, matched⟩ := formed.atCut_exact selected aligned
  cases matched
  obtain ⟨original, native, _⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨readSelected, readFound, observes⟩ := observed
  cases Option.some.inj (found.symm.trans readFound)
  exact ⟨selected, same, member, original, found, code, native, observes⟩

end
end NatCubical.Glue.Sections.SignatureNativeSupportedRetainedInfinitaryMember
