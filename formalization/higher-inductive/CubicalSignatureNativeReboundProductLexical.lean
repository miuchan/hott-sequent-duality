import CubicalSignatureNativeRawSmallApplicationRead
import CubicalSignatureNativeReboundInfinitaryMember
import CubicalSignatureNativePrefixRawCodeElimination

namespace NatCubical.Glue.Sections.SignatureNativeReboundProductLexical

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsDeclarativeApplications (MemberView)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (Current Cut infinitaryApply_exact)
open SignatureNativeRawSmallApplicationRead (Selected read_complete)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeReboundInfinitaryMember (Generic)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixRawCodeElimination (jCode)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}

/-- The original checker recovered this very product from the source
    whose decoded value is now being bound. -/
structure Origin (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (code : Term scope.total russellUniverse.{u}) where
  head : Host.ComputedProductHead scope
  recovered : RawTerm.readComputedProduct host scope source = some head
  name : head.substitution.thenMap head.product.form.name = code.name

def readOrigin (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (code : Term scope.total russellUniverse.{u}) :
    Option (Origin host scope source code) := by
  classical
  exact (RawTerm.readComputedProduct host scope source).attach.bind fun recovered =>
    if name : recovered.val.substitution.thenMap recovered.val.product.form.name = code.name then
      some ⟨recovered.val, recovered.property, name⟩
    else none

theorem readOrigin_replays (origin : Origin host scope source code) : readOrigin host scope source code = some origin := by
  classical
  cases origin with
  | mk head recovered name =>
    rw [readOrigin, Option.attach_eq_some _ ⟨head, recovered⟩, Option.bind_some, dite_eq_left name]

namespace Origin

variable (origin : Origin host scope source code)

private abbrev forget (code : Term scope.total russellUniverse.{u}) := (Russell.decodeFibrant code.name).family.projection

def product : Product (scope.decoded code).total := origin.head.product.reindex ((forget code).thenMap origin.head.substitution)

theorem product_name : origin.product.form.name = (forget code).thenMap code.name :=
  (origin.head.product.form_reindex ((forget code).thenMap origin.head.substitution)).trans
    (congrArg (forget code).thenMap origin.name)

theorem product_domain {domain : Fibrant.{u+1,u} scope.base}
    (prior : origin.head.product.domain.reindex origin.head.substitution = domain.reindex scope.parameters) :
    origin.product.domain = domain.reindex (scope.decoded code).parameters :=
  (origin.head.product.domain.reindex_compose origin.head.substitution (forget code)).symm.trans
    ((congrArg (fun chosen => chosen.reindex (forget code)) prior).trans (domain.reindex_compose scope.parameters (forget code)))

def reboundHead : ProductHead ((forget code).thenMap code.name) := ⟨origin.product, origin.product_name⟩

private def moveHead {first next : Context.{u}} (same : first = next) {name : Map first russellUniverse.{u}}
    (head : ProductHead name) : ProductHead (show Map next russellUniverse.{u} from same ▸ name) := by
  cases same
  exact head

/-- Scope extension of a host registration is indexed by the entire
    new decoded context and the exact transported universe name. -/
def scopedHost : Host.{u} where
  external := host.external
  identity := host.identity
  smallProduct context query := by
    classical
    exact if same : (scope.decoded code).total = context then
      let name : Map context russellUniverse.{u} := same ▸ ((forget code).thenMap code.name)
      if exactName : name = query then
        some (exactName ▸ moveHead same origin.reboundHead)
      else host.smallProduct context query
    else host.smallProduct context query

theorem scopedHost_at : origin.scopedHost.smallProduct (scope.decoded code).total ((forget code).thenMap code.name) =
    some origin.reboundHead := by
  classical
  simp only [scopedHost]
  split
  · rename_i same
    change (if exact : (forget code).thenMap code.name = (forget code).thenMap code.name then
      some (exact ▸ origin.reboundHead) else _) = _
    exact dite_eq_left rfl
  · rename_i different
    exact (different True.intro).elim

theorem scopedHost_elsewhere (context : Context.{u}) (query : Map context russellUniverse.{u})
    (elsewhere : (scope.decoded code).total ≠ context) :
    origin.scopedHost.smallProduct context query = host.smallProduct context query := by
  classical
  simp only [scopedHost, dite_eq_right elsewhere]

private abbrev fresh := SignatureLargeFormations.genericArgument code

theorem variable_zero (checkedHost : Host.{u}) :
    RawTerm.elaborate checkedHost (scope.decoded code) (.variable 0) = some (.core (fresh (code := code))) := rfl

/-- The scoped registration gives an actual current cut at the fresh
    lexical variable, using the host's original external argument. -/
theorem scopedCut {token : Nat} {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)
    (checked : host.external.term scope.base token = some ⟨domain, argument⟩)
    (aligns : domain.reindex (scope.decoded code).parameters = origin.product.domain) :
    let freshMember := SignatureLexical.member (forget code) code.name (Map.identityMap (scope.decoded code).total) (fun _ => rfl)
    let outcome := .core (origin.reboundHead.apply freshMember (aligns ▸ pullArgument (scope.decoded code).parameters argument))
    ∃ selected, SignatureNativeRawSmallApplicationRead.read origin.scopedHost (scope.decoded code) (.variable 0) token =
      some selected ∧ selected.value = outcome := by
  dsimp only
  apply read_complete
  apply (infinitaryApply_exact origin.scopedHost (scope.decoded code) (.variable 0) token _).mpr
  exact ⟨_, variable_zero origin.scopedHost, .current
    (Current.checked (host := origin.scopedHost) (scope := scope.decoded code) checked (.core _) origin.scopedHost_at aligns)⟩

/-- A result records which checker actually accepted its ordered cut.
    A scoped registration is tried only after the unchanged checker. -/
inductive Result (token : Nat) where
  | ordinary (selected : Selected host (scope.decoded code) (.variable 0) token)
      (atCut : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = some selected)
  | retained (selected : Selected origin.scopedHost (scope.decoded code) (.variable 0) token)
      (miss : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = none)
      (atCut : SignatureNativeRawSmallApplicationRead.read origin.scopedHost (scope.decoded code) (.variable 0) token = some selected)

def read (token : Nat) : Option (Result origin token) := by
  classical
  let initial := SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token
  exact if miss : initial = none then
    (SignatureNativeRawSmallApplicationRead.read origin.scopedHost (scope.decoded code) (.variable 0) token).attach.map fun retained =>
      .retained retained.val miss retained.property
  else initial.attach.map fun ordinary => .ordinary ordinary.val ordinary.property

theorem read_ordinary {token : Nat} {selected : Selected host (scope.decoded code) (.variable 0) token}
    (accepted : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = some selected) :
    origin.read token = some (.ordinary selected accepted) := by
  classical
  have present : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token ≠ none := by
    rw [accepted]
    exact Option.some_ne_none _
  simp only [read, dite_eq_right present, Option.attach_eq_some _ ⟨selected, accepted⟩, Option.map_some]

theorem read_retained {token : Nat}
    (miss : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = none)
    {selected : Selected origin.scopedHost (scope.decoded code) (.variable 0) token}
    (accepted : SignatureNativeRawSmallApplicationRead.read origin.scopedHost (scope.decoded code) (.variable 0) token = some selected) :
    origin.read token = some (.retained selected miss accepted) := by
  classical
  simp only [read, dite_eq_left miss, Option.attach_eq_some _ ⟨selected, accepted⟩, Option.map_some]

namespace Result

variable {origin} {token : Nat}

def actualHost : Result origin token → Host.{u}
  | .ordinary _ _ => host
  | .retained _ _ _ => origin.scopedHost

def selected : (result : Result origin token) → Selected result.actualHost (scope.decoded code) (.variable 0) token
  | .ordinary selected _ | .retained selected _ _ => selected

theorem checked (result : Result origin token) :
    RawTerm.elaborate result.actualHost (scope.decoded code) (.infinitaryApply (.variable 0) token) = some result.selected.value :=
  result.selected.checked

end Result

section Native

variable {B : Context.{u}} {P : Prefix B} {site : Site P (scope.decoded code)}

/-- The decoded member retains the actual accepting host and the whole
    native value at the argument chosen by that host's ordered cut. -/
structure Native (token : Nat) where
  cut : Result origin token
  value : LocalPayload site.input
  observes : ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
    (site.chart X).thenMap (observeMember cut.selected.member)

def checkNative (packet : Generic site) {token : Nat} (cut : Result origin token) : Option (Native (site := site) origin token) := by
  classical
  exact if same : cut.selected.external = packet.domain then
    let value := packet.atArgument (same ▸ cut.selected.argument)
    if observes : ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
      (site.chart X).thenMap (observeMember cut.selected.member) then some ⟨cut, value, observes⟩ else none
  else none

theorem checkNative_replays (packet : Generic site) {token : Nat} (cut : Result origin token)
    (same : cut.selected.external = packet.domain)
    (observes : let value := packet.atArgument (same ▸ cut.selected.argument)
      ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
        (site.chart X).thenMap (observeMember cut.selected.member)) :
    checkNative origin packet cut = some ⟨cut, packet.atArgument (same ▸ cut.selected.argument), observes⟩ := by
  classical
  simp only [checkNative, dite_eq_left same, dite_eq_left observes]

def readNative (packet : Generic site) (token : Nat) : Option (Native (site := site) origin token) :=
  (origin.read token).bind (checkNative origin packet)

theorem readNative_ordinary (packet : Generic site) {token : Nat}
    {selected : Selected host (scope.decoded code) (.variable 0) token}
    (ordinary : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = some selected) :
    origin.readNative packet token = checkNative origin packet (.ordinary selected ordinary) := by
  rw [readNative, origin.read_ordinary ordinary, Option.bind_some]

theorem readNative_retained (packet : Generic site) {token : Nat}
    (miss : SignatureNativeRawSmallApplicationRead.read host (scope.decoded code) (.variable 0) token = none)
    {selected : Selected origin.scopedHost (scope.decoded code) (.variable 0) token}
    (atCut : SignatureNativeRawSmallApplicationRead.read origin.scopedHost (scope.decoded code) (.variable 0) token = some selected) :
    origin.readNative packet token = checkNative origin packet (.retained selected miss atCut) := by
  rw [readNative, origin.read_retained miss atCut, Option.bind_some]

end Native

end Origin

section CodeJ

variable {start method reached proof bodySource : RawTerm} {typeToken : Nat}
  (found : Elimination host scope start (.infinitaryProduct typeToken bodySource) method reached proof)
  {domain : Fibrant.{u+1,u} scope.base}
  (externalAt : host.external.type scope.base typeToken = some domain)
  {body : Term ((scope.underMotive found.binder).underExternal domain).total russellUniverse.{u}}
  (bodyAt : RawTerm.code host ((scope.underMotive found.binder).underExternal domain) bodySource = some body)

private abbrev originalProduct : Product found.binder.scope := ⟨domain.reindex (scope.underMotive found.binder).parameters, body⟩

private def originalReading : Host.ProductReading found.binder.scope :=
  let formed := originalProduct found (domain := domain) (body := body)
  let opened := (scope.underMotive found.binder).underExternal domain
  ⟨formed, Host.ProductTail.ofCheckedBody formed rfl (RawTerm.readProductFormation host opened bodySource)
    (fun _ => RawTerm.readCodeProductOperand host opened body.name bodySource)⟩

include externalAt bodyAt in
private theorem formation_at : found.fixed.premises.code = (originalReading found (body := body)).product.form := by
  have formed := (RawTerm.infinitary_product_iff host (scope.underMotive found.binder) typeToken bodySource _).mpr
    ⟨domain, externalAt, body, bodyAt, rfl⟩
  have checked : RawTerm.code host (scope.underMotive found.binder) (.infinitaryProduct typeToken bodySource) =
      some (originalReading found (body := body)).product.form := by
    unfold RawTerm.code
    rw [formed]
    rfl
  exact Option.some.inj (found.fixed.premises.codeAt.symm.trans checked)

/-- A literal product motive recovers the checked historical product and
    its exact kernel substitution from the already accepted J call. -/
def ofCodeJ : Origin host scope (.codeJ start (.infinitaryProduct typeToken bodySource) method reached proof)
    (Term.named (jCode found)) where
  head := ⟨found.binder.scope, (originalReading found (body := body)).product, found.fixed.result.arguments.identity⟩
  recovered := by
    have codeAt := formation_at found externalAt bodyAt
    have productAt : RawTerm.readProductFormation host (scope.underMotive found.binder) (.infinitaryProduct typeToken bodySource) =
        some (originalReading found (body := body)) :=
      RawTerm.readProductFormation_replays host (scope.underMotive found.binder) externalAt bodyAt
    have call := host.readJProductWith_replays scope (binder := found.binder) (start := .code found.first) rfl
      (fun binder => RawTerm.readProductFormation host (scope.underMotive binder) (.infinitaryProduct typeToken bodySource))
      (originalReading found (body := body)) productAt
      ((RawTerm.elaborate host scope method).bind SignatureLexicalTypeClosure.Value.eraseCore)
      ((RawTerm.elaborate host scope reached).bind SignatureLexicalTypeClosure.Value.eraseCore)
      ((RawTerm.elaborate host scope proof).bind SignatureLexicalTypeClosure.Value.eraseCore)
      found.fixed.premises.methodAt found.call.endpointAt found.call.proofAt
      (codeAt ▸ found.fixed.premises.prepared) found.fixed.read
    unfold RawTerm.readComputedProduct
    rw [RawTerm.readComputedProductProvenance]
    change ((RawTerm.code host scope start).bind _).map _ = _
    rw [found.startAt, Option.bind_some, call]
    rfl
  name := congrArg found.fixed.result.arguments.identity.thenMap
    ((congrArg Term.name (formation_at found externalAt bodyAt).symm).trans found.fixed.premises.code_exact.symm)

theorem ofCodeJ_domain :
    (ofCodeJ found externalAt bodyAt).product.domain = domain.reindex (scope.decoded (Term.named (jCode found))).parameters := by
  apply Origin.product_domain
  let called := found.fixed.result.arguments
  have parameter : called.identity.thenMap (scope.underMotive found.binder).parameters = scope.parameters :=
    Map.equal_of_apply_eq fun point => congrArg scope.parameters.apply (called.parameter_at point)
  exact (domain.reindex_compose (scope.underMotive found.binder).parameters called.identity).trans
    (congrArg domain.reindex parameter)

end CodeJ
end
end NatCubical.Glue.Sections.SignatureNativeReboundProductLexical
