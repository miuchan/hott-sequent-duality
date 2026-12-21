import CubicalSignatureNativeReboundProductLexical
import CubicalSignatureKaposiKovacsDisplayedLocalCodes

namespace NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrations

open SignatureIdentityCompiler (Binder Context)
open SignatureSurface (MemberAt Term)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDeclarativeApplications (MemberView)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (Current infinitaryApply_exact)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart eraseCore_weaken_member)
open SignatureNativeReboundProductLexical (Origin)
open SignatureNativeRawSmallApplicationRead (Selected read_complete)

universe u

noncomputable section

/-- A registration keeps the original semantic product and actual
    substitution giving its exact code in the reached context. -/
structure Registration (Γ : Context.{u}) where
  name : Map Γ russellUniverse.{u}
  origin : Context.{u}
  product : Product origin
  substitution : Map Γ origin
  formed : substitution.thenMap product.form.name = name

namespace Registration

variable {Γ Δ Ξ : Context.{u}} (entry : Registration Γ)

def head : ProductHead entry.name :=
  ⟨entry.product.reindex entry.substitution, (entry.product.form_reindex entry.substitution).trans entry.formed⟩

def reindex (along : Map Δ Γ) : Registration Δ :=
  ⟨along.thenMap entry.name, entry.origin, entry.product, along.thenMap entry.substitution, congrArg along.thenMap entry.formed⟩

theorem reindex_compose (along : Map Δ Γ) (next : Map Ξ Δ) :
    (entry.reindex along).reindex next = entry.reindex (next.thenMap along) := rfl

theorem reindex_domain (along : Map Δ Γ) :
    (entry.reindex along).head.product.domain = entry.head.product.domain.reindex along :=
  (entry.product.domain.reindex_compose entry.substitution along).symm

private def atContext (same : Γ = Δ) {name : Map Γ russellUniverse.{u}} (head : ProductHead name) :
    ProductHead (show Map Δ russellUniverse.{u} from same ▸ name) := by
  cases same
  exact head

def lookup (Δ : Context.{u}) (query : Map Δ russellUniverse.{u}) : Option (ProductHead query) := by
  classical
  exact if same : Γ = Δ then
    let name : Map Δ russellUniverse.{u} := same ▸ entry.name
    if agrees : name = query then some (agrees ▸ atContext same entry.head) else none
  else none

theorem lookup_self : entry.lookup Γ entry.name = some entry.head := by
  classical
  simp [lookup, atContext]

theorem lookup_other (different : Γ ≠ Δ) (query : Map Δ russellUniverse.{u}) : entry.lookup Δ query = none := by
  classical
  simp only [lookup, dite_eq_right different]

theorem lookup_wrong_name {query : Map Γ russellUniverse.{u}} (different : entry.name ≠ query) : entry.lookup Γ query = none := by
  classical
  simp [lookup, different]

end Registration

variable {scope next : Scope.{u}}

/-- An active registration comes from a member at its actual lexical
    address. No registration is created merely from a matching classifier. -/
structure Local (scope : Scope.{u}) where
  address : Nat
  registration : Registration scope.total
  value : Value scope.total
  atAddress : scope.locals[address]? = some value
  member : MemberAt registration.name
  erased : value.eraseCore = some (.member registration.name member)

namespace Local

variable (entry : Local scope)

theorem elaborate (host : Host.{u}) : RawTerm.elaborate host scope (.variable entry.address) = some entry.value := entry.atAddress

private theorem weakened_member (along : Map next.total scope.total) :
    ∃ selected : MemberAt (entry.registration.reindex along).name,
      (entry.value.weaken along).eraseCore = some (.member (entry.registration.reindex along).name selected) := by
  obtain ⟨shifted, member, erased, chart⟩ := eraseCore_weaken_member along entry.erased
  have same : shifted = (entry.registration.reindex along).name := chart.code_exact
  exact ⟨same ▸ member, by cases same; exact erased⟩

def weaken (weakening : ScopeWeakening scope next) : Local next :=
  let found := weakened_member entry weakening.map
  ⟨entry.address + weakening.offset, entry.registration.reindex weakening.map, entry.value.weaken weakening.map,
    (weakening.locals entry.address).trans (congrArg (Option.map (Value.weaken weakening.map)) entry.atAddress),
    Classical.choose found, Classical.choose_spec found⟩

theorem weaken_address (weakening : ScopeWeakening scope next) : (entry.weaken weakening).address = entry.address + weakening.offset := rfl

theorem weaken_names (weakening : ScopeWeakening scope next) :
    (entry.weaken weakening).registration.name = weakening.map.thenMap entry.registration.name := rfl

theorem weaken_domain (weakening : ScopeWeakening scope next) :
    (entry.weaken weakening).registration.head.product.domain = entry.registration.head.product.domain.reindex weakening.map :=
  entry.registration.reindex_domain weakening.map

theorem motive_domain (binder : Binder scope.total) {domain : Fibrant.{u+1,u} scope.base}
    (checked : entry.registration.head.product.domain = domain.reindex scope.parameters) :
    (entry.weaken (ScopeWeakening.motive scope binder)).registration.head.product.domain =
      domain.reindex (scope.underMotive binder).parameters :=
  (entry.weaken_domain (ScopeWeakening.motive scope binder)).trans
    ((congrArg (fun family => family.reindex binder.forget) checked).trans (domain.reindex_compose scope.parameters binder.forget))

theorem external_domain (external : Fibrant.{u+1,u} scope.base) {domain : Fibrant.{u+1,u} scope.base}
    (checked : entry.registration.head.product.domain = domain.reindex scope.parameters) :
    (entry.weaken (ScopeWeakening.external scope external)).registration.head.product.domain =
      (domain.reindex external.family.projection).reindex (scope.underExternal external).parameters := by
  let change := (ScopeWeakening.external scope external).map
  have square : (scope.underExternal external).parameters.thenMap external.family.projection = change.thenMap scope.parameters :=
    Map.equal_of_apply_eq (fun point => (external.family.reindexFamilyMap scope.parameters).over point)
  exact (entry.weaken_domain (ScopeWeakening.external scope external)).trans
    ((congrArg (fun family => family.reindex change) checked).trans
      ((domain.reindex_compose scope.parameters change).trans
        ((congrArg domain.reindex square.symm).trans
          (domain.reindex_compose external.family.projection (scope.underExternal external).parameters).symm)))

def fresh {host : Host.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (origin : Origin host scope source code) : Local (scope.decoded code) :=
  let family := (Russell.decodeFibrant code.name).family
  let forget := family.projection
  ⟨0, ⟨forget.thenMap code.name, origin.head.origin, origin.head.product, forget.thenMap origin.head.substitution,
      congrArg forget.thenMap origin.name⟩,
    .core (SignatureLargeFormations.genericArgument code), rfl,
    SignatureLexical.member forget code.name (Map.identityMap family.total) (fun _ => rfl), rfl⟩

/-- A registered address participates in the ordinary current rule,
    using the argument read from the reached external scope. -/
theorem currentCut (host : Host.{u}) {domain : Fibrant.{u+1,u} scope.base} {token : Nat} (argument : Argument domain)
    (identified : host.external.term scope.base token = some ⟨domain, argument⟩)
    (registered : host.smallProduct scope.total entry.registration.name = some entry.registration.head)
    (aligns : domain.reindex scope.parameters = entry.registration.head.product.domain) :
    let outcome := .core (entry.registration.head.apply entry.member (aligns ▸ pullArgument scope.parameters argument))
    ∃ selected, SignatureNativeRawSmallApplicationRead.read host scope (.variable entry.address) token = some selected ∧
      selected.value = outcome := by
  dsimp only
  apply read_complete
  apply (infinitaryApply_exact host scope (.variable entry.address) token _).mpr
  exact ⟨entry.value, entry.elaborate host, .current (.checked identified (MemberView.exact.mpr entry.erased) registered aligns)⟩

end Local

abbrev Historical := (context : Context.{u}) × Registration context

/-- Older registrations remain available at their own contexts after
    weakening, alongside the current context's actual named members. -/
structure Table (scope : Scope.{u}) where
  locals : List (Local scope)
  older : List Historical.{u}

namespace Table

variable (table : Table scope)

def empty (scope : Scope.{u}) : Table scope := ⟨[], []⟩

def add (entry : Local scope) : Table scope := ⟨entry :: table.locals, table.older⟩

def weaken (weakening : ScopeWeakening scope next) : Table next :=
  ⟨table.locals.map (·.weaken weakening), table.locals.map (fun entry => ⟨scope.total, entry.registration⟩) ++ table.older⟩

def underMotive (binder : Binder scope.total) : Table (scope.underMotive binder) :=
  table.weaken (ScopeWeakening.motive scope binder)

def underExternal (domain : Fibrant.{u+1,u} scope.base) : Table (scope.underExternal domain) :=
  table.weaken (ScopeWeakening.external scope domain)

def bindDecoded {host : Host.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (origin : Origin host scope source code) : Table (scope.decoded code) :=
  (table.weaken (ScopeWeakening.decoded scope code)).add (Local.fresh origin)

def atAddress (address : Nat) : Option (Local scope) := table.locals.find? (fun entry => entry.address == address)

def lookup (context : Context.{u}) (query : Map context russellUniverse.{u}) : Option (ProductHead query) :=
  (table.locals.findSome? fun entry => entry.registration.lookup context query).orElse fun _ =>
    table.older.findSome? fun ⟨_, entry⟩ => entry.lookup context query

theorem add_lookup (entry : Local scope) :
    (table.add entry).lookup scope.total entry.registration.name = some entry.registration.head := by
  simp only [lookup, add, List.findSome?_cons, Registration.lookup_self, Option.orElse_some]

theorem weaken_atAddress (weakening : ScopeWeakening scope next) (address : Nat) :
    (table.weaken weakening).atAddress (address + weakening.offset) = (table.atAddress address).map (·.weaken weakening) := by
  simp only [atAddress, weaken, List.find?_map]
  congr 2
  funext entry
  apply Bool.eq_iff_iff.mpr
  change Nat.beq (entry.address + weakening.offset) (address + weakening.offset) = true ↔ Nat.beq entry.address address = true
  rw [Nat.beq_eq, Nat.beq_eq, Nat.add_right_cancel_iff]

theorem retained_lookup (weakening : ScopeWeakening scope next) (different : next.total ≠ scope.total)
    (query : Map scope.total russellUniverse.{u}) :
    (table.weaken weakening).lookup scope.total query = table.lookup scope.total query := by
  have missing : (table.locals.map (·.weaken weakening)).findSome?
      (fun entry => entry.registration.lookup scope.total query) = none :=
    List.findSome?_eq_none_iff.mpr fun entry _ => entry.registration.lookup_other different query
  simp only [lookup, weaken]
  rw [missing, Option.orElse_none, List.findSome?_append, List.findSome?_map]
  change (table.locals.findSome? (fun entry => entry.registration.lookup scope.total query)).or _ = _
  cases table.locals.findSome? (fun entry => entry.registration.lookup scope.total query) <;> rfl

def scopedHost (host : Host.{u}) : Host.{u} where
  external := host.external
  identity := host.identity
  smallProduct context query := (host.smallProduct context query).orElse fun _ => table.lookup context query

theorem scopedHost_ordinary (host : Host.{u}) {context : Context.{u}} {query : Map context russellUniverse.{u}}
    {head : ProductHead query} (ordinary : host.smallProduct context query = some head) :
    (table.scopedHost host).smallProduct context query = some head := by
  change (host.smallProduct context query).orElse _ = _
  rw [ordinary]
  rfl

theorem scopedHost_retained (host : Host.{u}) {context : Context.{u}} {query : Map context russellUniverse.{u}}
    (miss : host.smallProduct context query = none) :
    (table.scopedHost host).smallProduct context query = table.lookup context query := by
  change (host.smallProduct context query).orElse _ = _
  rw [miss]
  rfl

section Read

variable (host : Host.{u}) (function : RawTerm) (token : Nat)

private abbrev ordinary := SignatureNativeRawSmallApplicationRead.read host scope function token
private abbrev retained := SignatureNativeRawSmallApplicationRead.read (table.scopedHost host) scope function token

/-- The original complete small cut is tried before the scoped host.
    The selected lexical result records the host that accepted it. -/
inductive Result where
  | original (selected : Selected host scope function token) (accepted : ordinary (scope := scope) host function token = some selected)
  | scoped (selected : Selected (table.scopedHost host) scope function token) (miss : ordinary (scope := scope) host function token = none)
      (accepted : retained table host function token = some selected)

def read : Option (Result table host function token) := by
  classical
  exact if miss : ordinary (scope := scope) host function token = none then
    (retained table host function token).attach.map fun picked => .scoped picked.val miss picked.property
  else (ordinary host function token).attach.map fun picked => .original picked.val picked.property

theorem read_ordinary {selected : Selected host scope function token} (accepted : ordinary host function token = some selected) :
    table.read host function token = some (.original selected accepted) := by
  classical
  have present : ordinary (scope := scope) host function token ≠ none := by rw [accepted]; exact Option.some_ne_none _
  simp only [read, dite_eq_right present, Option.attach_eq_some _ ⟨selected, accepted⟩, Option.map_some]

theorem read_retained {selected : Selected (table.scopedHost host) scope function token}
    (miss : ordinary (scope := scope) host function token = none) (accepted : retained table host function token = some selected) :
    table.read host function token = some (.scoped selected miss accepted) := by
  classical
  simp only [read, dite_eq_left miss, Option.attach_eq_some _ ⟨selected, accepted⟩, Option.map_some]

namespace Result

variable {table host function token}

def actualHost : Result table host function token → Host.{u}
  | .original _ _ => host
  | .scoped _ _ _ => table.scopedHost host

def selected : (result : Result table host function token) → Selected result.actualHost scope function token
  | .original selected _ | .scoped selected _ _ => selected

theorem checked (result : Result table host function token) :
    RawTerm.elaborate result.actualHost scope (.infinitaryApply function token) = some result.selected.value :=
  result.selected.checked

end Result
end Read

end Table
end
end NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrations
