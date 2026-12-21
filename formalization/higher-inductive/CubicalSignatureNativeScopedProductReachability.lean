import CubicalSignatureNativeScopedProductRegistrations

namespace NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrations.Table

open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureSurface.Binding (fromPoint)

universe u

noncomputable section

private def entries {scope : Scope.{u}} (table : Table scope) : List Historical.{u} :=
  table.locals.map fun entry => ⟨scope.total, entry.registration⟩

private def assembled (scope : Scope.{u}) (host : Host.{u}) (already : List Historical.{u}) : Host.{u} :=
  (⟨[], already⟩ : Table scope).scopedHost host

private def codeBinder (host : Host.{u}) (scope : Scope.{u}) (point : RawTerm) : Option (Binder scope.total) :=
  (RawTerm.code host scope point).bind fun code => fromPoint (.code code)

private def memberBinder (host : Host.{u}) (scope : Scope.{u}) (code point : RawTerm) : Option (Binder scope.total) := do
  let domain ← RawTerm.code host scope code
  let member ← (RawTerm.elaborate host scope point).bind (host.atMember domain)
  fromPoint (.member domain.name member)

/-- Follow the actual binder openings of the written term. At a J or β
    node the already checked start determines the scope of its motive. -/
private def collect (host : Host.{u}) : {scope : Scope.{u}} → Table scope → RawTerm → List Historical.{u} → List Historical.{u}
  | _, _, .variable _, _ => []
  | _, table, .externalApply function _, seen | _, table, .infinitaryApply function _, seen =>
    collect host table function seen
  | _, table, .positiveApply function argument, seen =>
    let before := collect host table function seen
    before ++ collect host table argument (seen ++ before)
  | _, table, .memberIdentity code first last, seen =>
    let domain := collect host table code seen
    let lower := collect host table first (seen ++ domain)
    let upper := collect host table last (seen ++ domain ++ lower)
    domain ++ lower ++ upper
  | _, table, .memberRefl code point, seen =>
    let domain := collect host table code seen
    domain ++ collect host table point (seen ++ domain)
  | _, table, .codeRefl point, seen => collect host table point seen
  | scope, table, .infinitaryProduct token body, seen =>
    match host.external.type scope.base token with
    | none => []
    | some domain =>
      let opened := table.underExternal domain
      let added := entries opened
      added ++ collect host opened body (seen ++ added)
  | scope, table, .codeJ point motive method reached proof, seen =>
    let start := collect host table point seen
    let motiveEntries := match codeBinder (assembled scope host (seen ++ start)) scope point with
      | none => []
      | some binder =>
        let opened := table.underMotive binder
        let added := entries opened
        added ++ collect host opened motive (seen ++ start ++ added)
    let methodEntries := collect host table method (seen ++ start ++ motiveEntries)
    let endpointEntries := collect host table reached (seen ++ start ++ motiveEntries ++ methodEntries)
    let proofEntries := collect host table proof (seen ++ start ++ motiveEntries ++ methodEntries ++ endpointEntries)
    start ++ motiveEntries ++ methodEntries ++ endpointEntries ++ proofEntries
  | scope, table, .codeBeta point motive method, seen =>
    let start := collect host table point seen
    let motiveEntries := match codeBinder (assembled scope host (seen ++ start)) scope point with
      | none => []
      | some binder =>
        let opened := table.underMotive binder
        let added := entries opened
        added ++ collect host opened motive (seen ++ start ++ added)
    start ++ motiveEntries ++ collect host table method (seen ++ start ++ motiveEntries)
  | scope, table, .memberJ code point motive method reached proof, seen =>
    let domain := collect host table code seen
    let start := collect host table point (seen ++ domain)
    let motiveEntries := match memberBinder (assembled scope host (seen ++ domain ++ start)) scope code point with
      | none => []
      | some binder =>
        let opened := table.underMotive binder
        let added := entries opened
        added ++ collect host opened motive (seen ++ domain ++ start ++ added)
    let methodEntries := collect host table method (seen ++ domain ++ start ++ motiveEntries)
    let endpointEntries := collect host table reached (seen ++ domain ++ start ++ motiveEntries ++ methodEntries)
    let proofEntries := collect host table proof (seen ++ domain ++ start ++ motiveEntries ++ methodEntries ++ endpointEntries)
    domain ++ start ++ motiveEntries ++ methodEntries ++ endpointEntries ++ proofEntries
  | scope, table, .memberBeta code point motive method, seen =>
    let domain := collect host table code seen
    let start := collect host table point (seen ++ domain)
    let motiveEntries := match memberBinder (assembled scope host (seen ++ domain ++ start)) scope code point with
      | none => []
      | some binder =>
        let opened := table.underMotive binder
        let added := entries opened
        added ++ collect host opened motive (seen ++ domain ++ start ++ added)
    domain ++ start ++ motiveEntries ++ collect host table method (seen ++ domain ++ start ++ motiveEntries)
termination_by structural _ _ source _ => source

variable {scope : Scope.{u}} (table : Table scope) (host : Host.{u}) (source : RawTerm)

/-- Supply one scoped host with the registrations at every contextual
    opening reached from the original written term. -/
def extendFor : Table scope :=
  ⟨table.locals, table.older ++ collect (table.scopedHost host) table source []⟩

theorem extendFor_locals : (table.extendFor host source).locals = table.locals := rfl

theorem extendFor_atAddress (address : Nat) :
    (table.extendFor host source).atAddress address = table.atAddress address := rfl

/-- A successful external opening stores each old local at its exact
    transported name in the opened context. -/
theorem extendFor_external {token : Nat} {body : RawTerm} {domain : Fibrant.{u+1,u} scope.base}
    (found : host.external.type scope.base token = some domain)
    {entry : Local scope} (available : entry ∈ table.locals) :
    (⟨(scope.underExternal domain).total, (entry.weaken (ScopeWeakening.external scope domain)).registration⟩ : Historical.{u}) ∈
      (table.extendFor host (.infinitaryProduct token body)).older := by
  change _ ∈ table.older ++ collect (table.scopedHost host) table (.infinitaryProduct token body) []
  rw [collect]
  change _ ∈ table.older ++ (match host.external.type scope.base token with
    | none => []
    | some domain =>
      entries (table.underExternal domain) ++ collect (table.scopedHost host) (table.underExternal domain) body
        ([] ++ entries (table.underExternal domain)))
  rw [found]
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun (item : Local (scope.underExternal domain)) =>
      (⟨(scope.underExternal domain).total, item.registration⟩ : Historical.{u}))
      (List.mem_map_of_mem (f := fun item => item.weaken (ScopeWeakening.external scope domain)) available)))

theorem extendFor_variable (slot : Nat) : table.extendFor host (.variable slot) = table := by
  cases table
  simp [extendFor, collect]

private theorem extended_host :
    (table.extendFor host source).scopedHost host = assembled scope (table.scopedHost host) (collect (table.scopedHost host) table source []) := by
  apply congrArg (fun lookup => ({ external := host.external, identity := host.identity, smallProduct := lookup } : Host.{u}))
  funext context query
  change (host.smallProduct context query).orElse (fun _ => (table.extendFor host source).lookup context query) =
    ((host.smallProduct context query).orElse (fun _ => table.lookup context query)).orElse fun _ =>
      (collect (table.scopedHost host) table source []).findSome? (fun entry => entry.2.lookup context query)
  cases ordinary : host.smallProduct context query with
  | some head => simp only [Option.orElse_some]
  | none =>
    simp only [Option.orElse_none, lookup, extendFor, List.findSome?_append]
    cases registered : table.locals.findSome? (fun entry => entry.registration.lookup context query) with
    | some head => simp only [Option.orElse_some]
    | none =>
      simp only [Option.orElse_none]
      cases previous : table.older.findSome? (fun entry => entry.2.lookup context query) <;> rfl

/-- The registered context of a β motive is the one chosen by the real
    start checker under the registrations reached in its written start. -/
theorem extendFor_codeBeta {point motive method : RawTerm} {first : SignatureSurface.Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code ((table.extendFor host point).scopedHost host) scope point = some first)
    {entry : Local scope} (available : entry ∈ table.locals) :
    let binder := Binder.codes first.name
    (⟨(scope.underMotive binder).total, (entry.weaken (ScopeWeakening.motive scope binder)).registration⟩ : Historical.{u}) ∈
      (table.extendFor host (.codeBeta point motive method)).older := by
  rw [extended_host] at checked
  let binder := Binder.codes first.name
  have bound : codeBinder (assembled scope (table.scopedHost host) ([] ++ collect (table.scopedHost host) table point []))
      scope point = some binder := by
    rw [List.nil_append, codeBinder, checked, Option.bind_some]
    rfl
  change _ ∈ table.older ++ collect (table.scopedHost host) table (.codeBeta point motive method) []
  rw [collect, bound]
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_map_of_mem (f := fun (item : Local (scope.underMotive binder)) =>
    (⟨(scope.underMotive binder).total, item.registration⟩ : Historical.{u}))
    (List.mem_map_of_mem (f := fun item => item.weaken (ScopeWeakening.motive scope binder)) available)

theorem extendFor_codeJ {point motive method reached proof : RawTerm}
    {first : SignatureSurface.Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code ((table.extendFor host point).scopedHost host) scope point = some first)
    {entry : Local scope} (available : entry ∈ table.locals) :
    let binder := Binder.codes first.name
    (⟨(scope.underMotive binder).total, (entry.weaken (ScopeWeakening.motive scope binder)).registration⟩ : Historical.{u}) ∈
      (table.extendFor host (.codeJ point motive method reached proof)).older := by
  rw [extended_host] at checked
  let binder := Binder.codes first.name
  have bound : codeBinder (assembled scope (table.scopedHost host) ([] ++ collect (table.scopedHost host) table point []))
      scope point = some binder := by
    rw [List.nil_append, codeBinder, checked, Option.bind_some]
    rfl
  change _ ∈ table.older ++ collect (table.scopedHost host) table (.codeJ point motive method reached proof) []
  rw [collect, bound]
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_map_of_mem (f := fun (item : Local (scope.underMotive binder)) =>
    (⟨(scope.underMotive binder).total, item.registration⟩ : Historical.{u}))
    (List.mem_map_of_mem (f := fun item => item.weaken (ScopeWeakening.motive scope binder)) available)

theorem extendFor_lookup {context : Context.{u}} {query : Map context russellUniverse.{u}}
    {registered : SignatureExternalProducts.ProductHead query} (prior : table.lookup context query = some registered) :
    (table.extendFor host source).lookup context query = some registered := by
  cases active : table.locals.findSome? (fun entry => entry.registration.lookup context query) with
  | some head => simpa only [lookup, extendFor, active, Option.orElse_some] using prior
  | none =>
    have previous : table.older.findSome? (fun entry => entry.2.lookup context query) = some registered := by
      simpa only [lookup, active, Option.orElse_none] using prior
    simp only [lookup, extendFor, active, Option.orElse_none, List.findSome?_append, previous, Option.or]

theorem extendFor_registered {context : Context.{u}} {query : Map context russellUniverse.{u}}
    {registered : SignatureExternalProducts.ProductHead query}
    (prior : (table.scopedHost host).smallProduct context query = some registered) :
    ((table.extendFor host source).scopedHost host).smallProduct context query = some registered := by
  cases ordinary : host.smallProduct context query with
  | none =>
    rw [table.scopedHost_retained host ordinary] at prior
    rw [(table.extendFor host source).scopedHost_retained host ordinary]
    exact table.extendFor_lookup host source prior
  | some found =>
    rw [table.scopedHost_ordinary host ordinary] at prior
    exact ((table.extendFor host source).scopedHost_ordinary host ordinary).trans prior

end
end NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrations.Table
