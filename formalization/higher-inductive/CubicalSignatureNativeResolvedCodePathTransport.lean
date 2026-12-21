import CubicalSignatureNativeResolvedCodePathReader

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodePathTransport

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeInstalledCodePathSpines (ResolvedEntry Functions LexicalPath)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeRawGroundCodePaths (advanceShared advanceShared_resolved_older resolvedFresh)
open SignatureNativeResolvedCodePathReader

universe u

noncomputable section

private theorem line_ext {A : Context.{u}} {left right : NamedLine A russellUniverse.{u}}
    (values : @left.value = @right.value) (ends : left.endpoint = right.endpoint) : left = right := by
  cases left
  cases right
  cases values
  cases ends
  rfl

/-- Weakening both kinds of lexical value preserves the entire reflected code line. -/
theorem weaken_code_path {A D : Context.{u}} (change : Map D A) (value : Value A)
    {type proof} (reads : value.eraseCore = some (.codePath type proof)) :
    ∃ nextType nextProof, (value.weaken change).eraseCore = some (.codePath nextType nextProof) ∧
      SignatureLexical.largeLine nextType nextProof = (SignatureLexical.largeLine type proof).substitute change := by
  cases value with
  | core entry =>
    have same : entry = .codePath type proof := Option.some.inj reads
    subst entry
    refine ⟨_, _, rfl, line_ext rfl ?_⟩
    funext side
    cases side <;> rfl
  | bound description term over =>
    rcases description with ⟨base, formation, parameters⟩
    cases formation with
    | codeIdentity first last =>
      have same : some (SignatureLargeApplication.reflectCodePath parameters ⟨first.name, last.name⟩ term over) =
          some (.codePath type proof) := reads
      dsimp only [SignatureLargeApplication.reflectCodePath] at same
      cases Option.some.inj same
      refine ⟨_, _, rfl, line_ext rfl ?_⟩
      funext side
      cases side <;> rfl
    | universeType | decoded _ | inductiveProduct _ _ | externalProduct _ _ => cases reads

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

private theorem lexical_weaken {next : Scope.{u}} {address newAddress : Nat}
    (before : LexicalPath host scope (.variable address)) (change : Map next.total scope.total)
    (lookup : next.locals[newAddress]? = scope.locals[address]?.map (Value.weaken change)) :
    ∃ after : LexicalPath host next (.variable newAddress), after.line = before.line.substitute change := by
  have reads : (scope.locals[address]?).bind Value.eraseCore = some (.codePath before.type before.path) := before.checked
  obtain ⟨value, stored, valueReads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨type, proof, afterReads, line⟩ := weaken_code_path change value valueReads
  refine ⟨⟨type, proof, ?_⟩, line⟩
  change (next.locals[newAddress]?).bind Value.eraseCore = _
  rw [lookup, stored, Option.map_some, Option.bind_some]
  exact afterReads

theorem lexical_advance {address : Nat} (before : LexicalPath host scope (.variable address))
    (form : SignatureLexicalTypeClosure.TypeForm scope.total) :
    ∃ after : LexicalPath host (scope.bind form) (.variable (address + 1)),
      after.line = before.line.substitute (baseProjection form) := by
  apply lexical_weaken before (baseProjection form)
  exact List.getElem?_map

/-- The later declaration pulls the old line along precisely the old-argument map of its installation. -/
theorem selected_advance {written : RawType} (entry : ResolvedEntry host site) (head : Head host site written)
    (X : head.next.models.Obj) :
    (SignatureNativeCodeLinePullbacks.readLine ((Geometry.display (entry.advance head)).family X).classify).substitute
        (Geometry.sectionAt (entry.advance head) X) =
      ((SignatureNativeCodeLinePullbacks.readLine
        ((Geometry.display entry).family (head.installation.restriction.functor.obj X)).classify).substitute
          (Geometry.sectionAt entry (head.installation.restriction.functor.obj X))).substitute
            (head.installation.arity.map X) :=
  (Geometry.selectedLine (entry.advance head) X).trans
    (congrArg (fun line => line.substitute (head.installation.arity.map X))
      (Geometry.selectedLine entry (head.installation.restriction.functor.obj X)).symm)

theorem observes_advance {written : RawType} {address : Nat} (entry : ResolvedEntry host site)
    (head : Head host site written) (before : LexicalPath host scope (.variable address))
    (after : LexicalPath host (scope.bind head.formation) (.variable (address + 1)))
    (line : after.line = before.line.substitute (baseProjection head.formation)) (seen : Observes entry before) :
    Observes (entry.advance head) after := by
  intro X
  refine (selected_advance entry head X).trans ((congrArg (fun path => path.substitute (head.installation.arity.map X))
    (seen (head.installation.restriction.functor.obj X))).trans ?_)
  rw [line]
  exact congrArg before.line.substitute (head.installation.lexical X).symm

/-- Every actual later declaration replays the old variable at its successor address. -/
theorem read_advance {written : RawType} {address : Nat} (functions : Functions host site) (head : Head host site written)
    {packet : Read host site (.variable address)} (stored : functions.resolvedAt address = some packet.entry) :
    ∃ later : Read host head.bound (.variable (address + 1)),
      later.entry = packet.entry.advance head ∧ read (advanceShared functions head) (.variable (address + 1)) = some later := by
  obtain ⟨lexical, line⟩ := lexical_advance packet.lexical head.formation
  have seen := observes_advance packet.entry head packet.lexical lexical line packet.observes
  have retained : (advanceShared functions head).resolvedAt (address + 1) = some (packet.entry.advance head) := by
    rw [advanceShared_resolved_older, stored]
    rfl
  exact ⟨⟨packet.entry.advance head, lexical, seen⟩, rfl, read_replays _ retained lexical seen⟩

/-- An external opening preserves the variable address and reads the whole earlier proof. -/
theorem read_external {address : Nat} (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base)
    {packet : Read host site (.variable address)} (stored : functions.resolvedAt address = some packet.entry) :
    ∃ later : Read host (site.externalBinder domain) (.variable address),
      later.entry = packet.entry.externalBinder domain ∧
        read (functions.externalBinder domain) (.variable address) = some later := by
  let weaken := (domain.reindex scope.parameters).family.projection
  let prior := oldInput site.parameter domain
  obtain ⟨lexical, line⟩ := lexical_weaken (next := scope.underExternal domain) (newAddress := address)
    packet.lexical weaken (scope.underExternal_local domain address)
  let moved := packet.entry.externalBinder domain
  have seen : Observes moved lexical := by
    intro X
    calc
      _ = (packet.lexical.line.substitute (site.chart X)).substitute (prior.map X) :=
        (Geometry.selectedLine moved X).trans (congrArg (fun path => path.substitute (prior.map X))
          ((Geometry.selectedLine packet.entry X).symm.trans (packet.observes X)))
      _ = _ := by
        rw [line]
        exact congrArg packet.lexical.line.substitute (site.external_chart_old domain X).symm
  have retained : (functions.externalBinder domain).resolvedAt address = some moved := by
    rw [Functions.externalBinder_resolvedAt, stored]
    rfl
  exact ⟨⟨moved, lexical, seen⟩, rfl, read_replays _ retained lexical seen⟩

/-- A positive opening shifts the variable address and reads the whole proof in its actual pulled scope. -/
theorem read_positive {address : Nat} (functions : Functions host site) {source : RawTerm}
    {code : Term scope.total russellUniverse.{u}} (binder : Positive host site source code)
    {packet : Read host site (.variable address)} (stored : functions.resolvedAt address = some packet.entry) :
    ∃ later : Read host binder.opened (.variable (address + 1)),
      later.entry = packet.entry.positiveBinder binder ∧
        read (functions.positiveBinder binder) (.variable (address + 1)) = some later := by
  let weaken := (Russell.decodeFibrant code.name).family.projection
  have lookup : (scope.decoded code).locals[address + 1]? = scope.locals[address]?.map (Value.weaken weaken) :=
    List.getElem?_map
  obtain ⟨lexical, line⟩ := lexical_weaken (next := scope.decoded code) (newAddress := address + 1)
    packet.lexical weaken lookup
  let moved := packet.entry.positiveBinder binder
  have seen : Observes moved lexical := by
    intro X
    calc
      _ = (packet.lexical.line.substitute (site.chart X)).substitute (binder.prior.map X) :=
        (Geometry.selectedLine moved X).trans (congrArg (fun path => path.substitute (binder.prior.map X))
          ((Geometry.selectedLine packet.entry X).symm.trans (packet.observes X)))
      _ = _ := by
        rw [line]
        exact congrArg packet.lexical.line.substitute (binder.chart_prior X).symm
  have retained : (functions.positiveBinder binder).resolvedAt (address + 1) = some moved := by
    rw [Functions.positiveBinder_resolvedOlder, stored]
    rfl
  exact ⟨⟨moved, lexical, seen⟩, rfl, read_replays _ retained lexical seen⟩

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodePathTransport
