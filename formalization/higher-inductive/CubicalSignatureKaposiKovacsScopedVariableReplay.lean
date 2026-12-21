import CubicalSignatureKaposiKovacsBasedSourceReindex

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsScopedVariableReplay

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureComputationScopeReindex (Aligned)
open SignatureFormedValueReplay (ValueChart CoreChart coreReads respectsWeakening)
open SignatureFormedBinderReplay (respectsBasedLocals)
open SignatureBasedSourceReindex (binderOf pointed forgetMap forget_square)
open SignatureKaposiKovacsBasedSourceReindex (codeJ_rechecks codeJ_inverts codeBeta_rechecks codeBeta_inverts)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureExternalProducts (Product)

universe u

noncomputable section

/-- A source change records the actual target variable address and its native value chart
    for every retained lexical reading. New variables can occur at arbitrary other addresses. -/
structure Renaming (old next : Scope.{u}) where
  change : Map next.total old.total
  index : Nat → Nat
  lookup : ∀ {slot : Nat} {first : Value old.total}, old.locals[slot]? = some first →
    ∃ later, next.locals[index slot]? = some later ∧ ValueChart change first later

namespace Renaming

variable {old next : Scope.{u}} (rename : Renaming old next)

def aligned (change : Map next.total old.total) (locals : Aligned (ValueChart change) old.locals next.locals) : Renaming old next :=
  ⟨change, id, locals.lookup⟩

def underIndex (address : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | slot + 2 => address slot + 2

/-- The canonical based map transports the actual proof and endpoint binders, then the
    inherited values through the commuting forgetful square. -/
def underMotive (binder : Binder old.total) : Renaming (old.underMotive binder) (next.underMotive (binderOf rename.change binder)) where
  change := (forgetMap rename.change binder).value
  index := underIndex rename.index
  lookup := by
    intro slot value found
    have locals := respectsBasedLocals rename.change binder
    cases slot with
    | zero =>
      have named : Value.core (SignatureLexical.bound binder).1 = value := Option.some.inj found
      exact ⟨_, rfl, named ▸ locals.1⟩
    | succ nextSlot =>
      cases nextSlot with
      | zero =>
        have named : Value.core (SignatureLexical.bound binder).2 = value := Option.some.inj found
        exact ⟨_, rfl, named ▸ locals.2⟩
      | succ slot =>
        rw [Scope.underMotive_local] at found
        obtain ⟨oldValue, oldRead, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨newValue, newRead, chart⟩ := rename.lookup oldRead
        refine ⟨newValue.weaken (binderOf rename.change binder).forget, ?_, ?_⟩
        · change (next.underMotive (binderOf rename.change binder)).locals[rename.index slot + 2]? = _
          rw [Scope.underMotive_local, newRead]
          rfl
        · exact respectsWeakening (forgetMap rename.change binder) chart

/-- An external binder retains all original signature addresses. Its typed square
    transports the named values rather than imposing a new native read premise. -/
def underExternal (first : Fibrant.{u+1,u} old.base) (last : Fibrant.{u+1,u} next.base)
    (compare : FamilyMap (last.reindex next.parameters).family.projection (first.reindex old.parameters).family.projection rename.change) :
    Renaming (old.underExternal first) (next.underExternal last) where
  change := compare.value
  index := rename.index
  lookup := by
    intro slot firstValue found
    rw [Scope.underExternal_local] at found
    obtain ⟨oldValue, oldRead, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨newValue, newRead, chart⟩ := rename.lookup oldRead
    refine ⟨newValue.weaken (last.reindex next.parameters).family.projection, ?_, respectsWeakening compare chart⟩
    rw [Scope.underExternal_local, newRead]
    rfl

variable (source target : Host.{u})

theorem variableRead {slot : Nat} {first : Value old.total}
    (found : RawTerm.elaborate source old (.variable slot) = some first) :
    ∃ later, RawTerm.elaborate target next (.variable (rename.index slot)) = some later ∧ ValueChart rename.change first later :=
  rename.lookup found

theorem coreVariable {slot : Nat} {first : Synthesized old.total}
    (found : (RawTerm.elaborate source old (.variable slot)).bind Value.eraseCore = some first) :
    ∃ later, (RawTerm.elaborate target next (.variable (rename.index slot))).bind Value.eraseCore = some later ∧
      CoreChart rename.change first later := by
  obtain ⟨value, read, erased⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨nextValue, checked, related⟩ := rename.variableRead source target read
  obtain ⟨later, selected, chart⟩ := coreReads.erase related first erased
  exact ⟨later, Option.bind_eq_some_iff.mpr ⟨nextValue, checked, selected⟩, chart⟩

end Renaming

private theorem asCode_iff {A : Context.{u}} {value : Value A} {code : Term A russellUniverse.{u}} :
    Host.asCode value = some code ↔ value.eraseCore = some (.code code) := by
  unfold Host.asCode
  cases erased : value.eraseCore with
  | none => simp
  | some output => cases output <;> simp

theorem code_iff_erase {host : Host.{u}} {scope : Scope.{u}} {raw : RawTerm} {code : Term scope.total russellUniverse.{u}} :
    RawTerm.code host scope raw = some code ↔
      (RawTerm.elaborate host scope raw).bind Value.eraseCore = some (.code code) := by
  change ((RawTerm.elaborate host scope raw).bind Host.asCode = some code) ↔ _
  simp only [Option.bind_eq_some_iff, asCode_iff]

namespace Renaming

variable {old next : Scope.{u}} (rename : Renaming old next) (source target : Host.{u})

theorem codeVariable {slot : Nat} {first : Term old.total russellUniverse.{u}}
    (found : RawTerm.code source old (.variable slot) = some first) :
    ∃ later, RawTerm.code target next (.variable (rename.index slot)) = some later ∧ later.name = rename.change.thenMap first.name := by
  obtain ⟨later, read, chart⟩ := rename.coreVariable source target (code_iff_erase.mp found)
  cases chart with
  | code name => exact ⟨_, code_iff_erase.mpr read, name⟩

/-- Run the full code-J checker again after moving all variable operands. The motive
    variable is renamed in the actual opened scope, so it may use the bound universe
    endpoint or any inherited typed value. The proof keeps its whole decoded line. -/
theorem codeJ_variables (converts : ConversionReplay source.identity target.identity)
    {start motive method endpoint proof : Nat} {original : Value old.total}
    (found : RawTerm.elaborate source old
      (.codeJ (.variable start) (.variable motive) (.variable method) (.variable endpoint) (.variable proof)) = some original) :
    ∃ later,
      RawTerm.elaborate target next (.codeJ (.variable (rename.index start)) (.variable (underIndex rename.index motive))
        (.variable (rename.index method)) (.variable (rename.index endpoint)) (.variable (rename.index proof))) = some later ∧
      ValueChart rename.change original later := by
  obtain ⟨point, pointRead, first, rfl⟩ := codeJ_inverts source found
  obtain ⟨nextPoint, startRead, startName⟩ := rename.codeVariable source target pointRead
  obtain ⟨nextCode, bodyRead, bodyName⟩ := (rename.underMotive first.binder).codeVariable source target first.premises.codeAt
  obtain ⟨nextMethod, methodRead, methodChart⟩ := rename.coreVariable source target first.premises.methodAt
  obtain ⟨nextEndpoint, endpointRead, endpointChart⟩ := rename.coreVariable source target first.endpointAt
  obtain ⟨nextProof, proofRead, proofChart⟩ := rename.coreVariable source target first.proofAt
  obtain ⟨later, accepted, chart⟩ := codeJ_rechecks source target converts rename.change first startRead startName bodyRead bodyName
    methodRead methodChart endpointRead endpointChart proofRead proofChart
  exact ⟨_, accepted, .core chart⟩

/-- The raw β case uses the same two opened variables and replays its complete
    propositional computation witness. -/
theorem codeBeta_variables (converts : ConversionReplay source.identity target.identity)
    {start motive method : Nat} {original : Value old.total}
    (found : RawTerm.elaborate source old (.codeBeta (.variable start) (.variable motive) (.variable method)) = some original) :
    ∃ later, RawTerm.elaborate target next (.codeBeta (.variable (rename.index start)) (.variable (underIndex rename.index motive))
      (.variable (rename.index method))) = some later ∧ ValueChart rename.change original later := by
  obtain ⟨point, pointRead, prior, rfl⟩ := codeBeta_inverts source found
  obtain ⟨nextPoint, startRead, startName⟩ := rename.codeVariable source target pointRead
  obtain ⟨nextCode, bodyRead, bodyName⟩ := (rename.underMotive (.codes point.name)).codeVariable source target prior.codeAt
  obtain ⟨nextMethod, methodRead, methodChart⟩ := rename.coreVariable source target prior.methodAt
  obtain ⟨later, accepted, chart⟩ := codeBeta_rechecks source target converts rename.change prior startRead startName bodyRead bodyName
    methodRead methodChart
  exact ⟨.core later, accepted, .core chart⟩

end Renaming

section InfinitaryProducts

private theorem product_names {A D : Context.{u}} (change : Map D A)
    (first : Fibrant.{u+1,u} A) {last : Fibrant.{u+1,u} D} (domainEq : first.reindex change = last)
    (body : Term first.family.total russellUniverse.{u}) (shifted : Term last.family.total russellUniverse.{u})
    (name : shifted.name = (first.family.realizedMap change (congrArg Fibrant.family domainEq)).value.thenMap body.name) :
    (Product.form ⟨last, shifted⟩).name = change.thenMap (Product.form ⟨first, body⟩).name := by
  cases domainEq
  let original : Product A := ⟨first, body⟩
  have codes : (Product.form ⟨first.reindex change, shifted⟩).name = (original.reindex change).form.name :=
    congrArg (fun code => SmallDisplayedProducts.code (first.reindex change) (Russell.decodeFibrant code)) name
  exact codes.trans (original.form_reindex change)

variable {old next : Scope.{u}} (rename : Renaming old next) (source target : Host.{u})

/-- Recheck an actual external product code with a variable codomain. The external
    host must select the displayed old and new domains at this particular token, and
    the selected domains over the two scopes must be the canonical reindexing. -/
theorem Renaming.infinitaryProductVariable
    {token bodySlot : Nat} {original : Term old.total russellUniverse.{u}}
    {first : Fibrant.{u+1,u} old.base} {last : Fibrant.{u+1,u} next.base}
    (domainRead : source.external.type old.base token = some first)
    (shiftedDomain : target.external.type next.base token = some last)
    (domains : (first.reindex old.parameters).reindex rename.change = last.reindex next.parameters)
    (found : RawTerm.code source old (.infinitaryProduct token (.variable bodySlot)) = some original) :
    ∃ moved, RawTerm.code target next (.infinitaryProduct token (.variable (rename.index bodySlot))) = some moved ∧
      moved.name = rename.change.thenMap original.name := by
  obtain ⟨value, checked, code⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨external, externalAt, body, bodyAt, rfl⟩ := (RawTerm.infinitary_product_iff source old token (.variable bodySlot) value).mp checked
  have selected : external = first := Option.some.inj (externalAt.symm.trans domainRead)
  subst external
  have oldCode : (Product.form ⟨first.reindex old.parameters, body⟩) = original := Option.some.inj code
  let compare := (first.reindex old.parameters).family.realizedMap rename.change (congrArg Fibrant.family domains)
  obtain ⟨shifted, bodyRead, names⟩ := (rename.underExternal first last compare).codeVariable source target bodyAt
  let moved := Product.form ⟨last.reindex next.parameters, shifted⟩
  have accept := (RawTerm.infinitary_product_iff target next token (.variable (rename.index bodySlot)) (.core (.code moved))).mpr
    ⟨last, shiftedDomain, shifted, bodyRead, rfl⟩
  exact ⟨moved, Option.bind_eq_some_iff.mpr ⟨_, accept, rfl⟩,
    (product_names rename.change (first.reindex old.parameters) domains body shifted names).trans
      (congrArg (fun coded : Term old.total russellUniverse.{u} => rename.change.thenMap coded.name) oldCode)⟩

private theorem external_domain_underMotive (binder : Binder old.total)
    (first : Fibrant.{u+1,u} old.base) (last : Fibrant.{u+1,u} next.base)
    (domains : (first.reindex old.parameters).reindex rename.change = last.reindex next.parameters) :
    (first.reindex (old.underMotive binder).parameters).reindex (rename.underMotive binder).change =
      last.reindex (next.underMotive (binderOf rename.change binder)).parameters := by
  let transport := (rename.underMotive binder).change
  let newForget := (binderOf rename.change binder).forget
  let original := first.reindex old.parameters
  have square : transport.thenMap binder.forget = newForget.thenMap rename.change := forget_square rename.change binder
  change (first.reindex (binder.forget.thenMap old.parameters)).reindex transport = last.reindex (newForget.thenMap next.parameters)
  have sourceOpening := congrArg (fun family => family.reindex transport) (first.reindex_compose old.parameters binder.forget).symm
  have moving := (original.reindex_compose binder.forget transport).trans
    ((congrArg original.reindex square).trans (original.reindex_compose rename.change newForget).symm)
  have targetOpening := (congrArg (fun family => family.reindex newForget) domains).trans
    (last.reindex_compose next.parameters newForget)
  exact sourceOpening.trans (moving.trans targetOpening)

/-- Recheck the whole raw code eliminator with a genuinely opened external dependent
    product motive. The inherited slots receive the same reindexing through both
    openings; the result retains the complete native member chart. -/
theorem Renaming.codeJ_infinitary_motive (converts : ConversionReplay source.identity target.identity)
    {start bodySlot method endpoint proof token : Nat} {original : Value old.total}
    {first : Fibrant.{u+1,u} old.base} {last : Fibrant.{u+1,u} next.base}
    (domainRead : source.external.type old.base token = some first)
    (shiftedDomain : target.external.type next.base token = some last)
    (domains : (first.reindex old.parameters).reindex rename.change = last.reindex next.parameters)
    (found : RawTerm.elaborate source old (.codeJ (.variable start) (.infinitaryProduct token (.variable bodySlot))
      (.variable method) (.variable endpoint) (.variable proof)) = some original) :
    ∃ later, RawTerm.elaborate target next
      (.codeJ (.variable (rename.index start)) (.infinitaryProduct token (.variable (underIndex rename.index bodySlot)))
        (.variable (rename.index method)) (.variable (rename.index endpoint)) (.variable (rename.index proof))) = some later ∧
      ValueChart rename.change original later := by
  obtain ⟨point, pointRead, prior, rfl⟩ := codeJ_inverts source found
  obtain ⟨nextPoint, startRead, startName⟩ := rename.codeVariable source target pointRead
  obtain ⟨nextCode, bodyRead, bodyName⟩ := (rename.underMotive prior.binder).infinitaryProductVariable source target
    domainRead shiftedDomain (external_domain_underMotive rename prior.binder first last domains) prior.premises.codeAt
  obtain ⟨nextMethod, methodRead, methodChart⟩ := rename.coreVariable source target prior.premises.methodAt
  obtain ⟨nextEndpoint, endpointRead, endpointChart⟩ := rename.coreVariable source target prior.endpointAt
  obtain ⟨nextProof, proofRead, proofChart⟩ := rename.coreVariable source target prior.proofAt
  obtain ⟨later, accepted, chart⟩ := codeJ_rechecks source target converts rename.change prior startRead startName bodyRead bodyName
    methodRead methodChart endpointRead endpointChart proofRead proofChart
  exact ⟨_, accepted, .core chart⟩

end InfinitaryProducts

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsScopedVariableReplay
