import CubicalSignatureKaposiKovacsDisplayedCodeWeakening
import CubicalSignatureKaposiKovacsDisplayedTrackedOlder
import CubicalSignatureKaposiKovacsDisplayedCodeIdentityCompiler

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedCodeWeakening (shift recheck recheck_iff)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes decoded decoded_isSome selectCode)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

/-- Recover a term of an earlier scope, failing at a variable
introduced by the intervening binders. The motive binders remain
bound, and external binders do not change signature indices. -/
def lower (amount : Nat) : Nat → RawTerm → Option RawTerm
  | cutoff, .variable index =>
    if index < cutoff then some (.variable index)
    else if cutoff + amount ≤ index then some (.variable (index - amount)) else none
  | cutoff, .positiveApply fn arg => do
    return .positiveApply (← lower amount cutoff fn) (← lower amount cutoff arg)
  | cutoff, .memberIdentity code first next => do
    return .memberIdentity (← lower amount cutoff code) (← lower amount cutoff first) (← lower amount cutoff next)
  | cutoff, .memberRefl code point => do
    return .memberRefl (← lower amount cutoff code) (← lower amount cutoff point)
  | cutoff, .memberJ code point motive method endpoint proof => do
    return .memberJ (← lower amount cutoff code) (← lower amount cutoff point)
      (← lower amount (cutoff+2) motive) (← lower amount cutoff method)
      (← lower amount cutoff endpoint) (← lower amount cutoff proof)
  | cutoff, .memberBeta code point motive method => do
    return .memberBeta (← lower amount cutoff code) (← lower amount cutoff point)
      (← lower amount (cutoff+2) motive) (← lower amount cutoff method)
  | cutoff, .codeRefl point => do return .codeRefl (← lower amount cutoff point)
  | cutoff, .codeJ point motive method endpoint proof => do
    return .codeJ (← lower amount cutoff point) (← lower amount (cutoff+2) motive)
      (← lower amount cutoff method) (← lower amount cutoff endpoint) (← lower amount cutoff proof)
  | cutoff, .codeBeta point motive method => do
    return .codeBeta (← lower amount cutoff point) (← lower amount (cutoff+2) motive) (← lower amount cutoff method)
  | cutoff, .externalApply fn token => do return .externalApply (← lower amount cutoff fn) token
  | cutoff, .infinitaryProduct token body => do return .infinitaryProduct token (← lower amount cutoff body)
  | cutoff, .infinitaryApply fn token => do return .infinitaryApply (← lower amount cutoff fn) token

theorem lower_shift (amount cutoff : Nat) (source : RawTerm) :
    lower amount cutoff (shift amount cutoff source) = some source := by
  induction source generalizing cutoff with
  | «variable» index =>
    by_cases free : cutoff ≤ index
    · have beforeEnd : cutoff + amount ≤ index + amount := Nat.add_le_add_right free _
      have notBound : ¬ index + amount < cutoff := by omega
      simp only [shift, ite_eq_left free, lower, ite_eq_right notBound, ite_eq_left beforeEnd, Nat.add_sub_cancel]
    · have bound : index < cutoff := Nat.lt_of_not_ge free
      simp only [shift, ite_eq_right free, lower, ite_eq_left bound]
  | _ => simp only [shift, lower, *, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem shift_zero (cutoff : Nat) (source : RawTerm) : shift 0 cutoff source = source := by
  induction source generalizing cutoff with
  | «variable» index => by_cases free : cutoff ≤ index <;> simp [shift, free]
  | _ => simp only [shift, *]

section Env

variable {host : Host.{u}} {scope next : Scope.{u}} {P Q X : Context.{u}}
  {over : Map P scope.total} {nextOver : Map Q next.total}

/-- A displayed context retains witnessed code expressions as well
as variables. It can carry a previous application into a product
body where the actual scope and parameter map have changed. -/
structure Environment (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) where
  locals : Locals host over
  codes : ∀ (source : RawTerm), Option (CheckedCode host over source)

namespace Environment

variable (env : Environment host over)

noncomputable def reader : OtherCodes host :=
  SignatureKaposiKovacsDisplayedCompilationTrace.Trace.atScope over env.codes

noncomputable def weaken (binding : ScopeWeakening scope next) (change : Map Q P)
    (square : change.thenMap over = nextOver.thenMap binding.map) : Environment host nextOver where
  locals := env.locals.weaken binding change square
  codes written :=
    match lower binding.offset 0 written with
    | none => none
    | some previous => (env.codes previous).bind fun code =>
        recheck binding.map change square code written

/-- The new code reader succeeds on a shifted expression precisely
when the old expression has a display and the actual native
rechecking preserves its underlying code along the scope map. -/
theorem weaken_code_iff (binding : ScopeWeakening scope next) (change : Map Q P)
    (square : change.thenMap over = nextOver.thenMap binding.map) (source : RawTerm) :
    ((env.weaken binding change square).codes (shift binding.offset 0 source)).isSome ↔
      ∃ old : CheckedCode host over source, env.codes source = some old ∧
        ∃ code : Term next.total russellUniverse.{u},
          RawTerm.code host next (shift binding.offset 0 source) = some code ∧
            code.name = binding.map.thenMap old.code.name := by
  simp only [weaken, lower_shift]
  cases found : env.codes source with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    intro impossible
    obtain ⟨_, unavailable, _⟩ := impossible
    cases unavailable
  | some old =>
    rw [Option.bind_some, recheck_iff]
    exact ⟨fun displayed => ⟨old, rfl, displayed⟩, fun ⟨_, equal, displayed⟩ => by
      cases Option.some.inj equal
      exact displayed⟩

end Environment

/-- The same displayed compiler for products now carries old
code-valued terms through both kinds of binder. A later selected code
is always checked in the native lifted scope. -/
noncomputable def rules (host : Host.{u}) : Rules host where
  Env := fun _ {_} over => Environment host over
  decoded := fun {_ _ _} read {_ _ _} env value =>
    decoded env.reader env.locals read value
  identity := fun {_ _ _ _ _} first next {_ _ _} env value =>
    fromCodes env.reader first next env.locals value
  enterPositive := fun {scope _ code} _ {_ _ _} env argument predicate =>
    env.weaken (ScopeWeakening.decoded scope code) (predicate.projection.thenMap argument.prior)
      (congrArg predicate.projection.thenMap argument.agrees.symm)
  enterExternal := fun {scope _ domain} _ {_ _ _} env prior _ agrees =>
    env.weaken (ScopeWeakening.external scope domain) prior agrees.symm

private theorem selected_expression (env : Environment host over) (source : RawTerm)
    (compound : ∀ index, source ≠ .variable index) :
    selectCode env.reader env.locals source = env.codes source := by
  cases source with
  | «variable» index => exact (compound index rfl).elim
  | _ => exact SignatureKaposiKovacsDisplayedCompilationTrace.Trace.atScope_here env.codes env.locals _

/-- After any native binder, a previously read expression supplies
the predicate of the next decoded type when its underlying code is
unchanged under the actual source projection. -/
theorem decoded_after_binding (env : Environment host over) (binding : ScopeWeakening scope next)
    (change : Map Q P) (square : change.thenMap over = nextOver.thenMap binding.map)
    {source : RawTerm} {provided : CheckedCode host over source} (available : env.codes source = some provided)
    {code : Term next.total russellUniverse.{u}}
    (checked : RawTerm.code host next (shift binding.offset 0 source) = some code)
    (same : code.name = binding.map.thenMap provided.code.name)
    (compound : ∀ index, shift binding.offset 0 source ≠ .variable index)
    (value : ValueOver (.decoded code) nextOver X) :
    ((rules host).display (.decoded checked) (env.weaken binding change square) value).isSome := by
  let extended := env.weaken binding change square
  have predicate : (extended.codes (shift binding.offset 0 source)).isSome :=
    (env.weaken_code_iff binding change square source).mpr ⟨provided, available, code, checked, same⟩
  change (decoded extended.reader extended.locals checked value).isSome = true
  rw [decoded_isSome, selected_expression extended _ compound]
  exact predicate

open SignatureKaposiKovacsDisplayedExternal (arguments retain sourceDomain)
open SignatureKaposiKovacsDisplayedProductRecursion (genericValue)

/-- Compile a product whose body decodes an inherited compound code.
The earlier predicate is carried by the actual external lift used by
the product compiler, even when the original declaration was an application. -/
theorem external_body_inherits (env : Environment host over)
    {domain : Fibrant.{u+1,u} scope.base} {token : Nat}
    (domainRead : host.external.type scope.base token = some domain)
    {source : RawTerm} {provided : CheckedCode host over source} (available : env.codes source = some provided)
    {code : Term (scope.underExternal domain).total russellUniverse.{u}}
    (checked : RawTerm.code host (scope.underExternal domain) source = some code)
    (same : code.name = (sourceDomain scope domain).family.projection.thenMap provided.code.name)
    (compound : ∀ index, source ≠ .variable index)
    (value : ValueOver (.externalProduct (sourceDomain scope domain) (.decoded code)) over Q) :
    ((rules host).display (.external domainRead (.decoded checked)) env value).isSome := by
  rw (config := { transparency := .default }) [Rules.display, Option.isSome_map]
  let binding := ScopeWeakening.external scope domain
  let retained := retain scope domain (value.prior.thenMap over)
  let change := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
  have square : change.thenMap over = retained.value.thenMap binding.map :=
    Map.equal_of_apply_eq fun point => (retained.over point).symm
  have entry : shift binding.offset 0 source = source := shift_zero _ _
  let extended := env.weaken binding change square
  have chosen : (extended.codes (shift binding.offset 0 source)).isSome :=
    (env.weaken_code_iff binding change square source).mpr ⟨provided, available, code, entry.symm ▸ checked, same⟩
  rw [entry] at chosen
  change (decoded extended.reader extended.locals checked
    (genericValue (.decoded code) (scope := scope.underExternal domain) retained.value)).isSome = true
  rw (config := { transparency := .default }) [decoded_isSome, selected_expression extended _ compound]
  exact chosen

end Env

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes
