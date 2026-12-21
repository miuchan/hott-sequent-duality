import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalSignatureKaposiKovacsDisplayedProductRecursion

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCompiler

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields readback)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedLocalCodes
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

/-- Separate the selected display of a code expression from the
original source check. Variables are always read from the displayed
declarations that actually introduced them. -/
abbrev OtherCodes (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}, Locals host over →
    (source : RawTerm) → Option (CheckedCode host over source)

def noOtherCodes : OtherCodes host := fun _ _ => none

noncomputable def selectCode (other : OtherCodes host) (locals : Locals host over) :
    (source : RawTerm) → Option (CheckedCode host over source)
  | .variable index => locals index
  | source => other locals source

theorem select_variable (other : OtherCodes host) (locals : Locals host over) (index : Nat) :
    selectCode other locals (.variable index) = locals index := rfl

/-- Recover the displayed predicate at the code already selected by
the source checker. Determinism supplies their exact type comparison. -/
noncomputable def evaluatedCode (other : OtherCodes host) (locals : Locals host over)
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (known : RawTerm.code host scope source = some code) :
    Option (CodeWitness (over.thenMap code.name)) :=
  (selectCode other locals source).map fun (result : CheckedCode host over source) =>
    let same : result.code = code := Option.some.inj (result.checked.symm.trans known)
    cast (congrArg (fun term => CodeWitness (over.thenMap term.name)) same) result.witness

theorem evaluatedCode_isSome (other : OtherCodes host) (locals : Locals host over)
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (known : RawTerm.code host scope source = some code) :
    (evaluatedCode other locals known).isSome = (selectCode other locals source).isSome :=
  Option.isSome_map

private noncomputable def memberRead {code : Term scope.total russellUniverse.{u}}
    (value : ValueOver (.decoded code) over Q) : Map Q Russell.decoded.{u}.total :=
  value.value.thenMap (Russell.decoded.reindexFamilyMap code.name).value

private theorem member_agrees {code : Term scope.total russellUniverse.{u}}
    (value : ValueOver (.decoded code) over Q) :
    (memberRead value).thenMap Russell.decoded.projection = value.prior.thenMap (over.thenMap code.name) :=
  congrArg (fun map => map.thenMap code.name) value.agrees

/-- Evaluate the selected code predicate on the original element in
the actual argument or result context of a recursive type reading. -/
noncomputable def decoded (other : OtherCodes host) (locals : Locals host over)
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (known : RawTerm.code host scope source = some code) (value : ValueOver (.decoded code) over Q) :
    Option (Formed Q) :=
  (evaluatedCode other locals known).map fun witness =>
    .small (Russell.decodeFibrant (witness.apply value.prior (memberRead value) (member_agrees value)))

theorem decoded_isSome (other : OtherCodes host) (locals : Locals host over)
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (known : RawTerm.code host scope source = some code) (value : ValueOver (.decoded code) over Q) :
    (decoded other locals known value).isSome = (selectCode other locals source).isSome := by
  simp only [decoded, evaluatedCode, Option.isSome_map]

abbrev CodeIdentities (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {first next a b}
    (_firstRead : RawTerm.code host scope first = some a)
    (_nextRead : RawTerm.code host scope next = some b)
    {P Q : Context.{u}} {over : Map P scope.total}, Locals host over →
    ValueOver (.codeIdentity a b) over Q → Option (Formed Q)

def noCodeIdentities : CodeIdentities host :=
  fun {_ _ _ _ _} _ _ {_ _ _} _ _ => none

/-- When the type reader enters either product binder, transport the
stored predicates along its actual pair of original and displayed
scope maps. The source variable indices are given by that binder. -/
noncomputable def rules (other : OtherCodes host) (identities : CodeIdentities host) : Rules host where
  Env := fun _ {_} over => Locals host over
  decoded := fun {_ _ _} read {_ _ _} locals value => decoded other locals read value
  identity := identities
  enterPositive := fun {scope _ code} _ {_ _ _} locals argument predicate =>
    locals.weaken (ScopeWeakening.decoded scope code) (predicate.projection.thenMap argument.prior)
      (congrArg predicate.projection.thenMap argument.agrees.symm)
  enterExternal := fun {scope _ domain} _ {_ _ _} locals prior _ agrees =>
    locals.weaken (ScopeWeakening.external scope domain) prior agrees.symm

structure Step (formation : TypeForm scope.total) (over : Map P scope.total) where
  family : Formed (FieldContext formation over)
  locals : Locals host (fieldErase family)

noncomputable def compileField (other : OtherCodes host) (identities : CodeIdentities host)
    (locals : Locals host over) {written : RawType} {formation : TypeForm scope.total}
    (checked : Recipe host scope written formation) : Option (Step (host := host) formation over) :=
  match checked with
  | .universeType _ => some ⟨universeDisplay scope over, locals.bindUniverse⟩
  | found => ((rules other identities).display found locals (fieldValue formation over)).map
    (fun family => ⟨family, locals.bind family none⟩)

structure Compiled {written : RawSignature} (fields : Fields host scope written) (over : Map P scope.total) where
  display : DisplayedFields fields over
  locals : Locals host display.total.erase

/-- Check each field with the valuation of the actual preceding
record, then pass its newly produced valuation to the remaining
declarations. The caller supplies no product-body predicates. -/
noncomputable def compileFields (other : OtherCodes host) (identities : CodeIdentities host) :
    ∀ {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written)
      {P : Context.{u}} {over : Map P scope.total}, Locals host over → Option (Compiled fields over)
  | _, _, .empty _, _, over, locals => some ⟨.empty over, locals⟩
  | _, _, .extend _ checked tail, _, _, locals => do
    let first ← compileField other identities locals (Recipe.ofDerives checked)
    (compileFields other identities tail first.locals).map fun next =>
      ⟨.extend first.family next.display, next.locals⟩

noncomputable def compile (other : OtherCodes host) (identities : CodeIdentities host)
    (locals : Locals host over) (written : RawSignature) :
    Option ((fields : Fields host scope written) × Compiled fields over) := do
  let fields ← readback host scope written
  (compileFields other identities fields locals).map fun display => ⟨fields, display⟩

theorem compile_replayed_source (other : OtherCodes host) (identities : CodeIdentities host)
    (locals : Locals host over) {written : RawSignature}
    {package : (fields : Fields host scope written) × Compiled fields over}
    (success : compile other identities locals written = some package) :
    readback host scope written = some package.1 ∧
      compileFields other identities package.1 locals = some package.2 := by
  unfold compile at success
  obtain ⟨fields, source, next⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨compiled, display, paired⟩ := Option.map_eq_some_iff.mp next
  cases paired
  exact ⟨source, display⟩

theorem compile_checked {written : RawSignature} (package : (fields : Fields host scope written) × Compiled fields over) :
    checkSignature host scope written = some package.1.finish := package.1.checks

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCompiler
