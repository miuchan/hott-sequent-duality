import CubicalSignatureKaposiKovacsDeclarativeFormations
import CubicalSignatureKaposiKovacsDeclarativeInfinitaryCuts

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeProvenance

open SignatureSurface (Term)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (Cut infinitaryApply_exact)
open SignatureKaposiKovacsDeclarativeApplications (ExternalCut PositiveCut)
open SignatureExternalProducts (Product)

universe u v

noncomputable section

/-- The subexpressions for which a single written constructor requests
    premises. The rule chooses the actual scope in which each is read. -/
def children : RawTerm → List RawTerm
  | .variable _ => []
  | .positiveApply function argument => [function, argument]
  | .externalApply function _ | .infinitaryApply function _ => [function]
  | .memberIdentity code first next => [code, first, next]
  | .memberRefl code point => [code, point]
  | .codeRefl point => [point]
  | .memberJ code point motive method endpoint proof => [code, point, motive, method, endpoint, proof]
  | .codeJ point motive method endpoint proof => [point, motive, method, endpoint, proof]
  | .memberBeta code point motive method => [code, point, motive, method]
  | .codeBeta point motive method => [point, motive, method]
  | .infinitaryProduct _ body => [body]

theorem child_smaller {child parent : RawTerm} (present : child ∈ children parent) :
    sizeOf child < sizeOf parent := by
  cases parent <;> simp_all [children] <;> grind

/-- Outcomes include failure. In particular a failed provenance search cannot
    be replaced with a guessed historical product. -/
structure Outcome (scope : Scope.{u}) where
  value : Option (Value scope.total)
  product : Option (Host.ProductReading scope.total)
  provenance : Option (Host.ComputedProductProvenance scope)
  operand : Map scope.total russellUniverse.{u} → Option (Host.ComputedProductProvenance scope)

abbrev Premises (source : RawTerm) :=
  (child : RawTerm) → child ∈ children source → (scope : Scope.{u}) → Outcome scope

private def select {A : Type v} (holds : A → Prop) : Option A := by
  classical
  exact if available : ∃ value, holds value then some (Classical.choose available) else none

private theorem select_exact {A : Type v} (holds : A → Prop) (native : Option A)
    (agrees : ∀ value, holds value ↔ native = some value) :
    select holds = native := by
  classical
  unfold select
  by_cases available : ∃ value, holds value
  · rw [dite_eq_left available]
    exact ((agrees _).mp (Classical.choose_spec available)).symm
  · rw [dite_eq_right available]
    cases native with
    | none => rfl
    | some value => exact (available ⟨value, (agrees value).mpr rfl⟩).elim

def cutValue (host : Host.{u}) (scope : Scope.{u})
    (recovered : Option (Host.ComputedProductHead scope)) (function : Value scope.total) (token : Nat) :
    Option (Value scope.total) :=
  select (Cut host scope recovered function token)

theorem cutValue_exact (host : Host.{u}) (scope : Scope.{u})
    (recovered : Option (Host.ComputedProductHead scope)) (function : Value scope.total) (token : Nat) :
    cutValue host scope recovered function token =
      (host.smallApplyWithOrigin scope function token).orElse
        (fun _ => host.smallApplyComputed scope function token (fun _ => recovered)) :=
  select_exact _ _ (fun _ => Cut.exact)

private def termStep (host : Host.{u}) (scope : Scope.{u}) : (raw : RawTerm) → Premises raw → Option (Value scope.total)
  | .variable index, _ => scope.locals[index]?
  | .positiveApply function argument, known => do
      let fn ← (known function (by simp [children]) scope).value
      let input ← (known argument (by simp [children]) scope).value
      select (PositiveCut host.identity fn input)
  | .externalApply function token, known =>
      (known function (by simp [children]) scope).value.bind fun fn => select (ExternalCut host scope fn token)
  | .infinitaryApply function token, known =>
      let input := known function (by simp [children]) scope
      input.value.bind fun fn => cutValue host scope (input.provenance.map Host.ComputedProductProvenance.head) fn token
  | .memberIdentity code first next, known => do
      let domain ← (known code (by simp [children]) scope).value.bind Host.asCode
      let left ← (known first (by simp [children]) scope).value.bind (host.atMember domain)
      let right ← (known next (by simp [children]) scope).value.bind (host.atMember domain)
      return .core (.code (Term.named (SignatureSurface.Binding.memberMeaning left right).code))
  | .memberRefl code point, known => do
      let domain ← (known code (by simp [children]) scope).value.bind Host.asCode
      let member ← (known point (by simp [children]) scope).value.bind (host.atMember domain)
      return SignatureKaposiKovacsDeclarativeFormations.memberReflexivity member
  | .codeRefl point, known =>
      ((known point (by simp [children]) scope).value.bind Host.asCode).map
        SignatureKaposiKovacsDeclarativeFormations.codeReflexivity
  | .memberJ code point motive method endpoint proof, known => do
      let domain ← (known code (by simp [children]) scope).value.bind Host.asCode
      let member ← (known point (by simp [children]) scope).value.bind (host.atMember domain)
      (host.checkedJ (.member domain.name member)
        (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).value.bind Host.asCode)
        ((known method (by simp [children]) scope).value.bind Value.eraseCore)
        ((known endpoint (by simp [children]) scope).value.bind Value.eraseCore)
        ((known proof (by simp [children]) scope).value.bind Value.eraseCore)).map Value.core
  | .codeJ point motive method endpoint proof, known => do
      let code ← (known point (by simp [children]) scope).value.bind Host.asCode
      (host.checkedJ (.code code)
        (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).value.bind Host.asCode)
        ((known method (by simp [children]) scope).value.bind Value.eraseCore)
        ((known endpoint (by simp [children]) scope).value.bind Value.eraseCore)
        ((known proof (by simp [children]) scope).value.bind Value.eraseCore)).map Value.core
  | .memberBeta code point motive method, known => do
      let domain ← (known code (by simp [children]) scope).value.bind Host.asCode
      let member ← (known point (by simp [children]) scope).value.bind (host.atMember domain)
      (host.checkedBeta (.member domain.name member)
        (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).value.bind Host.asCode)
        ((known method (by simp [children]) scope).value.bind Value.eraseCore)).map Value.core
  | .codeBeta point motive method, known => do
      let code ← (known point (by simp [children]) scope).value.bind Host.asCode
      (host.checkedBeta (.code code)
        (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).value.bind Host.asCode)
        ((known method (by simp [children]) scope).value.bind Value.eraseCore)).map Value.core
  | .infinitaryProduct token body, known =>
      match host.external.type scope.base token with
      | none => none
      | some domain =>
        ((known body (by simp [children]) (scope.underExternal domain)).value.bind Host.asCode).map
          fun code => .core (.code (Product.form ⟨domain.reindex scope.parameters, code⟩))

private def productStep (host : Host.{u}) (scope : Scope.{u}) :
    (raw : RawTerm) → Premises raw → Option (Host.ProductReading scope.total)
  | .infinitaryProduct token body, known =>
    (host.external.type scope.base token).bind fun domain =>
      let seen := known body (by simp [children]) (scope.underExternal domain)
      (seen.value.bind Host.asCode).map fun code =>
        let formed : Product scope.total := ⟨domain.reindex scope.parameters, code⟩
        ⟨formed, Host.ProductTail.ofCheckedBody formed rfl seen.product (fun _ => seen.operand code.name)⟩
  | _, _ => none

private def provenanceStep (host : Host.{u}) (scope : Scope.{u}) :
    (raw : RawTerm) → Premises raw → Option (Host.ComputedProductProvenance scope)
  | .codeJ point motive method endpoint proof, known => do
    let start ← (known point (by simp [children]) scope).value.bind Host.asCode
    host.readJProductWith scope (.code start)
      (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).product)
      ((known method (by simp [children]) scope).value.bind Value.eraseCore)
      ((known endpoint (by simp [children]) scope).value.bind Value.eraseCore)
      ((known proof (by simp [children]) scope).value.bind Value.eraseCore)
  | .memberJ code point motive method endpoint proof, known => do
    let start ← (known code (by simp [children]) scope).value.bind Host.asCode
    let member ← (known point (by simp [children]) scope).value.bind (host.atMember start)
    host.readJProductWith scope (.member start.name member)
      (fun binder => (known motive (by simp [children]) (scope.underMotive binder)).product)
      ((known method (by simp [children]) scope).value.bind Value.eraseCore)
      ((known endpoint (by simp [children]) scope).value.bind Value.eraseCore)
      ((known proof (by simp [children]) scope).value.bind Value.eraseCore)
  | .infinitaryApply function token, known => do
    let input := known function (by simp [children]) scope
    let fn ← input.value
    let prior ← input.provenance
    let result ← cutValue host scope (some prior.head) fn token
    host.advanceProduct scope prior token result
  | _, _ => none

private def operandStep (scope : Scope.{u}) :
    (raw : RawTerm) → Premises raw → Map scope.total russellUniverse.{u} →
      Option (Host.ComputedProductProvenance scope)
  | .positiveApply function input, known, expected => by
    classical
    exact ((known input (by simp [children]) scope).provenance.filter fun found =>
      found.head.substitution.thenMap found.head.product.form.name = expected).orElse
      (fun _ => (known function (by simp [children]) scope).operand expected)
  | .externalApply function _, known, expected => (known function (by simp [children]) scope).operand expected
  | _, _, _ => none

def step (host : Host.{u}) (scope : Scope.{u}) (raw : RawTerm) (known : Premises raw) : Outcome scope :=
  ⟨termStep host scope raw known, productStep host scope raw known,
    provenanceStep host scope raw known, operandStep scope raw known⟩

/-- A source graph is generated bottom-up from exact outcomes at the written
    immediate subterms. The only functions available at a node are the local
    typed operations on those outcomes. -/
inductive Reads (host : Host.{u}) : (scope : Scope.{u}) → RawTerm → Outcome scope → Prop where
  | node (scope : Scope.{u}) (source : RawTerm) (known : Premises source)
      (premises : ∀ child (present : child ∈ children source) atScope,
        Reads host atScope child (known child present atScope)) :
      Reads host scope source (step host scope source known)

def native (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) : Outcome scope :=
  ⟨RawTerm.elaborate host scope source, RawTerm.readProductFormation host scope source,
    RawTerm.readComputedProductProvenance host scope source, fun code => RawTerm.readCodeProductOperand host scope code source⟩

private def nativePremises (host : Host.{u}) (source : RawTerm) : Premises source :=
  fun child _ scope => native host scope child

private theorem termStep_exact (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) :
    termStep host scope source (nativePremises host source) = RawTerm.elaborate host scope source := by
  cases source <;> simp only [termStep, nativePremises, native, RawTerm.elaborate, cutValue_exact] <;> try rfl
  case positiveApply function argument =>
    apply congrArg ((RawTerm.elaborate host scope function).bind)
    funext fn
    apply congrArg ((RawTerm.elaborate host scope argument).bind)
    funext input
    exact select_exact _ _ (fun _ => PositiveCut.exact)
  case codeRefl point =>
    change (RawTerm.code host scope point).map _ = (RawTerm.code host scope point).bind _
    cases RawTerm.code host scope point <;> rfl
  case externalApply function token =>
    apply congrArg ((RawTerm.elaborate host scope function).bind)
    funext fn
    exact select_exact _ _ (fun _ => ExternalCut.exact)

private theorem operandStep_exact (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm)
    (code : Map scope.total russellUniverse.{u}) :
    operandStep scope source (nativePremises host source) code = RawTerm.readCodeProductOperand host scope code source := by
  cases source <;> simp only [operandStep, nativePremises, native, RawTerm.readCodeProductOperand]

private theorem native_step (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) :
    step host scope source (nativePremises host source) = native host scope source := by
  unfold step
  rw [termStep_exact, funext (operandStep_exact host scope source)]
  cases source <;> simp only [nativePremises, native, productStep, provenanceStep, cutValue_exact,
    RawTerm.readProductFormation, RawTerm.readComputedProductProvenance]

/-- Every native outcome has its independent bottom-up derivation. -/
theorem native_reads (host : Host.{u}) (source : RawTerm) (scope : Scope.{u}) :
    Reads host scope source (native host scope source) := by
  induction source using (measure (fun source : RawTerm => sizeOf source)).wf.induction generalizing scope with
  | h source ih =>
    rw [← native_step host scope source]
    exact .node scope source (nativePremises host source) fun child present atScope =>
      ih child (child_smaller present) atScope

/-- Inversion exposes the unique conclusion determined by the native checker,
    including the exact recoveries and all declines. -/
theorem Reads.exact {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {result : Outcome scope}
    (checked : Reads host scope source result) : result = native host scope source := by
  induction checked with
  | node scope source known _ ih =>
    have same : known = nativePremises host source := by
      funext child present atScope
      exact ih child present atScope
    rw [same, native_step]

theorem reads_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {result : Outcome scope} :
    Reads host scope source result ↔ result = native host scope source :=
  ⟨Reads.exact, fun resultAt => resultAt.symm ▸ native_reads host source scope⟩

/-- The complete term relation uses the validated local operations of each node.
    At a small cut only the source graph's own recovered historical head may be used. -/
def Derives (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (value : Value scope.total) : Prop :=
  ∃ selected : Outcome scope, Reads host scope source selected ∧ selected.value = some value

theorem elaborate_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total} :
    RawTerm.elaborate host scope source = some value ↔ Derives host scope source value := by
  constructor
  · intro accepted
    exact ⟨native host scope source, native_reads host source scope, accepted⟩
  · rintro ⟨selected, checked, accepted⟩
    exact (congrArg Outcome.value checked.exact).symm.trans accepted

/-- A historical head in the complete source graph is exactly the one selected
    by native recovery, even through repeated cuts and positive operands. -/
theorem recover_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    {provenance : Host.ComputedProductProvenance scope} :
    RawTerm.readComputedProductProvenance host scope source = some provenance ↔
      ∃ selected : Outcome scope, Reads host scope source selected ∧ selected.provenance = some provenance := by
  constructor
  · intro recovered
    exact ⟨native host scope source, native_reads host source scope, recovered⟩
  · rintro ⟨selected, checked, recovered⟩
    exact (congrArg Outcome.provenance checked.exact).symm.trans recovered

/-- The final application uses its own checked function and the product
    selected by that function's independent source derivation. -/
theorem infinitary_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {token : Nat} {result : Value scope.total} :
    Derives host scope (.infinitaryApply source token) result ↔
      ∃ (selected : Outcome scope) (function : Value scope.total), Reads host scope source selected ∧
        selected.value = some function ∧ Cut host scope (selected.provenance.map Host.ComputedProductProvenance.head) function token result := by
  rw [← elaborate_iff, infinitaryApply_exact]
  constructor
  · rintro ⟨function, accepted, applied⟩
    exact ⟨native host scope source, function, native_reads host source scope, accepted, applied⟩
  · rintro ⟨selected, function, read, accepted, applied⟩
    rw [read.exact] at accepted applied
    exact ⟨function, accepted, applied⟩

theorem product_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    {product : Host.ProductReading scope.total} :
    RawTerm.readProductFormation host scope source = some product ↔
      ∃ selected : Outcome scope, Reads host scope source selected ∧ selected.product = some product := by
  constructor
  · intro formed
    exact ⟨native host scope source, native_reads host source scope, formed⟩
  · rintro ⟨selected, checked, formed⟩
    exact (congrArg Outcome.product checked.exact).symm.trans formed

theorem operand_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    (expected : Map scope.total russellUniverse.{u}) {provenance : Host.ComputedProductProvenance scope} :
    RawTerm.readCodeProductOperand host scope expected source = some provenance ↔
      ∃ selected : Outcome scope, Reads host scope source selected ∧ selected.operand expected = some provenance := by
  constructor
  · intro recovered
    exact ⟨native host scope source, native_reads host source scope, recovered⟩
  · rintro ⟨selected, checked, recovered⟩
    exact (congrArg (fun fact => fact.operand expected) checked.exact).symm.trans recovered

theorem agrees_with_formations {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (supported : SignatureKaposiKovacsDeclarativeFormations.Supported source) :
    Derives host scope source value ↔ SignatureKaposiKovacsDeclarativeFormations.Derives host scope source value :=
  elaborate_iff.symm.trans (SignatureKaposiKovacsDeclarativeFormations.elaborate_exact supported)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeProvenance
