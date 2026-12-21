import CubicalStrictSmallProductKan
import CubicalSignatureUnifiedSurface
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureExternalProducts

open SignatureIdentityCompiler SignatureSurface
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open BoundSides (CubeSub)

universe u

/-- A checked external argument; its type is determined by the actual
    external domain of the product, with the parameter fixed by projection. -/
structure Argument {Γ : Context.{u}} (domain : Fibrant.{u+1,u} Γ) where
  term : Term Γ domain.family.total
  over : ∀ {d} (parameter : Γ.At d), (term.name.apply parameter).1 = parameter

/-- In the signature syntax this small product is licensed only by a
    domain supplied by the external type theory. Its codomain is checked
    over the actual extended context. -/
structure Product (Γ : Context.{u}) where
  domain : Fibrant.{u+1,u} Γ
  body : Term domain.family.total russellUniverse.{u}

namespace Product

variable {Γ Δ : Context.{u}} (product : Product Γ)

abbrev codomain := Russell.decodeFibrant product.body.name

def form : Term Γ russellUniverse.{u} :=
  Term.named (SmallDisplayedProducts.code product.domain product.codomain)

theorem form_decodes : Russell.decodeFibrant product.form.name =
    SmallDisplayedProducts.fibrant product.domain product.codomain :=
  SmallDisplayedProducts.decode_code _ _

private def smallMember (function : MemberAt product.form.name) :
    SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
  cast (congrArg SectionAt product.form_decodes) function

def openBody (function : MemberAt product.form.name) :
    Map product.domain.family.total product.codomain.family.total :=
  SmallDisplayedProducts.openBody product.domain.family product.codomain.family
    (product.smallMember function).term.name (product.smallMember function).atParameter

theorem openBody_at (function : MemberAt product.form.name)
    (argument : product.domain.family.total.At d) :
    ((product.openBody function).apply argument).1 = argument :=
  SmallDisplayedProducts.openBody_at product.domain.family product.codomain.family
    (product.smallMember function).term.name (product.smallMember function).atParameter argument

def cut (function : MemberAt product.form.name) (argument : Argument product.domain) :
    Expr (argument.term.name.thenMap (product.openBody function)) :=
  .substitute (.named (product.openBody function)) argument.term.expr

theorem cut_executes (function : MemberAt product.form.name) (argument : Argument product.domain) :
    (product.cut function argument).compile.code.execute =
      argument.term.name.thenMap (product.openBody function) :=
  (product.cut function argument).compile.exactName

theorem cut_at (function : MemberAt product.form.name) (argument : Argument product.domain)
    (parameter : Γ.At d) :
    ((product.cut function argument).compile.code.execute.apply parameter).1 = argument.term.name.apply parameter := by
  rw [cut_executes]
  exact product.openBody_at function (argument.term.name.apply parameter)

/-- Instantiate at the actual external argument and retain the small
    dependent result recovered from the argument's checked code. -/
def apply (function : MemberAt product.form.name) (argument : Argument product.domain) :
    MemberAt (argument.term.name.thenMap product.body.name) :=
  SignatureLexical.member argument.term.name product.body.name (product.cut function argument).compile.code.execute
    (product.cut_at function argument)

theorem apply_reads (function : MemberAt product.form.name) (argument : Argument product.domain)
    (parameter : Γ.At d) :
    (SignatureLexical.decodedMap argument.term.name product.body.name).value.apply
      ((product.apply function argument).term.name.apply parameter) =
    (product.cut function argument).compile.code.execute.apply parameter := by
  exact SignatureLexical.member_reads argument.term.name product.body.name
    (product.cut function argument).compile.code.execute (product.cut_at function argument) parameter


def reindex (change : Map Δ Γ) : Product Δ :=
  let projection := (product.domain.family.reindexFamilyMap change).value
  ⟨product.domain.reindex change, ⟨projection.thenMap product.body.name,
    .substitute product.body.expr (.named projection)⟩⟩

private theorem decode_reindex {current next : Context.{u}} (code : Map current russellUniverse.{u})
    (change : Map next current) :
    Russell.decodeFibrant (change.thenMap code) = (Russell.decodeFibrant code).reindex change :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change).symm

theorem codomain_reindex (change : Map Δ Γ) :
    (product.reindex change).codomain =
      product.codomain.reindex (product.domain.family.reindexFamilyMap change).value :=
  decode_reindex product.body.name (product.domain.family.reindexFamilyMap change).value

/-- The actual native Russell product name commutes with canonical
substitution of the domain and the checked codomain. -/
theorem form_reindex (change : Map Δ Γ) : (product.reindex change).form.name = change.thenMap product.form.name := by
  change SmallDisplayedProducts.code (product.domain.reindex change) (product.reindex change).codomain = _
  rw [codomain_reindex]
  exact StrictSmallProductKan.reindex_code change product.domain product.codomain

/-- Changing actual external parameters in the written product
    compares the decoded result by the Cartesian Kan-preserving map. -/
def form_reindexIso (change : Map Δ Γ) :
    FibrantIso (Russell.decodeFibrant (product.reindex change).form.name)
      (Russell.decodeFibrant (change.thenMap product.form.name)) := by
  rw [(product.reindex change).form_decodes, decode_reindex, product.form_decodes, codomain_reindex]
  exact SmallDisplayedProducts.reindexIso change product.domain product.codomain

end Product

/-- Shape resolution compares the whole Russell code, so its output
    carries the exact dependent family presented by the product head. -/
structure ProductHead {Γ : Context.{u}} (code : Map Γ russellUniverse.{u}) where
  product : Product Γ
  formed : product.form.name = code

namespace ProductHead

def apply {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (head : ProductHead code)
    (function : MemberAt code) (argument : Argument head.product.domain) : Synthesized Γ :=
  .member (argument.term.name.thenMap head.product.body.name)
    (head.product.apply (head.formed.symm ▸ function) argument)

end ProductHead

/-- The typing obligations delegated to the external language are the
    readings of external types and terms. Shape lookup returns the exact
    product formation used by a declared or computed code. -/
structure Host where
  core : SignatureUnifiedSurface.LocalCompiler.{u}
  domain : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)
  argument : ∀ (Γ : Context.{u}) (domain : Fibrant.{u+1,u} Γ), Nat → Option (Argument domain)
  product : ∀ (Γ : Context.{u}) (code : Map Γ russellUniverse.{u}), Option (ProductHead code)

inductive Raw where
  | global (name : Nat)
  | localVar (index : Nat)
  | constructor (head : Nat) (external : List Nat) (count : Nat) (operands : Fin count → Raw)
  | memberIdentity (first next : Raw)
  | refl (point : Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)
  | externalProduct (domain : Nat) (body : Raw)
  | externalApply (function : Raw) (argument : Nat)

namespace Raw

def fromCore : SignatureUnifiedSurface.Raw → Raw
  | .global name => .global name
  | .localVar index => .localVar index
  | .constructor head external count operands => .constructor head external count (fun i => fromCore (operands i))
  | .memberIdentity left right => .memberIdentity (fromCore left) (fromCore right)
  | .refl point => .refl (fromCore point)
  | .j point motive method endpoint proof => .j (fromCore point) (fromCore motive) (fromCore method) (fromCore endpoint) (fromCore proof)
  | .jBeta point motive method => .jBeta (fromCore point) (fromCore motive) (fromCore method)

/-- The external binder extends the parameter context. Signature
    variables remain the same weakened prefix. -/
def elaborate (host : Host.{u}) : ∀ (Γ : Context.{u}), List (Synthesized Γ) → Raw → Option (Synthesized Γ)
  | Γ, _, .global name => host.core.identity.lookup Γ name
  | _, locals, .localVar name => locals[name]?
  | Γ, locals, .constructor head external count operands => do
    let arguments ← Finite.tables count (fun i => elaborate host Γ locals (operands i))
    host.core.constructor Γ ⟨head, external, count, arguments⟩
  | Γ, locals, .memberIdentity first next => do
    let left ← elaborate host Γ locals first
    let right ← elaborate host Γ locals next
    return .code (← Binding.ordinaryIdentity host.core.identity left right)
  | Γ, locals, .refl point => (elaborate host Γ locals point).bind Binding.reflectReflexivity
  | Γ, locals, .j point motive method endpoint proof => do
    let start ← elaborate host Γ locals point
    let scope ← Binding.binderView start
    let .code body ← elaborate host scope.val.scope (SignatureLexical.extend scope.val locals) motive | none
    let methodValue ← elaborate host Γ locals method
    let ⟨prepared, body, method⟩ ← Binding.motive host.core.identity scope.val body methodValue
    let endValue ← elaborate host Γ locals endpoint
    let proofValue ← elaborate host Γ locals proof
    Binding.eliminate host.core.identity start scope.val scope.property prepared body method endValue proofValue
  | Γ, locals, .jBeta point motive method => do
    let start ← elaborate host Γ locals point
    let scope ← Binding.fromPoint start
    let .code body ← elaborate host scope.scope (SignatureLexical.extend scope locals) motive | none
    let methodValue ← elaborate host Γ locals method
    let ⟨prepared, body, method⟩ ← Binding.motive host.core.identity scope body methodValue
    return Binding.beta prepared body method
  | Γ, locals, .externalProduct domain body =>
    match host.domain Γ domain with
    | none => none
    | some external => do
      let .code codomain ← elaborate host external.family.total
          (locals.map (SignatureLexical.weaken external.family.projection)) body | none
      return .code (Product.form ⟨external, codomain⟩)
  | Γ, locals, .externalApply function argument => do
    let .member code value ← elaborate host Γ locals function | none
    let product ← host.product Γ code
    let selected ← host.argument Γ product.product.domain argument
    return product.apply value selected

theorem elaborate_fromCore (host : Host.{u}) (written : SignatureUnifiedSurface.Raw) :
    ∀ (Γ : Context.{u}) (locals : List (Synthesized Γ)),
      elaborate host Γ locals (fromCore written) = SignatureUnifiedSurface.Raw.elaborateWith host.core Γ locals written := by
  induction written with
  | global => intros; rfl
  | localVar => intros; rfl
  | constructor head external count operands ih =>
    intro Γ locals
    rw [fromCore, elaborate, SignatureUnifiedSurface.Raw.elaborateWith]
    rw [show (fun i => elaborate host Γ locals (fromCore (operands i))) =
        fun i => SignatureUnifiedSurface.Raw.elaborateWith host.core Γ locals (operands i) from
      funext fun i => ih i Γ locals]
  | memberIdentity _ _ first next =>
    intro Γ locals
    rw [fromCore, elaborate, SignatureUnifiedSurface.Raw.elaborateWith, first, next]
  | refl _ ih =>
    intro Γ locals
    rw [fromCore, elaborate, SignatureUnifiedSurface.Raw.elaborateWith, ih]
  | j _ _ _ _ _ point motive method endpoint proof =>
    intro Γ locals
    simp only [fromCore, elaborate, SignatureUnifiedSurface.Raw.elaborateWith, point, motive, method, endpoint, proof]
    rfl
  | jBeta _ _ _ point motive method =>
    intro Γ locals
    simp only [fromCore, elaborate, SignatureUnifiedSurface.Raw.elaborateWith, point, motive, method]
    rfl

section Exact

variable (host : Host.{u}) (Γ : Context.{u}) (locals : List (Synthesized Γ))

theorem product_iff (token : Nat) (body : Raw) (result : Synthesized Γ) :
    elaborate host Γ locals (.externalProduct token body) = some result ↔
      ∃ (domain : Fibrant.{u+1,u} Γ) (codomain : Term domain.family.total russellUniverse.{u}),
        host.domain Γ token = some domain ∧
        elaborate host domain.family.total (locals.map (SignatureLexical.weaken domain.family.projection)) body = some (.code codomain) ∧
        result = .code (Product.form ⟨domain, codomain⟩) := by
  rw [elaborate]
  cases reading : host.domain Γ token with
  | none =>
    constructor
    · intro found
      cases found
    · rintro ⟨domain, codomain, impossible, _, _⟩
      cases impossible
  | some domain =>
    constructor
    · intro found
      obtain ⟨codomain, checked, same⟩ := Option.bind_eq_some_iff.mp found
      cases codomain with
      | member _ _ => cases same
      | codePath _ _ => cases same
      | code name => exact ⟨domain, name, rfl, checked, (Option.some.inj same).symm⟩
    · rintro ⟨chosen, codomain, equal, checked, rfl⟩
      cases Option.some.inj equal
      exact Option.bind_eq_some_iff.mpr ⟨.code codomain, checked, rfl⟩

theorem apply_iff (function : Raw) (token : Nat) (result : Synthesized Γ) :
    elaborate host Γ locals (.externalApply function token) = some result ↔
      ∃ (type : Map Γ russellUniverse.{u}) (term : MemberAt type)
        (head : ProductHead type) (argument : Argument head.product.domain),
        elaborate host Γ locals function = some (.member type term) ∧
        host.product Γ type = some head ∧ host.argument Γ head.product.domain token = some argument ∧
        result = head.apply term argument := by
  rw [elaborate]
  constructor
  · intro found
    obtain ⟨function, checked, rest⟩ := Option.bind_eq_some_iff.mp found
    cases function with
    | code _ => cases rest
    | codePath _ _ => cases rest
    | member type term =>
      obtain ⟨head, resolved, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨argument, read, same⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨type, term, head, argument, checked, resolved, read, (Option.some.inj same).symm⟩
  · rintro ⟨type, term, head, argument, checked, resolved, read, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨.member type term, checked,
      Option.bind_eq_some_iff.mpr ⟨head, resolved, Option.bind_eq_some_iff.mpr ⟨argument, read, rfl⟩⟩⟩

end Exact
end Raw

namespace Examples

private def naturals (Γ : Context.{0}) : Fibrant.{1,0} Γ :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def natCode (Γ : Context.{0}) : Term Γ russellUniverse.{0} :=
  Term.named (naturals Γ).classify

private def actualProduct (Γ : Context.{0}) : Product Γ :=
  ⟨naturals Γ, natCode (naturals Γ).family.total⟩

private def chosen (Γ : Context.{0}) (n : Nat) : Argument (actualProduct Γ).domain :=
  ⟨Term.named ⟨fun parameter => ⟨parameter, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def bodySection (Γ : Context.{0}) : SectionAt (actualProduct Γ).codomain :=
  let frame := (naturals Γ).family.total
  let simple : SectionAt (naturals frame) :=
    ⟨Term.named ⟨fun argument => ⟨argument, Nat.succ argument.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  cast (congrArg SectionAt (Russell.decodeFibrant_classify (naturals frame)).symm) simple

private abbrev body (Γ : Context.{0}) := (bodySection Γ).term.name
private theorem body_over (Γ : Context.{0}) (argument : (naturals Γ).family.total.At d) :
    ((body Γ).apply argument).1 = argument :=
  (bodySection Γ).atParameter argument

private def function (Γ : Context.{0}) : MemberAt (actualProduct Γ).form.name :=
  let product := actualProduct Γ
  let abstraction : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
    ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family (body Γ) (body_over Γ)),
      SmallDisplayedProducts.abstract_at product.domain.family product.codomain.family (body Γ) (body_over Γ)⟩
  cast (congrArg SectionAt product.form_decodes.symm) abstraction

private def lookup (Γ : Context.{0}) : Nat → Option (Synthesized Γ)
  | 0 => some (.code (natCode Γ))
  | 1 => some (.member (actualProduct Γ).form.name (function Γ))
  | _ => none

private noncomputable def host : Host.{0} where
  core :=
    ⟨{ lookup := lookup
       names := fun Γ token read => lookup Γ token = some read
       lookup_exact := fun _ _ _ => Iff.rfl
       converts := Eq
       decide := fun _ _ => Classical.propDecidable _
       sound := id },
      fun _ _ => none⟩
  domain := fun Γ token => if token = 0 then some (naturals Γ) else none
  argument := fun Γ domain token => by
    classical
    exact if same : naturals Γ = domain then some (same ▸ chosen Γ token) else none
  product := fun Γ code => by
    classical
    exact if same : (actualProduct Γ).form.name = code then some ⟨actualProduct Γ, same⟩ else none

/-- The domain of this code has all natural numbers as external
    arguments. Formation visits the body in the real extended scope. -/
theorem forms_infinitary_code (Γ : Context.{0}) :
    Raw.elaborate host Γ [] (.externalProduct 0 (.global 0)) =
      some (.code (actualProduct Γ).form) :=
  rfl

private noncomputable def applied (Γ : Context.{0}) (n : Nat) : Synthesized Γ :=
  ProductHead.apply (code := (actualProduct Γ).form.name) ⟨actualProduct Γ, rfl⟩ (function Γ) (chosen Γ n)

theorem accepts_nested_identity (Γ : Context.{0}) (n : Nat) :
    ∃ result, Raw.elaborate host Γ []
      (.memberIdentity (.externalApply (.global 1) n) (.externalApply (.global 1) n)) =
        some (.code result) := by
  have check : Raw.elaborate host Γ [] (.externalApply (.global 1) n) = some (applied Γ n) := by
    apply (Raw.apply_iff _ _ _ _ _ _).mpr
    refine ⟨(actualProduct Γ).form.name, function Γ, ⟨actualProduct Γ, rfl⟩, chosen Γ n, rfl, ?_, ?_, rfl⟩
    · classical
      simp [host]
    · classical
      simp [host, actualProduct]
  let written := Raw.externalApply (.global 1) n
  rw [Raw.elaborate]
  change ∃ result, (Raw.elaborate host Γ [] written).bind (fun left =>
    (Raw.elaborate host Γ [] written).bind (fun right =>
      (Binding.ordinaryIdentity host.core.identity left right).bind (fun code => some (Synthesized.code code)))) = some (Synthesized.code result)
  rw [show Raw.elaborate host Γ [] written = some (applied Γ n) from check, Option.bind_some, Option.bind_some]
  have formation : Binding.FormationPremises host.core.identity (applied Γ n) (applied Γ n) := rfl
  obtain ⟨result, found⟩ := (Binding.ordinaryIdentity_succeeds host.core.identity _ _).mpr formation
  exact ⟨result, by rw [found, Option.bind_some]⟩

/-- The compiler executes the actual substitution and agrees with the
    body at the selected numeral, even for the countable product. -/
theorem actual_cut_computes (Γ : Context.{0}) (n : Nat) :
    ((actualProduct Γ).cut (function Γ) (chosen Γ n)).compile.code.execute =
      (chosen Γ n).term.name.thenMap (body Γ) := by
  refine ((actualProduct Γ).cut_executes (function Γ) (chosen Γ n)).trans ?_
  apply congrArg ((chosen Γ n).term.name.thenMap ·)
  have representation : (actualProduct Γ).smallMember (function Γ) =
      (⟨Term.named (SmallDisplayedProducts.abstract (actualProduct Γ).domain.family
        (actualProduct Γ).codomain.family (body Γ) (body_over Γ)),
        SmallDisplayedProducts.abstract_at (actualProduct Γ).domain.family
          (actualProduct Γ).codomain.family (body Γ) (body_over Γ)⟩ :
        SectionAt (SmallDisplayedProducts.fibrant (actualProduct Γ).domain (actualProduct Γ).codomain)) := by
    unfold Product.smallMember function
    rw [cast_cast]
    rfl
  exact (congrArg
    (fun value : SectionAt (SmallDisplayedProducts.fibrant (actualProduct Γ).domain (actualProduct Γ).codomain) =>
      SmallDisplayedProducts.openBody (actualProduct Γ).domain.family (actualProduct Γ).codomain.family
        value.term.name value.atParameter) representation).trans
    (SmallDisplayedProducts.beta _ _ (body Γ) (body_over Γ))

end Examples

end NatCubical.Glue.Sections.SignatureExternalProducts
