import CubicalSignatureNativeCodeEndpointTransport
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample
import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeComputedCodeTransportExample

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureExternalProducts (Product)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureKaposiKovacsTerminalFields (genericCodeLine generic_codeIdentity_reads generic_codeIdentity_endpoints)
open SignatureBoundUniverseReplay (namedCodeProof)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base host naturals)
open SignatureLexicalChartReindex (eraseCore_weaken_member)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeOccurrenceChecks (kernel_accepts_iff)
open SignatureBasedJReplay (kernelCheck)

noncomputable section

private def rawProduct (slot : Nat) : RawTerm := .infinitaryProduct 7 (.variable slot)

private abbrev external (scope : Scope.{0}) := naturals scope.base

private theorem body_selected {scope : Scope.{0}} {slot : Nat} (entry : CodeEntry scope slot) :
    ∃ body : Term (scope.underExternal (external scope)).total russellUniverse.{0},
      RawTerm.code host (scope.underExternal (external scope)) (.variable slot) = some body ∧
      body.name = ((external scope).reindex scope.parameters).family.projection.thenMap entry.code.name :=
  (ScopeWeakening.external scope (external scope)).variable_code (entry.read host)

private def product {scope : Scope.{0}} {slot : Nat} (entry : CodeEntry scope slot) : Product scope.total :=
  ⟨(external scope).reindex scope.parameters, Classical.choose (body_selected entry)⟩

private theorem product_reads {scope : Scope.{0}} {slot : Nat} (entry : CodeEntry scope slot) :
    RawTerm.code host scope (rawProduct slot) = some (product entry).form :=
  code_iff_erase.mpr (Option.bind_eq_some_iff.mpr
    ⟨_, (RawTerm.infinitary_product_iff host scope 7 (.variable slot) _).mpr
      ⟨external scope, rfl, (product entry).body, (Classical.choose_spec (body_selected entry)).1, rfl⟩, rfl⟩)

/-- Strict product naming after an actual scope change, with the
    independently selected domain and its body recorded. -/
private theorem product_name_along {X Y : Context.{0}} (change : Map Y X)
    (old : Product X) (next : Product Y) (domains : old.domain.reindex change = next.domain)
    (bodies : next.body.name =
      (old.domain.family.realizedMap change (congrArg Fibrant.family domains)).value.thenMap old.body.name) :
    next.form.name = change.thenMap old.form.name := by
  rcases next with ⟨domain, body⟩
  change old.domain.reindex change = domain at domains
  subst domain
  exact (congrArg (fun name => SmallDisplayedProducts.code (old.domain.reindex change)
    (Russell.decodeFibrant name)) bodies).trans (old.form_reindex change)

private theorem product_weaken {scope : Scope.{0}} {slot : Nat} (entry : CodeEntry scope slot)
    (form : TypeForm scope.total) :
    (product (entry.weaken form)).form.name = (baseProjection form).thenMap (product entry).form.name := by
  let change := baseProjection form
  let old := product entry
  let next := product (entry.weaken form)
  have domains : old.domain.reindex change = next.domain :=
    (external scope).reindex_compose scope.parameters change
  let coordinate := old.domain.family.realizedMap change (congrArg Fibrant.family domains)
  apply product_name_along change old next domains
  have oldBody := (Classical.choose_spec (body_selected entry)).2
  have nextBody := (Classical.choose_spec (body_selected (entry.weaken form))).2
  have coordinates : coordinate.value.thenMap old.domain.family.projection =
      next.domain.family.projection.thenMap change := Map.equal_of_apply_eq coordinate.over
  exact nextBody.trans ((congrArg next.domain.family.projection.thenMap (entry.weaken_name form)).trans
    ((congrArg (fun map => map.thenMap entry.code.name) coordinates.symm).trans
      (congrArg coordinate.value.thenMap oldBody.symm)))

abbrev initial := Scope.empty base
abbrev universeScope := initial.bind .universeType
private abbrev sort₀ := CodeEntry.fresh initial
private abbrev startCode₀ := (product sort₀).form
private abbrev methodType : TypeForm universeScope.total := .decoded startCode₀
abbrev methodScope := universeScope.bind methodType
private abbrev sort₁ := sort₀.weaken methodType
abbrev beforePath := methodScope.bind .universeType
private abbrev sort₂ := sort₁.weaken .universeType
private abbrev reached₀ := CodeEntry.fresh methodScope
private abbrev pathType : TypeForm beforePath.total := .codeIdentity (product sort₂).form reached₀.code
abbrev scope := beforePath.bind pathType
private abbrev sort₃ := sort₂.weaken pathType
private abbrev reached := reached₀.weaken pathType

def written : List RawType :=
  [.typeUniverse, .decode (rawProduct 0), .typeUniverse, .codeIdentity (rawProduct 2) (.variable 0)]

/-- The four declarations are the actual universe, member at the
    computed Π, target universe and whole identity of their codes. -/
theorem prefix_checks : SignatureKaposiKovacsSyntax.checkSignature host initial written = some scope :=
  (SignatureKaposiKovacsSyntax.checkSignature_iff host).mpr
    (.extend (.typeUniverse _) (.extend (.decode (product_reads sort₀))
      (.extend (.typeUniverse _) (.extend (.codeIdentity (product_reads sort₂) (reached₀.read host)) (.empty _)))))

private abbrev startCode := (product sort₃).form
private abbrev binder := Binder.codes startCode.name

private theorem weaken_member {localScope : Scope.{0}} (form : TypeForm localScope.total) {slot : Nat}
    {code : Map localScope.total russellUniverse.{0}} {member : MemberAt code}
    (read : (RawTerm.elaborate host localScope (.variable slot)).bind Value.eraseCore = some (.member code member)) :
    ∃ named, ∃ next : MemberAt named,
      (RawTerm.elaborate host (localScope.bind form) (.variable (slot + 1))).bind Value.eraseCore =
        some (.member named next) ∧ named = (baseProjection form).thenMap code := by
  obtain ⟨value, readValue, erased⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨named, next, erasedNext, chart⟩ := eraseCore_weaken_member (baseProjection form) erased
  have readNext : RawTerm.elaborate host (localScope.bind form) (.variable (slot + 1)) =
      some (value.weaken (baseProjection form)) :=
    ((ScopeWeakening.bind localScope form).locals slot).trans (congrArg (Option.map _) readValue)
  exact ⟨named, next, Option.bind_eq_some_iff.mpr ⟨_, readNext, erasedNext⟩, chart.code_exact⟩

private def firstMethod : MemberAt ((baseProjection methodType).thenMap startCode₀.name) :=
  SignatureLexical.member (baseProjection methodType) startCode₀.name (hereMap methodType).value (hereMap methodType).over

private theorem first_method_reads :
    (RawTerm.elaborate host methodScope (.variable 0)).bind Value.eraseCore =
      some (.member ((baseProjection methodType).thenMap startCode₀.name) firstMethod) := rfl

private theorem member_retag {C : Context.{0}} {first next : Map C russellUniverse.{0}}
    (same : first = next) (member : MemberAt first) :
    Synthesized.member first member = .member next (same ▸ member) := by
  cases same
  rfl

private theorem method_reads :
    ∃ member : MemberAt startCode.name,
      (RawTerm.elaborate host scope (.variable 2)).bind Value.eraseCore = some (.member startCode.name member) := by
  obtain ⟨middle, _, firstRead, firstName⟩ := weaken_member .universeType first_method_reads
  obtain ⟨final, member, selected, named⟩ := weaken_member pathType firstRead
  have firstExact := product_weaken sort₀ methodType
  have midExact := product_weaken sort₁ .universeType
  have lastExact := product_weaken sort₂ pathType
  have finalName : final = startCode.name :=
    named.trans ((congrArg (baseProjection pathType).thenMap
      (firstName.trans ((congrArg (baseProjection (scope := methodScope) .universeType).thenMap firstExact.symm).trans
        midExact.symm))).trans lastExact.symm)
  exact ⟨finalName ▸ member, selected.trans (congrArg some (member_retag finalName member))⟩

private abbrev retained := genericCodeLine beforePath (product sort₂).form reached₀.code

private theorem path_lower : retained.endpoint false = startCode.name :=
  (generic_codeIdentity_endpoints beforePath (product sort₂).form reached₀.code false).trans
    (product_weaken sort₂ pathType).symm

private theorem path_upper : retained.endpoint true = reached.code.name :=
  (generic_codeIdentity_endpoints beforePath (product sort₂).form reached₀.code true).trans
    (reached₀.weaken_name pathType).symm

def source : RawTerm := .codeJ (rawProduct 3) (.variable 1) (.variable 2) (.variable 1) (.variable 0)

private abbrev endValue : Synthesized scope.total := .code reached.code
private abbrev proofValue : Synthesized scope.total := .codePath retained.codeIdentity (namedCodeProof retained)

private theorem motive_reads :
    RawTerm.code host (scope.underMotive binder) (.variable 1) =
      some (.named ((SignatureLexical.boundCodeLine startCode.name).endpoint true)) := rfl

private theorem whole_call : Nonempty (Elimination host scope (rawProduct 3) (.variable 1) (.variable 2)
    (.variable 1) (.variable 0)) := by
  obtain ⟨member, lexical⟩ := method_reads
  let motive := Term.named ((SignatureLexical.boundCodeLine startCode.name).endpoint true)
  let method := Synthesized.member startCode.name member
  have methodCode : binder.refl.thenMap motive.name = startCode.name :=
    Map.equal_of_apply_eq fun point => congrArg (fun (value : binder.pointed.total.At _) => value.2)
      (binder.refl_endpoint point)
  obtain ⟨⟨data, body, converted⟩, accepts⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder motive method).mpr methodCode.symm
  let premises : BasedRead host scope binder (.variable 1) (.variable 2) :=
    ⟨motive, motive_reads, method, lexical, data, body, converted, accepts⟩
  have conditions : SignatureSurface.Binding.IdentityPremises host.identity (.code startCode) endValue proofValue :=
    ⟨path_lower, path_upper⟩
  obtain ⟨result, checked⟩ := Option.isSome_iff_exists.mp
    ((kernel_accepts_iff host.identity (.code startCode) rfl premises.data premises.body premises.converted endValue proofValue).mpr
      conditions)
  have endRead : (RawTerm.elaborate host scope (.variable 1)).bind Value.eraseCore = some endValue :=
    Option.bind_eq_some_iff.mpr ⟨_, reached.lookup, reached.erased⟩
  have proofRead : (RawTerm.elaborate host scope (.variable 0)).bind Value.eraseCore = some proofValue :=
    generic_codeIdentity_reads (host := host) beforePath (product sort₂).form reached₀.code
  exact ⟨⟨startCode, product_reads sort₃, binder, rfl, premises, endValue, endRead, proofValue, proofRead, result, checked⟩⟩

def call : Elimination host scope (rawProduct 3) (.variable 1) (.variable 2) (.variable 1) (.variable 0) :=
  Classical.choice whole_call

theorem reads : RawTerm.elaborate host scope source = some call.output := call.checks

private def lineOf : Synthesized scope.total → Option (NamedLine scope.total russellUniverse.{0})
  | .codePath type path => some (SignatureLexical.largeLine type path)
  | _ => none

theorem exact_retained_line : call.selected.line = retained := by
  have sourceRead := generic_codeIdentity_reads (host := host) beforePath (product sort₂).form reached₀.code
  have same := Option.some.inj (call.selected_path_checked.symm.trans sourceRead)
  exact (Option.some.inj (congrArg lineOf same)).trans
    (SignatureBoundUniverseReplay.namedCodeProof_reads retained)

open SignatureNativeCodeEndpointTransport (filler filler_over endpoint_code_of_source filler_upper filler_lower
  originalMethod emitted)
open SignatureLexicalChartReindex (observeMember)

theorem whole_transport {d : Nat} (parameter : scope.total.At d) :
    Russell.decoded.projection.apply (filler call parameter) = retained.value parameter :=
  (filler_over call (endpoint_code_of_source call rfl) parameter).trans
    (congrArg (fun line => line.value parameter) exact_retained_line)

theorem upper_member {d : Nat} (parameter : scope.total.At d) :
    Russell.decoded.total.restrict (filler call parameter) (BoundSides.CubeSub.close true) =
      (observeMember (emitted call)).apply parameter := filler_upper call parameter

private theorem target_name : call.selected.reached = reached.code := by
  have reads : (RawTerm.elaborate host scope (.variable 1)).bind Value.eraseCore = some endValue :=
    Option.bind_eq_some_iff.mpr ⟨_, reached.lookup, reached.erased⟩
  exact Synthesized.code.inj (Option.some.inj (call.selected_endpoint_checked.symm.trans reads))

/-- The returned lexical member is at the actual retained target
    universe, even though the source was a recomputed product code. -/
theorem result_type :
    call.fixed.premises.data.atArguments call.fixed.result.arguments.identity = reached.code.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let emitted := SignatureNativeCodeEndpointTransport.emitted call
  exact (congrArg (call.fixed.premises.data.atArguments call.fixed.result.arguments.identity).apply
    (emitted.atParameter parameter)).symm.trans
      ((congrArg Russell.decoded.projection.apply (upper_member parameter)).symm.trans
        ((SignatureNativeCodeEndpointTransport.filler_signed_code call (endpoint_code_of_source call rfl) parameter true).trans
          (congrArg (fun target => target.name.apply parameter) target_name)))

end
end NatCubical.Glue.Sections.SignatureNativeComputedCodeTransportExample
