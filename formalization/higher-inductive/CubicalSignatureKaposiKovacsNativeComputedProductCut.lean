import CubicalSignatureKaposiKovacsDisplayedDecodedSpineCore

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsNativeProductResidual

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureExternalProducts (Argument Product)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)

universe u v w z

noncomputable section

section Formation

variable (host : Host.{u}) (scope : Scope.{u}) (token : Nat) (source : RawTerm)

/-- Reconstruct the actual native product from its external domain and the original body check. -/
structure Formation (written : Term scope.total russellUniverse.{u}) where
  external : Fibrant.{u+1,u} scope.base
  externalRead : host.external.type scope.base token = some external
  body : Term (scope.underExternal external).total russellUniverse.{u}
  bodyRead : RawTerm.code host (scope.underExternal external) source = some body
  exact : (⟨external.reindex scope.parameters, body⟩ : Product scope.total).form = written

abbrev Formation.product {written : Term scope.total russellUniverse.{u}} (read : Formation host scope token source written) :
    Product scope.total := ⟨read.external.reindex scope.parameters, read.body⟩

def readFormation : Option ((written : Term scope.total russellUniverse.{u}) × Formation host scope token source written) :=
  ((host.external.type scope.base token).attach).bind fun external =>
    ((RawTerm.code host (scope.underExternal external.val) source).attach).map fun body =>
      ⟨(⟨external.val.reindex scope.parameters, body.val⟩ : Product scope.total).form,
        ⟨external.val, external.property, body.val, body.property, rfl⟩⟩

private theorem attach_bind_map {A : Type v} {B : Type w} {C : Type z} (value : Option A)
    (retain : {a // value = some a} → Option B) (forget : B → C) (ordinary : A → Option C)
    (reads : ∀ actual, (retain actual).map forget = ordinary actual.val) :
    (value.attach.bind retain).map forget = value.bind ordinary := by
  cases value with
  | none => rfl
  | some term => exact reads ⟨term, rfl⟩

private theorem attach_map_map {A : Type v} {B : Type w} {C : Type z} (value : Option A)
    (retain : {a // value = some a} → B) (forget : B → C) (ordinary : A → C)
    (reads : ∀ actual, forget (retain actual) = ordinary actual.val) :
    (value.attach.map retain).map forget = value.map ordinary := by
  cases value with
  | none => rfl
  | some term => exact congrArg some (reads ⟨term, rfl⟩)

theorem readFormation_exact : (readFormation host scope token source).map Sigma.fst =
    RawTerm.code host scope (.infinitaryProduct token source) := by
  let ordinary := fun domain : Fibrant.{u+1,u} scope.base =>
    (RawTerm.code host (scope.underExternal domain) source).map fun body =>
      (⟨domain.reindex scope.parameters, body⟩ : Product scope.total).form
  calc
    _ = (host.external.type scope.base token).bind ordinary := by
      unfold readFormation
      apply attach_bind_map
      intro external
      exact attach_map_map _ _ _ _ fun _ => rfl
    _ = _ := by
      change _ = (RawTerm.elaborate host scope (.infinitaryProduct token source)).bind Host.asCode
      rw [RawTerm.elaborate]
      cases host.external.type scope.base token with
      | none => rfl
      | some domain =>
        change ((RawTerm.code host (scope.underExternal domain) source).map (fun body =>
          (⟨domain.reindex scope.parameters, body⟩ : Product scope.total).form)) = ((RawTerm.code host (scope.underExternal domain) source).map
          (fun body => Value.core (.code (⟨domain.reindex scope.parameters, body⟩ : Product scope.total).form))).bind Host.asCode
        cases RawTerm.code host (scope.underExternal domain) source <;> rfl

/-- Successful native motive reading determines an exact product certificate. -/
theorem formation_of_checked {written : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope (.infinitaryProduct token source) = some written) :
    ∃ actual : Formation host scope token source written, readFormation host scope token source = some ⟨written, actual⟩ := by
  obtain ⟨⟨formed, actual⟩, selected, same⟩ := Option.map_eq_some_iff.mp
    ((readFormation_exact host scope token source).trans checked)
  cases same
  exact ⟨actual, selected⟩

end Formation

section Residual

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
  (computed : CoreRead host scope source)

/-- The source has already returned an actual core member. Its residual retains
    the original product and the exact selected native substitution. -/
structure NativeProductResidual where
  origin : Context.{u}
  product : Product origin
  substitution : Map scope.total origin
  exactCode : substitution.thenMap product.form.name = computed.code

namespace NativeProductResidual

variable {computed} (residual : NativeProductResidual computed)

/-- Forget the already checked member, retaining the original product coordinates
    consumed by the native syntax checker. -/
abbrev head : Host.ComputedProductHead scope := ⟨residual.origin, residual.product, residual.substitution⟩

abbrev resultCode (argument : Argument (residual.product.domain.reindex residual.substitution)) : Map scope.total russellUniverse.{u} :=
  argument.term.name.thenMap (residual.product.reindex residual.substitution).body.name

/-- The native result is the actual checked core member applied along its retained product. -/
def resultMember (argument : Argument (residual.product.domain.reindex residual.substitution)) : MemberAt (residual.resultCode argument) :=
  residual.product.headAlong residual.substitution residual.exactCode computed.member argument

/-- Check the new typed branch without changing the ordinary raw checker. -/
def cutAtOrigin (token : Nat) : Option (Value scope.total) := by
  classical
  exact (host.external.term scope.base token).bind fun selected =>
    if aligns : selected.1.reindex scope.parameters = residual.product.domain.reindex residual.substitution then
      let argument : Argument (residual.product.domain.reindex residual.substitution) :=
        aligns ▸ ExternalTheory.pullArgument scope.parameters selected.2
      some (.core (.member (residual.resultCode argument) (residual.resultMember argument)))
    else none

/-- The new branch has a precise typed result determined by the actual external lookup and domain alignment. -/
theorem cutAtOrigin_replays {token : Nat} {external : Fibrant.{u+1,u} scope.base} (selected : Argument external)
    (found : host.external.term scope.base token = some ⟨external, selected⟩)
    (aligns : external.reindex scope.parameters = residual.product.domain.reindex residual.substitution) :
    let argument : Argument (residual.product.domain.reindex residual.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters selected
    residual.cutAtOrigin token = some (.core (.member (residual.resultCode argument) (residual.resultMember argument))) := by
  unfold cutAtOrigin
  dsimp only
  rw [found, Option.bind_some, dite_eq_left aligns]

/-- Acceptance of the typed residual branch records the actual external lookup and its exact alignment. -/
theorem cutAtOrigin_iff (token : Nat) (result : Value scope.total) :
    residual.cutAtOrigin token = some result ↔
      ∃ (external : Fibrant.{u+1,u} scope.base) (selected : Argument external)
        (aligns : external.reindex scope.parameters = residual.product.domain.reindex residual.substitution),
        host.external.term scope.base token = some ⟨external, selected⟩ ∧
        let argument : Argument (residual.product.domain.reindex residual.substitution) :=
          aligns ▸ ExternalTheory.pullArgument scope.parameters selected
        result = .core (.member (residual.resultCode argument) (residual.resultMember argument)) := by
  classical
  constructor
  · intro accepted
    unfold cutAtOrigin at accepted
    obtain ⟨⟨external, selected⟩, found, output⟩ := Option.bind_eq_some_iff.mp accepted
    by_cases aligns : external.reindex scope.parameters = residual.product.domain.reindex residual.substitution
    · rw [dite_eq_left aligns] at output
      exact ⟨external, selected, aligns, found, (Option.some.inj output).symm⟩
    · rw [dite_eq_right aligns] at output
      cases output
  · rintro ⟨external, selected, aligns, found, rfl⟩
    exact residual.cutAtOrigin_replays selected found aligns

/-- A typed extension first runs the existing kernel. A successful existing result is retained literally. -/
def cutWithResidual (token : Nat) : Option (Value scope.total) :=
  (RawTerm.elaborate host scope (.infinitaryApply source token)).orElse fun _ => residual.cutAtOrigin token

theorem cutWithResidual_existing {token : Nat} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.infinitaryApply source token) = some result) :
    residual.cutWithResidual token = some result := by
  simp only [cutWithResidual, accepted, Option.orElse_some]

theorem cutWithResidual_origin {token : Nat} {result : Value scope.total}
    (absent : RawTerm.elaborate host scope (.infinitaryApply source token) = none)
    (formed : residual.cutAtOrigin token = some result) : residual.cutWithResidual token = some result := by
  simp only [cutWithResidual, absent, Option.orElse_none, formed]

end NativeProductResidual

end Residual

section Producers

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
  {start : Synthesized scope.total} {token : Nat} {body method endpoint proof : RawTerm}
  (call : JRead host scope start (.infinitaryProduct token body) method endpoint proof)

/-- The actual opened native motive check supplies the original product. -/
def productOfJ : Formation host (scope.underMotive call.binder) token body call.premises.code :=
  Classical.choose (formation_of_checked host (scope.underMotive call.binder) token body call.premises.codeAt)

theorem productOfJ_replays :
    readFormation host (scope.underMotive call.binder) token body = some ⟨call.premises.code, productOfJ call⟩ :=
  Classical.choose_spec (formation_of_checked host (scope.underMotive call.binder) token body call.premises.codeAt)

/-- Recognize the selected native J motive by its actual optional formation read. -/
def readProductOfJ : Option (Formation host (scope.underMotive call.binder) token body call.premises.code) :=
  let result := readFormation host (scope.underMotive call.binder) token body
  result.attach.map fun (selected : { actual // result = some actual }) =>
    have equation : result.map Sigma.fst = some selected.val.1 :=
      congrArg (fun value => value.map Sigma.fst) selected.property
    have same : selected.val.1 = call.premises.code := Option.some.inj (equation.symm.trans
      ((readFormation_exact host (scope.underMotive call.binder) token body).trans call.premises.codeAt))
    same ▸ selected.val.2

theorem readProductOfJ_replays : readProductOfJ call = some (productOfJ call) := by
  unfold readProductOfJ
  dsimp only
  rw [Option.attach_eq_some _ ⟨⟨call.premises.code, productOfJ call⟩, productOfJ_replays call⟩]
  rfl

/-- Keep the exact native J substitution and its read product. -/
def ofJReadFromFormation (computed : CoreRead host scope source) (same : CoreRead.jCode call = computed.code)
    (read : Formation host (scope.underMotive call.binder) token body call.premises.code) : NativeProductResidual computed :=
  ⟨(scope.underMotive call.binder).total, read.product, call.result.arguments.identity,
    (congrArg call.result.arguments.identity.thenMap ((congrArg Term.name read.exact).trans call.premises.code_exact.symm)).trans same⟩

def ofJRead (computed : CoreRead host scope source) (same : CoreRead.jCode call = computed.code) : NativeProductResidual computed :=
  ofJReadFromFormation call computed same (productOfJ call)

variable {rawStart : RawTerm} {point : Term scope.total russellUniverse.{u}}

/-- Source-only recovery for universe J, with the actual accepted kernel inputs and current output. -/
def ofCodeJ (startAt : RawTerm.code host scope rawStart = some point)
    (call : JRead host scope (.code point) (.infinitaryProduct token body) method endpoint proof) :
    NativeProductResidual (CoreRead.codeJ startAt call) :=
  ofJRead call (CoreRead.codeJ startAt call) rfl

/-- Source-only recovery for member J, using its actual original code and point. -/
def ofMemberJ {rawType rawPoint : RawTerm} {code : Term scope.total russellUniverse.{u}}
    {member : MemberAt code.name} (codeAt : RawTerm.code host scope rawType = some code)
    (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some member)
    (call : JRead host scope (.member code.name member) (.infinitaryProduct token body) method endpoint proof) :
    NativeProductResidual (CoreRead.memberJ codeAt pointAt call) :=
  ofJRead call (CoreRead.memberJ codeAt pointAt call) rfl

end Producers

section SourceRecovery

open SignatureKaposiKovacsDisplayedTermIdentity (readJ)

variable (host : Host.{u}) (scope : Scope.{u})

/-- The observed native core result and its exact original product are recovered together. -/
abbrev RecoveredProduct (source : RawTerm) := (native : CoreRead host scope source) × NativeProductResidual native

def recoverCodeJ (rawStart : RawTerm) (token : Nat) (rawBody method endpoint proof : RawTerm) :
    Option (RecoveredProduct host scope (.codeJ rawStart (.infinitaryProduct token rawBody) method endpoint proof)) :=
  ((RawTerm.code host scope rawStart).attach).bind fun start =>
    (readJ host scope (.code start.val) (.infinitaryProduct token rawBody) method endpoint proof).bind fun call =>
      (readProductOfJ call).map fun formed =>
        let checked := CoreRead.codeJ start.property call
        ⟨checked, ofJReadFromFormation call checked rfl formed⟩

def recoverMemberJ (rawType rawPoint : RawTerm) (token : Nat) (rawBody method endpoint proof : RawTerm) :
    Option (RecoveredProduct host scope (.memberJ rawType rawPoint (.infinitaryProduct token rawBody) method endpoint proof)) :=
  ((RawTerm.code host scope rawType).attach).bind fun code =>
    (((RawTerm.elaborate host scope rawPoint).bind (host.atMember code.val)).attach).bind fun point =>
      (readJ host scope (.member code.val.name point.val) (.infinitaryProduct token rawBody) method endpoint proof).bind fun call =>
        (readProductOfJ call).map fun formed =>
          let checked := CoreRead.memberJ code.property point.property call
          ⟨checked, ofJReadFromFormation call checked rfl formed⟩

/-- Inspect the written type of the actual J result and recover only an explicit small-product motive. -/
def recoverFromSource : (source : RawTerm) → Option (RecoveredProduct host scope source)
  | .codeJ rawStart (.infinitaryProduct token rawBody) method endpoint proof =>
    recoverCodeJ host scope rawStart token rawBody method endpoint proof
  | .memberJ rawType rawPoint (.infinitaryProduct token rawBody) method endpoint proof =>
    recoverMemberJ host scope rawType rawPoint token rawBody method endpoint proof
  | _ => none

theorem recoverFromSource_codeJ_replays {rawStart rawBody method endpoint proof : RawTerm} {token : Nat}
    {start : Term scope.total russellUniverse.{u}} (startAt : RawTerm.code host scope rawStart = some start)
    (call : JRead host scope (.code start) (.infinitaryProduct token rawBody) method endpoint proof) :
    recoverFromSource host scope (.codeJ rawStart (.infinitaryProduct token rawBody) method endpoint proof) =
      some ⟨CoreRead.codeJ startAt call, ofCodeJ startAt call⟩ := by
  unfold recoverFromSource recoverCodeJ
  dsimp only
  rw [Option.attach_eq_some _ ⟨start, startAt⟩, Option.bind_some, call.replay, Option.bind_some, readProductOfJ_replays]
  rfl

theorem recoverFromSource_memberJ_replays {rawType rawPoint rawBody method endpoint proof : RawTerm} {token : Nat}
    {code : Term scope.total russellUniverse.{u}} (codeAt : RawTerm.code host scope rawType = some code)
    {point : MemberAt code.name} (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (call : JRead host scope (.member code.name point) (.infinitaryProduct token rawBody) method endpoint proof) :
    recoverFromSource host scope (.memberJ rawType rawPoint (.infinitaryProduct token rawBody) method endpoint proof) =
      some ⟨CoreRead.memberJ codeAt pointAt call, ofMemberJ codeAt pointAt call⟩ := by
  unfold recoverFromSource recoverMemberJ
  dsimp only
  rw [Option.attach_eq_some _ ⟨code, codeAt⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨point, pointAt⟩, Option.bind_some, call.replay, Option.bind_some, readProductOfJ_replays]
  rfl

/-- Read the still-unused literal products under the actual checked external binder. -/
def Formation.readTail {scope : Scope.{u}} {formation : Nat} {rawBody : RawTerm}
    {written : Term scope.total russellUniverse.{u}} (read : Formation host scope formation rawBody written) :
    Host.ProductTail read.product :=
  let extended := scope.underExternal read.external
  Host.ProductTail.ofCheckedBody read.product rfl (RawTerm.readProductFormation host extended rawBody)
    (fun _ => RawTerm.readCodeProductOperand host extended read.body.name rawBody)

/-- An actually checked literal product body supplies the next exact head. -/
theorem Formation.readTail_next {scope : Scope.{u}} {outerToken innerToken : Nat} {body : RawTerm}
    {written : Term scope.total russellUniverse.{u}}
    (outer : Formation host scope outerToken (.infinitaryProduct innerToken body) written)
    (inner : Formation host (scope.underExternal outer.external) innerToken body outer.body) :
    Formation.readTail host outer =
      .next inner.product (congrArg Term.name inner.exact) (Formation.readTail host inner) := by
  unfold Formation.readTail
  dsimp only
  rw [RawTerm.readProductFormation_replays host _ inner.externalRead inner.bodyRead]
  exact Host.ProductTail.ofBody_replays outer.product _ (congrArg Term.name inner.exact)

/-- The actual computed code and the original operand must name the same
    product in the checked body scope. The tail keeps the operand's origin. -/
theorem Formation.readTail_transported {scope : Scope.{u}} {outerToken : Nat} {body : RawTerm}
    {written : Term scope.total russellUniverse.{u}} (outer : Formation host scope outerToken body written)
    (noLiteral : RawTerm.readProductFormation host (scope.underExternal outer.external) body = none)
    {original : Host.ComputedProductProvenance (scope.underExternal outer.external)}
    (found : RawTerm.readCodeProductOperand host (scope.underExternal outer.external) outer.body.name body = some original)
    (formed : original.head.substitution.thenMap original.head.product.form.name = outer.body.name) :
    Formation.readTail host outer =
      .transported original.head.product original.head.substitution formed original.tail := by
  unfold Formation.readTail
  dsimp only
  rw [noLiteral]
  exact Host.ProductTail.ofCheckedBody_replays outer.product rfl _ original found formed

/-- The immediate positive operand supplies native provenance for a U-valued
    application only after the exact computed code comparison. -/
theorem Formation.readTail_positive {scope : Scope.{u}} {outerToken : Nat} {function input : RawTerm}
    {written : Term scope.total russellUniverse.{u}}
    (outer : Formation host scope outerToken (.positiveApply function input) written)
    {original : Host.ComputedProductProvenance (scope.underExternal outer.external)}
    (retained : RawTerm.readComputedProductProvenance host (scope.underExternal outer.external) input = some original)
    (formed : original.head.substitution.thenMap original.head.product.form.name = outer.body.name) :
    Formation.readTail host outer =
      .transported original.head.product original.head.substitution formed original.tail :=
  Formation.readTail_transported host outer rfl
    (RawTerm.readCodeProductOperand_positive_replays host _ retained formed) formed

private theorem readJProductWith_replays {start : Synthesized scope.total}
    {formation : Nat} {rawBody method endpoint proof : RawTerm}
    (call : JRead host scope start (.infinitaryProduct formation rawBody) method endpoint proof)
    (read : Formation host (scope.underMotive call.binder) formation rawBody call.premises.code) :
    host.readJProductWith scope start
      (fun binder => RawTerm.readProductFormation host (scope.underMotive binder) (.infinitaryProduct formation rawBody))
      ((RawTerm.elaborate host scope method).bind Value.eraseCore)
      ((RawTerm.elaborate host scope endpoint).bind Value.eraseCore)
      ((RawTerm.elaborate host scope proof).bind Value.eraseCore) =
      some ⟨⟨call.binder.scope, read.product, call.result.arguments.identity⟩, Formation.readTail host read⟩ := by
  apply host.readJProductWith_replays scope call.inferred _ ⟨read.product, Formation.readTail host read⟩
    (RawTerm.readProductFormation_replays host _ read.externalRead read.bodyRead) _ _ _
    call.premises.methodAt call.endpointAt call.proofAt _ call.kernelAt
  exact (congrArg (fun (code : Term call.binder.scope russellUniverse.{u}) =>
    SignatureSurface.Binding.motive host.identity call.binder code call.premises.method)
    read.exact).trans call.premises.prepared

/-- Replay the original J head and every checked literal product in its codomain. -/
theorem readComputedProductProvenance_codeJ {rawStart rawBody method endpoint proof : RawTerm} {token : Nat}
    {start : Term scope.total russellUniverse.{u}} (startAt : RawTerm.code host scope rawStart = some start)
    (call : JRead host scope (.code start) (.infinitaryProduct token rawBody) method endpoint proof)
    (read : Formation host (scope.underMotive call.binder) token rawBody call.premises.code) :
    RawTerm.readComputedProductProvenance host scope (.codeJ rawStart (.infinitaryProduct token rawBody) method endpoint proof) =
      some ⟨(ofJReadFromFormation call (CoreRead.codeJ startAt call) rfl read).head, Formation.readTail host read⟩ := by
  rw [RawTerm.readComputedProductProvenance]
  change (RawTerm.code host scope rawStart).bind _ = _
  rw [startAt]
  exact readJProductWith_replays host scope call read

/-- Replay the same literal product reading for a member-based J. -/
theorem readComputedProductProvenance_memberJ {rawType rawPoint rawBody method endpoint proof : RawTerm} {token : Nat}
    {code : Term scope.total russellUniverse.{u}} (codeAt : RawTerm.code host scope rawType = some code)
    {point : MemberAt code.name} (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (call : JRead host scope (.member code.name point) (.infinitaryProduct token rawBody) method endpoint proof)
    (read : Formation host (scope.underMotive call.binder) token rawBody call.premises.code) :
    RawTerm.readComputedProductProvenance host scope (.memberJ rawType rawPoint (.infinitaryProduct token rawBody) method endpoint proof) =
      some ⟨(ofJReadFromFormation call (CoreRead.memberJ codeAt pointAt call) rfl read).head, Formation.readTail host read⟩ := by
  rw [RawTerm.readComputedProductProvenance]
  change (RawTerm.code host scope rawType).bind _ = _
  rw [codeAt]
  change ((RawTerm.elaborate host scope rawPoint).bind (host.atMember code)).bind _ = _
  rw [pointAt]
  exact readJProductWith_replays host scope call read

/-- A historical source certificate agrees with the product selected by the
    structurally recursive native reader. -/
theorem readComputedProduct_of_recovered {source : RawTerm} {actual : RecoveredProduct host scope source}
    (recovered : recoverFromSource host scope source = some actual) :
    RawTerm.readComputedProduct host scope source = some actual.2.head := by
  cases source with
  | codeJ point motive method endpoint proof =>
    cases motive <;> simp only [recoverFromSource] at recovered
    case infinitaryProduct token rawBody =>
      obtain ⟨start, _, tail⟩ := Option.bind_eq_some_iff.mp recovered
      obtain ⟨call, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨read, _, same⟩ := Option.map_eq_some_iff.mp tail
      cases same
      exact congrArg (Option.map Host.ComputedProductProvenance.head)
        (readComputedProductProvenance_codeJ host scope start.property call read)
    all_goals cases recovered
  | memberJ code point motive method endpoint proof =>
    cases motive <;> simp only [recoverFromSource] at recovered
    case infinitaryProduct token rawBody =>
      obtain ⟨start, _, tail⟩ := Option.bind_eq_some_iff.mp recovered
      obtain ⟨point, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨call, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨read, _, same⟩ := Option.map_eq_some_iff.mp tail
      cases same
      exact congrArg (Option.map Host.ComputedProductProvenance.head)
        (readComputedProductProvenance_memberJ host scope start.property point.property call read)
    all_goals cases recovered
  | _ => cases recovered

/-- The optional source-only extension retains existing native cuts and otherwise checks a recovered product. -/
def cutFromSource (source : RawTerm) (token : Nat) : Option (Value scope.total) :=
  (RawTerm.elaborate host scope (.infinitaryApply source token)).orElse fun _ =>
    (recoverFromSource host scope source).bind fun actual => actual.2.cutAtOrigin token

theorem cutFromSource_existing {source : RawTerm} {token : Nat} {result : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.infinitaryApply source token) = some result) :
    cutFromSource host scope source token = some result := by
  simp only [cutFromSource, accepted, Option.orElse_some]

theorem cutFromSource_iff {source : RawTerm} {token : Nat} {result : Value scope.total} :
    cutFromSource host scope source token = some result ↔
      RawTerm.elaborate host scope (.infinitaryApply source token) = some result ∨
        (RawTerm.elaborate host scope (.infinitaryApply source token) = none ∧
          ∃ actual : RecoveredProduct host scope source, recoverFromSource host scope source = some actual ∧
            actual.2.cutAtOrigin token = some result) := by
  unfold cutFromSource
  cases prior : RawTerm.elaborate host scope (.infinitaryApply source token) with
  | none =>
    simp only [Option.orElse_none, reduceCtorEq, false_or, eq_self, true_and]
    exact Option.bind_eq_some_iff
  | some accepted => simp

private theorem previous_core_cut_absent {source : RawTerm} (computed : CoreRead host scope source) (token : Nat)
    (missing : host.smallProduct scope.total computed.code = none) :
    host.smallApplyWithOrigin scope (.core (.member computed.code computed.member)) token = none := by
  apply (host.smallApplyWithOrigin_eq_none_iff scope (.core (.member computed.code computed.member)) token).mpr
  refine ⟨?_, host.smallApplyAtOrigin_core scope (.member computed.code computed.member) token⟩
  unfold Host.smallApply
  cases host.external.term scope.base token with
  | none => rfl
  | some selected =>
    cases selected
    simp only [Option.bind_eq_bind, Option.bind_some, Value.eraseCore_core, missing, Option.bind_none]

/-- The recovered source-only capability computes its exact cut after the current native head lookup fails. -/
theorem elaborate_infinitary_apply_recovered {source : RawTerm} {token : Nat} {actual : RecoveredProduct host scope source}
    (recovered : recoverFromSource host scope source = some actual)
    (missing : host.smallProduct scope.total actual.1.code = none)
    {external : Fibrant.{u+1,u} scope.base} (selected : Argument external)
    (found : host.external.term scope.base token = some ⟨external, selected⟩)
    (aligns : external.reindex scope.parameters = actual.2.product.domain.reindex actual.2.substitution) :
    let argument : Argument (actual.2.product.domain.reindex actual.2.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters selected
    RawTerm.elaborate host scope (.infinitaryApply source token) =
      some (.core (.member (actual.2.resultCode argument) (actual.2.resultMember argument))) := by
  dsimp only
  apply RawTerm.infinitary_apply_of_computed host scope actual.1.checked
    (previous_core_cut_absent host scope actual.1 token missing)
  exact host.smallApplyComputed_replays scope actual.1.member (fun _ => RawTerm.readComputedProduct host scope source) actual.2.head
    (readComputedProduct_of_recovered host scope recovered) actual.2.exactCode selected found aligns

theorem cutFromSource_recovered {source : RawTerm} {token : Nat} {actual : RecoveredProduct host scope source}
    (recovered : recoverFromSource host scope source = some actual)
    (missing : host.smallProduct scope.total actual.1.code = none)
    {external : Fibrant.{u+1,u} scope.base} (selected : Argument external)
    (found : host.external.term scope.base token = some ⟨external, selected⟩)
    (aligns : external.reindex scope.parameters = actual.2.product.domain.reindex actual.2.substitution) :
    let argument : Argument (actual.2.product.domain.reindex actual.2.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters selected
    cutFromSource host scope source token =
      some (.core (.member (actual.2.resultCode argument) (actual.2.resultMember argument))) := by
  exact cutFromSource_existing host scope
    (elaborate_infinitary_apply_recovered host scope recovered missing selected found aligns)

end SourceRecovery

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsNativeProductResidual

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure

universe u

private theorem Host.checkedJ_is_member (host : Host.{u}) {Γ : Context.{u}}
    (start : Synthesized Γ) (motive : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u}))
    (method endpoint proof : Option (Synthesized Γ)) {result : Synthesized Γ}
    (accepted : host.checkedJ start motive method endpoint proof = some result) :
    ∃ (code : Map Γ russellUniverse.{u}) (member : MemberAt code), result = .member code member := by
  unfold Host.checkedJ at accepted
  obtain ⟨bound, _, tail⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨body, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨methodValue, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨prepared, formed, methodSection⟩, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨target, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨identity, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  rw [← SignatureBasedJReplay.kernel_check_exact] at tail
  obtain ⟨kernel, _, rfl⟩ := Option.map_eq_some_iff.mp tail
  exact ⟨_, _, rfl⟩

private theorem Host.checkedJ_code_absent (host : Host.{u}) {Γ : Context.{u}}
    (start : Synthesized Γ) (motive : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u}))
    (method endpoint proof : Option (Synthesized Γ)) :
    ((host.checkedJ start motive method endpoint proof).map Value.core).bind Host.asCode = none := by
  cases found : host.checkedJ start motive method endpoint proof with
  | none => rfl
  | some produced =>
    obtain ⟨_, _, rfl⟩ := host.checkedJ_is_member start motive method endpoint proof found
    rfl

/-- The name `codeJ` specifies the type of paths being eliminated.
    Its output is a member of a small motive, so it cannot synthesize a code. -/
theorem RawTerm.code_codeJ_absent (host : Host.{u}) (scope : Scope.{u})
    (start motive method endpoint proof : RawTerm) :
    RawTerm.code host scope (.codeJ start motive method endpoint proof) = none := by
  unfold RawTerm.code
  rw [RawTerm.elaborate]
  change ((RawTerm.code host scope start).bind _).bind Host.asCode = none
  cases RawTerm.code host scope start with
  | none => rfl
  | some point => exact host.checkedJ_code_absent (.code point) _ _ _ _

/-- The member-based J has the same small codomain restriction. -/
theorem RawTerm.code_memberJ_absent (host : Host.{u}) (scope : Scope.{u})
    (domain start motive method endpoint proof : RawTerm) :
    RawTerm.code host scope (.memberJ domain start motive method endpoint proof) = none := by
  unfold RawTerm.code
  rw [RawTerm.elaborate]
  change ((RawTerm.code host scope domain).bind _).bind Host.asCode = none
  cases RawTerm.code host scope domain with
  | none => rfl
  | some code =>
    change (((RawTerm.elaborate host scope start).bind (host.atMember code)).bind _).bind Host.asCode = none
    cases (RawTerm.elaborate host scope start).bind (host.atMember code) with
    | none => rfl
    | some point => exact host.checkedJ_code_absent (.member code.name point) _ _ _ _

end NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax
