import CubicalSignatureNativeProductOperandCutFailure
import CubicalSignatureKaposiKovacsAddressedOperandReplay

namespace NatCubical.Glue.Sections.SignatureNativeProductOperandProducerExample

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureExternalProducts (Product)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLargeFormations (Formed)
open SignatureBasedJReplay (kernelCheck kernel_reflexivity)
open SignatureBasedSourceReindex (kernel_output kernelMember)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead BasedRead codeJ_replay)
open SignatureKaposiKovacsComputedProductLiteralReplay (formation_code)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode next_not_last)
open SignatureKaposiKovacsPairedProductTails (Related)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
open SignatureNativeProductOperandCollision
open SignatureKaposiKovacsOrderedOperandReplay (operandSources hit hit_iff read_eq_search)
open SignatureKaposiKovacsAddressedOperandReplay (readAt readAt_iff)

noncomputable section

abbrev code : Term base russellUniverse.{0} := Term.named methodType
abbrev domain := Russell.decodeFibrant code.name
abbrev innerCode : Term domain.family.total russellUniverse.{0} :=
  shiftTerm domain.family.projection code
abbrev innerDomain := Russell.decodeFibrant innerCode.name
abbrev innerType : TypeForm domain.family.total := .inductiveProduct innerCode .universeType
abbrev producerType : TypeForm base := .inductiveProduct code innerType

private def output : Map innerDomain.family.total (Formed.typeUniverse innerDomain.family.total).total where
  apply point := ⟨point, innerCode.name.apply point.1⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (innerCode.name.natural point.1 sub))

private abbrev innerFunction : Map domain.family.total innerType.formed.total :=
  DependentProduct.abstract (b := (Formed.typeUniverse innerDomain.family.total).projection) output (fun _ => rfl)

private def producer : Term base producerType.formed.total :=
  Term.named (DependentProduct.abstract (b := innerType.formed.projection) innerFunction (fun _ => rfl))

private theorem producer_at : Over producerType.formed.projection (Map.identityMap base) producer := fun _ => rfl

def programScope : Scope.{0} :=
  {extended with locals := extended.locals ++ [.bound (TypeAt.here producerType) producer producer_at]}

abbrev programMotive := programScope.underMotive bind
abbrev programBody := programMotive.underExternal external

private theorem literal_formation :
    RawTerm.readProductFormation host programMotive motiveSource = some outerFormation := by
  have atLeaf : RawTerm.code host (programBody.underExternal innerExternal) (.variable 3) = some terminalLeaf := rfl
  have bodyAt : RawTerm.code host programBody innerSource = some innerProduct.form := rfl
  have inner := RawTerm.readProductFormation_replays host programBody (token := 8) (body := .variable 3) rfl atLeaf
  have innerExact : RawTerm.readProductFormation host programBody innerSource = some innerFormation := inner
  rw [motiveSource, RawTerm.readProductFormation_replays host programMotive
    (external := external) rfl bodyAt, innerExact]
  exact congrArg (fun tail => some (⟨product, tail⟩ : Host.ProductReading programMotive.total))
    (Host.ProductTail.ofBody_replays product innerFormation rfl)

private theorem saved_formation :
    RawTerm.readProductFormation host programMotive aliasMotive = some aliasFormation := by
  have bodyAt : RawTerm.code host programBody aliasSource = some aliasCode := rfl
  rw [aliasMotive, RawTerm.readProductFormation_replays host programMotive
    (external := external) rfl bodyAt]
  rfl

private def codeJ (motive : RawTerm) : RawTerm :=
  .codeJ (.variable 1) motive (.variable 0) (.variable 1) (.codeRefl (.variable 1))

private def atRefl (read : Host.ProductReading programMotive.total) : Host.ComputedProductProvenance programScope :=
  ⟨⟨programMotive.total, read.product, bind.refl⟩, read.tail⟩

private theorem transported_member {X : Context.{u}} {first shifted : Map X russellUniverse.{u}} (same : first = shifted)
    (value : MemberAt first) : Synthesized.member first value = .member shifted (same ▸ value) := by
  cases same
  rfl

/-- Both original J spellings are checked in the producer's actual scope. -/
private theorem operand_check {motive : RawTerm} {read : Host.ProductReading programMotive.total}
    (formed : RawTerm.readProductFormation host programMotive motive = some read)
    (named : read.product.form.name = product.form.name) :
    RawTerm.readComputedProductProvenance host programScope (codeJ motive) = some (atRefl read) ∧
      ∃ result : MemberAt methodType,
        RawTerm.elaborate host programScope (codeJ motive) = some (.core (.member methodType result)) := by
  have fits : SignatureSurface.Binding.MethodPremise host.identity bind read.product.form rawMethod :=
    congrArg bind.refl.thenMap named.symm
  obtain ⟨⟨data, body, method⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity bind read.product.form rawMethod).mpr fits
  have beginning : RawTerm.code host programScope (.variable 1) = some A := rfl
  have proofAt : (RawTerm.elaborate host programScope (.codeRefl (.variable 1))).bind Value.eraseCore = some rawProof := rfl
  have kernelPresent := (SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity rawStart
    (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind) data body method rawStart rawProof).mpr ⟨rfl, rfl⟩
  let kernel := Option.get _ kernelPresent
  have kernelAt := (Option.some_get kernelPresent).symm
  let premises : BasedRead host programScope bind motive (.variable 0) :=
    ⟨read.product.form, formation_code formed, rawMethod, rfl, data, body, method, prepared⟩
  let call : JRead host programScope rawStart motive (.variable 0) (.variable 1) (.codeRefl (.variable 1)) :=
    ⟨bind, rfl, premises, rawStart, rfl, rawProof, proofAt, kernel, kernelAt⟩
  have reflexive : kernel.arguments = Arguments.reflexivity bind := kernel_reflexivity host.identity rawStart
    (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind) data body method
    (show SignatureSurface.Binding.reflectReflexivity rawStart = some rawProof from rfl) kernelAt
  have exactCode : data.atArguments kernel.arguments.identity = methodType :=
    (congrArg (fun args : Arguments bind => args.identity.thenMap data.code) reflexive).trans
      (congrArg bind.refl.thenMap (premises.code_exact.trans named))
  refine ⟨?_, ⟨exactCode ▸ kernelMember kernel, (codeJ_replay beginning call).trans ?_⟩⟩
  · have actual := host.readJProductWith_replays programScope
      (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind)
      (fun current => RawTerm.readProductFormation host (programScope.underMotive current) motive)
      read formed _ _ _ rfl rfl proofAt prepared kernelAt
    unfold codeJ
    rw [RawTerm.readComputedProductProvenance]
    change (RawTerm.code host programScope (.variable 1)).bind _ = _
    rw [beginning]
    erw [Option.bind_some]
    exact actual.trans (congrArg (fun args : Arguments bind =>
      some (⟨⟨programMotive.total, read.product, args.identity⟩, read.tail⟩ : Host.ComputedProductProvenance programScope)) reflexive)
  · exact congrArg (fun value => some (Value.core value))
      ((kernel_output kernel).trans (transported_member exactCode (kernelMember kernel)))

abbrev literalEntry := atRefl outerFormation
abbrev aliasEntry := atRefl aliasFormation

theorem literal_operand :
    RawTerm.readComputedProductProvenance host programScope functionSource = some literalEntry ∧
      ∃ result : MemberAt methodType,
        RawTerm.elaborate host programScope functionSource = some (.core (.member methodType result)) :=
  operand_check literal_formation rfl

theorem alias_operand :
    RawTerm.readComputedProductProvenance host programScope aliasOperand = some aliasEntry ∧
      ∃ result : MemberAt methodType,
        RawTerm.elaborate host programScope aliasOperand = some (.core (.member methodType result)) :=
  operand_check saved_formation alias_names

abbrev firstSource : RawTerm := .positiveApply (.variable 3) functionSource
def beforeSource : RawTerm := .positiveApply firstSource (.variable 0)
def shadowSource : RawTerm := .positiveApply firstSource aliasOperand

private theorem producer_reads : RawTerm.elaborate host programScope (.variable 3) =
    some (.bound ⟨base, producerType, Map.identityMap base⟩ producer producer_at) :=
  rfl

set_option maxHeartbeats 1500000 in
private theorem accepted {written : RawTerm} {member : MemberAt methodType}
    (read : RawTerm.elaborate host programScope written = some (.core (.member methodType member))) :
    ∃ emitted, RawTerm.code host programScope (.positiveApply firstSource written) = some emitted ∧ emitted.name = methodType := by
  obtain ⟨innerMember, firstAt⟩ := literal_operand.2
  let start := Map.identityMap base
  let argument := decodedArgument start code innerMember
  let argumentAt : Over domain.family.projection start argument :=
    fun point => decodedArgument_at start code innerMember point
  let value := SignatureLargeApplication.apply start innerType.formed producer producer_at argument argumentAt
  let valueAt : Over innerType.formed.projection argument.name value :=
    fun point => SignatureLargeApplication.apply_at start innerType.formed producer producer_at argument argumentAt point
  have first : RawTerm.elaborate host programScope firstSource =
      some (.bound ⟨domain.family.total, innerType, argument.name⟩ value valueAt) := by
    apply (RawTerm.positive_apply_iff host programScope (.variable 3) functionSource _).mpr
    refine ⟨_, _, producer_reads, firstAt, ?_⟩
    exact (Value.positiveApply_product_iff host.identity start code innerType producer producer_at _ _).mpr
      ⟨methodType, innerMember, innerMember, rfl, (host.identity.member_eq_some _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  have captured : argument.name.thenMap innerCode.name = methodType :=
    Map.equal_of_apply_eq fun point => congrArg methodType.apply (argumentAt point)
  let original : MemberAt (argument.name.thenMap innerCode.name) := captured.symm ▸ member
  let selected := decodedArgument argument.name innerCode original
  let selectedAt : Over innerDomain.family.projection argument.name selected :=
    fun point => decodedArgument_at argument.name innerCode original point
  let finished := Value.applyAt argument.name .universeType value valueAt selected selectedAt
  have complete : RawTerm.elaborate host programScope (.positiveApply firstSource written) = some finished := by
    apply (RawTerm.positive_apply_iff host programScope firstSource written _).mpr
    refine ⟨_, _, first, read, ?_⟩
    exact (Value.positiveApply_product_iff host.identity argument.name innerCode .universeType value valueAt _ _).mpr
      ⟨methodType, member, original, rfl, (host.identity.member_eq_some _ _).mpr ⟨captured.symm, rfl⟩, rfl⟩
  let extract : Map (Formed.typeUniverse innerDomain.family.total).total russellUniverse.{0} :=
    ⟨fun point => point.2, fun _ _ => rfl⟩
  let emitted := (SignatureLargeApplication.apply argument.name (Formed.typeUniverse innerDomain.family.total)
    value valueAt selected selectedAt).follow extract
  refine ⟨emitted, Option.bind_eq_some_iff.mpr ⟨finished, complete, rfl⟩, ?_⟩
  apply Map.equal_of_apply_eq
  intro d point
  change innerCode.name.apply ((selected.name.apply point).1) = _
  exact (congrArg innerCode.name.apply (selectedAt point)).trans (congrArg (fun map => map.apply point) captured)

theorem before_accepts :
    ∃ emitted, RawTerm.code host programScope beforeSource = some emitted ∧
      RawTerm.readCodeProductOperand host programScope emitted.name beforeSource = some literalEntry := by
  obtain ⟨emitted, evaluated, named⟩ := accepted (written := .variable 0) (member := method) rfl
  refine ⟨emitted, evaluated, ?_⟩
  rw [named, read_eq_search host programScope methodType beforeSource]
  have literalHit : hit host programScope methodType functionSource = some literalEntry :=
    hit_iff.mpr ⟨literal_operand.1, rfl⟩
  change ([.variable 0, functionSource] : List RawTerm).findSome? (hit host programScope methodType) = _
  simp only [List.findSome?_cons, show hit host programScope methodType (.variable 0) = none from rfl, literalHit]

theorem shadow_accepts :
    ∃ emitted, RawTerm.code host programScope shadowSource = some emitted ∧
      RawTerm.readCodeProductOperand host programScope emitted.name shadowSource = some aliasEntry := by
  obtain ⟨result, checked⟩ := alias_operand.2
  obtain ⟨emitted, evaluated, named⟩ := accepted checked
  exact ⟨emitted, evaluated, named ▸ RawTerm.readCodeProductOperand_positive_replays host programScope
    alias_operand.1 (congrArg bind.refl.thenMap alias_names)⟩

/-- At the actual accepted producer code, the default hit is the alias.
    Its later checked position still supplies the literal dependent tail. -/
theorem shadow_retains_address :
    ∃ emitted, RawTerm.code host programScope shadowSource = some emitted ∧ emitted.name = methodType ∧
      RawTerm.readCodeProductOperand host programScope emitted.name shadowSource = some aliasEntry ∧
      readAt host programScope emitted.name shadowSource 1 = some literalEntry ∧
      ¬ Related (Map.identityMap programScope.total) literalEntry aliasEntry := by
  obtain ⟨_, checked⟩ := alias_operand.2
  obtain ⟨emitted, emittedAt, named⟩ := accepted checked
  refine ⟨emitted, emittedAt, named, ?_, ?_, next_not_last rfl rfl⟩
  · exact RawTerm.readCodeProductOperand_positive_replays host programScope alias_operand.1
      ((congrArg bind.refl.thenMap alias_names).trans named.symm)
  · exact readAt_iff.mpr ⟨functionSource, rfl, literal_operand.1, named.symm⟩

end
end NatCubical.Glue.Sections.SignatureNativeProductOperandProducerExample
