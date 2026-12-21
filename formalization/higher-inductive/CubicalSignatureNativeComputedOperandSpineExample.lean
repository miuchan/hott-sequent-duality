import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeNativeExample
import CubicalSignatureKaposiKovacsOrderedOperandReplay

namespace NatCubical.Glue.Sections.SignatureNativeComputedOperandSpineExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureExternalProducts (Argument)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over apply_at weakenTerm decodedArgument decodedArgument_at externalArgument externalArgument_at)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureKaposiKovacsNativeProductResidual (Formation readComputedProductProvenance_codeJ)
open SignatureKaposiKovacsOrderedOperandReplay (operandSources hit hit_iff read_eq_search)

noncomputable section

abbrev domain := decodedDomain
abbrev middleDomain := units domain.family.total
abbrev earlier : Map middleDomain.family.total bodyScope.total :=
  middleDomain.family.projection.thenMap domain.family.projection
abbrev lastCode : Term middleDomain.family.total russellUniverse.{0} :=
  Term.named (earlier.thenMap operandMethodCode)
abbrev lastDomain := Russell.decodeFibrant lastCode.name
abbrev lastForm : TypeForm middleDomain.family.total := .inductiveProduct lastCode .universeType
abbrev middleForm : TypeForm domain.family.total := .externalProduct middleDomain lastForm
abbrev fullForm : TypeForm bodyScope.total := .inductiveProduct domainCode middleForm

def lastBody : Map lastDomain.family.total (Formed.typeUniverse lastDomain.family.total).total where
  apply point := ⟨point, lastCode.name.apply point.1⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (lastCode.name.natural point.1 sub))

abbrev lastFunction : Map middleDomain.family.total lastForm.formed.total :=
  DependentProduct.abstract (b := (Formed.typeUniverse lastDomain.family.total).projection) lastBody (fun _ => rfl)

abbrev middleFunction : Map domain.family.total middleForm.formed.total :=
  DependentProduct.abstract (b := lastForm.formed.projection) lastFunction (fun _ => rfl)

def producer : Term bodyScope.total fullForm.formed.total :=
  Term.named (DependentProduct.abstract (b := middleForm.formed.projection) middleFunction (fun _ => rfl))

def retainedProducer : Value base :=
  Value.weaken sectionBody (.bound (TypeAt.here fullForm) producer (fun _ => rfl))

abbrev scope := bodyAt chosenMethod retainedProducer
abbrev parameter : Map scope.total bodyScope.total := forgetBody.thenMap sectionBody
abbrev function :=
  weakenTerm extensionProjection (weakenTerm outerBinder.forget (weakenTerm sectionBody producer))

private theorem function_at : Over fullForm.formed.projection parameter function := fun _ => rfl

private theorem function_reads :
    RawTerm.elaborate host scope (.variable 7) =
      some (.bound ⟨bodyScope.total, fullForm, parameter⟩ function function_at) :=
  rfl

abbrev actualOperand := operandCore chosenMethod retainedProducer

private theorem first_fits : actualOperand.code = parameter.thenMap domainCode.name :=
  (operand_code chosenMethod retainedProducer).trans
    (congrArg (fun map => map.thenMap operandMethodCode) section_body_right).symm

def firstArgument : MemberAt (parameter.thenMap domainCode.name) := first_fits ▸ actualOperand.member
abbrev firstPoint := decodedArgument parameter domainCode firstArgument
private theorem firstAt : Over domain.family.projection parameter firstPoint :=
  fun point => decodedArgument_at parameter domainCode firstArgument point
abbrev firstFunction :=
  SignatureLargeApplication.apply parameter middleForm.formed function function_at firstPoint firstAt
private theorem firstFunctionAt : Over middleForm.formed.projection firstPoint.name firstFunction :=
  fun point => apply_at parameter middleForm.formed function function_at firstPoint firstAt point

def firstSource : RawTerm := .positiveApply (.variable 7) operandSource

theorem first_reads :
    RawTerm.elaborate host scope firstSource =
      some (.bound ⟨domain.family.total, middleForm, firstPoint.name⟩ firstFunction firstFunctionAt) := by
  apply (RawTerm.positive_apply_iff host scope (.variable 7) operandSource _).mpr
  refine ⟨_, _, function_reads, operand_reads chosenMethod retainedProducer, ?_⟩
  exact (Value.positiveApply_product_iff host.identity parameter domainCode middleForm function function_at _ _).mpr
    ⟨_, actualOperand.member, firstArgument, rfl, (host.identity.member_eq_some _ _).mpr ⟨first_fits, rfl⟩, rfl⟩

private theorem middle_fits :
    (units scope.base).reindex scope.parameters = middleDomain.reindex firstPoint.name :=
  (units_reindex scope.parameters).trans (units_reindex firstPoint.name).symm

def middleArgument : Argument (middleDomain.reindex firstPoint.name) :=
  middle_fits ▸ ExternalTheory.pullArgument scope.parameters (singleton scope.base)

abbrev middlePoint := externalArgument firstPoint.name middleDomain middleArgument
private theorem middleAt : Over middleDomain.family.projection firstPoint.name middlePoint :=
  fun point => externalArgument_at firstPoint.name middleDomain middleArgument point
abbrev nextFunction :=
  SignatureLargeApplication.apply firstPoint.name lastForm.formed firstFunction firstFunctionAt middlePoint middleAt
private theorem nextFunctionAt : Over lastForm.formed.projection middlePoint.name nextFunction :=
  fun point => apply_at firstPoint.name lastForm.formed firstFunction firstFunctionAt middlePoint middleAt point

def externalSource : RawTerm := .externalApply firstSource 4

theorem external_reads :
    RawTerm.elaborate host scope externalSource =
      some (.bound ⟨middleDomain.family.total, lastForm, middlePoint.name⟩ nextFunction nextFunctionAt) := by
  rw [externalSource, RawTerm.elaborate, first_reads]
  exact (host.largeApply_iff scope firstPoint.name middleDomain lastForm firstFunction firstFunctionAt 4 _).mpr
    ⟨units scope.base, singleton scope.base, middle_fits, rfl, rfl⟩

private theorem last_parameter : middlePoint.name.thenMap earlier = Map.identityMap scope.total := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg domain.family.projection.apply (middleAt point)).trans
    ((firstAt point).trans (congrArg (fun actual => actual.apply point) section_body_right))

private def pullMember {X Y : Context.{0}} (change : Map Y X) {code : Map X russellUniverse.{0}}
    (member : MemberAt code) : MemberAt (change.thenMap code) :=
  SignatureLexical.member change code (change.thenMap member.term.name) (fun point => member.atParameter (change.apply point))

private def inheritedMethod : MemberAt (parameter.thenMap operandMethodCode) :=
  pullMember extensionProjection (pullMember outerBinder.forget (pullMember sectionBody operandMethod))

private theorem inherited_reads :
    RawTerm.elaborate host scope (.variable 6) = some (.core (.member _ inheritedMethod)) := rfl

private theorem chosen_code : middlePoint.name.thenMap lastCode.name = operandMethodCode :=
  congrArg (fun map => map.thenMap operandMethodCode) last_parameter

/-- Both variants are actual native code-valued applications. The outer
    operand is either the checked J again, or its retained literal method. -/
theorem candidate_reads {written : RawTerm} {code : Map scope.total russellUniverse.{0}} {member : MemberAt code}
    (read : RawTerm.elaborate host scope written = some (.core (.member code member)))
    (same : code = operandMethodCode) :
    ∃ emitted, RawTerm.code host scope (.positiveApply externalSource written) = some emitted ∧
      emitted.name = operandMethodCode := by
  have fits := same.trans chosen_code.symm
  let argument : MemberAt (middlePoint.name.thenMap lastCode.name) := fits ▸ member
  let point := decodedArgument middlePoint.name lastCode argument
  let pointAt : Over lastDomain.family.projection middlePoint.name point :=
    fun cube => decodedArgument_at middlePoint.name lastCode argument cube
  let finished := Value.applyAt middlePoint.name .universeType nextFunction nextFunctionAt point pointAt
  have accepted : RawTerm.elaborate host scope (.positiveApply externalSource written) = some finished := by
    apply (RawTerm.positive_apply_iff host scope externalSource written _).mpr
    refine ⟨_, _, external_reads, read, ?_⟩
    exact (Value.positiveApply_product_iff host.identity middlePoint.name lastCode .universeType nextFunction nextFunctionAt _ _).mpr
      ⟨_, member, argument, rfl, (host.identity.member_eq_some _ _).mpr ⟨fits, rfl⟩, rfl⟩
  let readCode : Map (Formed.typeUniverse lastDomain.family.total).total russellUniverse.{0} :=
    ⟨fun value => value.2, fun _ _ => rfl⟩
  let emitted := (SignatureLargeApplication.apply middlePoint.name (Formed.typeUniverse lastDomain.family.total)
      nextFunction nextFunctionAt point pointAt).follow readCode
  refine ⟨emitted, Option.bind_eq_some_iff.mpr ⟨finished, accepted, rfl⟩, ?_⟩
  apply Map.equal_of_apply_eq
  intro d cube
  change lastCode.name.apply ((point.name.apply cube).1) = _
  exact (congrArg lastCode.name.apply (pointAt cube)).trans (congrArg (fun name => name.apply cube) chosen_code)

abbrev operandCall := operandJ chosenMethod retainedProducer
abbrev operandProvenance : Host.ComputedProductProvenance scope :=
  ⟨⟨operandScope.total, operandProduct, operandCall.result.arguments.identity⟩, .last⟩

theorem operand_provenance : RawTerm.readComputedProductProvenance host scope operandSource = some operandProvenance := by
  let formation : Formation host (scope.underMotive operandBinder) 8 (.variable 7) operandCall.premises.code :=
    ⟨operandExternal, rfl, operandLeaf, operand_leaf_reads chosenMethod retainedProducer,
      Option.some.inj ((operand_motive_reads chosenMethod retainedProducer).symm.trans operandCall.premises.codeAt)⟩
  exact readComputedProductProvenance_codeJ host scope (inherited_A_reads chosenMethod retainedProducer) operandCall formation

theorem operand_exact : operandProvenance.head.substitution.thenMap operandProvenance.head.product.form.name = operandMethodCode :=
  congrArg (fun change => change.thenMap operandProduct.form.name) (operand_native_substitution chosenMethod retainedProducer)

def literalOuter : RawTerm := .positiveApply externalSource (.variable 6)
def computedOuter : RawTerm := .positiveApply externalSource operandSource

theorem literal_candidates : operandSources literalOuter = [.variable 6, operandSource] := rfl
theorem computed_candidates : operandSources computedOuter = [operandSource, operandSource] := rfl

theorem literal_miss : hit host scope operandMethodCode (.variable 6) = none := rfl
theorem computed_hit : hit host scope operandMethodCode operandSource = some operandProvenance :=
  hit_iff.mpr ⟨operand_provenance, operand_exact⟩

/-- The outer lexical member checks at the exact product code, yet it
    has no computed provenance. Native recovery passes through the
    checked external application to the inner positive argument. -/
theorem literal_replays :
    ∃ emitted, RawTerm.code host scope literalOuter = some emitted ∧
      RawTerm.readCodeProductOperand host scope emitted.name literalOuter = some operandProvenance := by
  obtain ⟨emitted, codeAt, name⟩ := candidate_reads inherited_reads
    (congrArg (fun map => map.thenMap operandMethodCode) section_body_right)
  refine ⟨emitted, codeAt, ?_⟩
  rw [name, read_eq_search host scope operandMethodCode literalOuter, literal_candidates]
  simp only [List.findSome?_cons, literal_miss, computed_hit]

/-- Filling the outer argument with a second written occurrence of
    the checked J selects the first candidate instead, at the actual
    same emitted code. -/
theorem computed_replays :
    ∃ emitted, RawTerm.code host scope computedOuter = some emitted ∧
      RawTerm.readCodeProductOperand host scope emitted.name computedOuter = some operandProvenance := by
  obtain ⟨emitted, codeAt, name⟩ := candidate_reads (operand_reads chosenMethod retainedProducer)
    (operand_code chosenMethod retainedProducer)
  refine ⟨emitted, codeAt, ?_⟩
  rw [name, read_eq_search host scope operandMethodCode computedOuter, computed_candidates]
  simp only [List.findSome?_cons, computed_hit]

end
end NatCubical.Glue.Sections.SignatureNativeComputedOperandSpineExample
