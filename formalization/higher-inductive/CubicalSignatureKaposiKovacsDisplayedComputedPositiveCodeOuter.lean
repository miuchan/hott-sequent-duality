import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducer

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context Arguments MemberIdentity)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsDisplayedExternal (smallProduct)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base abstract_product)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact kernel_reflexivity)

noncomputable section

def outerProduct (method : Value base) : Product outerScope.total :=
  smallProduct (scope := outerScope) (domain := outerExternal) (computedCodomain method)

private def originalOperand : MemberAt (computedCodomain emptySlot).name :=
  ((operand_code emptySlot producerAtBase).trans (codomain_name emptySlot).symm) ▸
    (actualOperand emptySlot).member

abbrev outerMethodCode := outerBinder.refl.thenMap (outerProduct emptySlot).form.name

private def pulledMember {X Y : Context.{0}} (change : Map Y X)
    {code : Map X russellUniverse.{0}} (member : MemberAt code) : MemberAt (change.thenMap code) :=
  SignatureLexical.member change code (change.thenMap member.term.name)
    (fun point => member.atParameter (change.apply point))

def outerMethod : MemberAt outerMethodCode :=
  pulledMember outerBinder.refl (abstract_product (outerProduct emptySlot) originalOperand)

abbrev chosenMethod : Value base := .core (.member outerMethodCode outerMethod)
abbrev scope := context chosenMethod methodAtBase producerAtBase

def motiveSource : RawTerm := .infinitaryProduct 7 codeSource

def functionSource : RawTerm :=
  .memberJ (.variable 1) (.variable 2) motiveSource (.variable 0) (.variable 2)
    (.memberRefl (.variable 1) (.variable 2))

def firstApplication : RawTerm := .infinitaryApply functionSource 4
def applicationSource : RawTerm := .infinitaryApply firstApplication 6

theorem outer_code_reads : RawTerm.code host scope (.variable 1) = some unitCode := rfl

theorem outer_point_reads :
    (RawTerm.elaborate host scope (.variable 2)).bind (host.atMember unitCode) = some unitMember := by
  exact (host.identity.member_eq_some _ _).mpr ⟨rfl, rfl⟩

theorem outer_motive_reads :
    RawTerm.code host (scope.underMotive outerBinder) motiveSource = some (outerProduct chosenMethod).form := by
  have formed := (RawTerm.infinitary_product_iff host (scope.underMotive outerBinder) 7 codeSource _).mpr
    ⟨outerExternal, rfl, computedCodomain chosenMethod, computed_codomain_reads chosenMethod, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, formed, rfl⟩

private abbrev rawMethod : Synthesized base := .member outerMethodCode outerMethod
private abbrev rawStart : Synthesized base := .member unitCode.name unitMember

private theorem product_body_name {X : Context.{0}} (domain : Fibrant.{1,0} X)
    (first next : Term domain.family.total russellUniverse.{0})
    (same : first.name = next.name) :
    (⟨domain, first⟩ : Product X).form.name = (⟨domain, next⟩ : Product X).form.name :=
  congrArg (fun body => SmallDisplayedProducts.code domain (Russell.decodeFibrant body)) same

private theorem equal_outer_product_name : (outerProduct emptySlot).form.name = (outerProduct chosenMethod).form.name :=
  product_body_name (outerProduct emptySlot).domain (computedCodomain emptySlot) (computedCodomain chosenMethod)
    ((codomain_name emptySlot).trans (codomain_name chosenMethod).symm)

private theorem native_ingredients : Nonempty (BasedRead host scope outerBinder motiveSource (.variable 0)) := by
  have fits : SignatureSurface.Binding.MethodPremise host.identity outerBinder (outerProduct chosenMethod).form rawMethod :=
    congrArg outerBinder.refl.thenMap equal_outer_product_name
  obtain ⟨⟨data, inferred, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity outerBinder (outerProduct chosenMethod).form rawMethod).mpr fits
  exact ⟨⟨(outerProduct chosenMethod).form, outer_motive_reads, rawMethod, rfl, data, inferred, converted, prepared⟩⟩

def outerPremises := Classical.choice native_ingredients

private abbrev proofCode :=
  (MemberIdentity.reflexive unitCode.name unitMember.term.name unitMember.atParameter).code
private abbrev reflexiveMember : MemberAt proofCode :=
  ⟨Term.named (MemberIdentity.refl unitCode.name unitMember.term.name unitMember.atParameter), fun _ => rfl⟩
private abbrev reflexive : Synthesized base := .member proofCode reflexiveMember

private theorem reflect_member_reads {H : Host.{0}} {current : Scope.{0}} {rawType rawPoint : RawTerm}
    (code : Term current.total russellUniverse.{0}) (member : MemberAt code.name)
    (codeRead : RawTerm.code H current rawType = some code)
    (memberRead : (RawTerm.elaborate H current rawPoint).bind (H.atMember code) = some member) :
    RawTerm.elaborate H current (.memberRefl rawType rawPoint) =
      (SignatureSurface.Binding.reflectReflexivity (.member code.name member)).map Value.core := by
  rw [RawTerm.elaborate]
  change (RawTerm.code H current rawType).bind _ = _
  simp only [codeRead, Option.bind_some, memberRead]
  rfl

private theorem raw_reflexive_reads :
    RawTerm.elaborate host scope (.memberRefl (.variable 1) (.variable 2)) = some (.core reflexive) :=
  reflect_member_reads (H := host) (current := scope) (rawType := .variable 1) (rawPoint := .variable 2)
    unitCode unitMember outer_code_reads outer_point_reads

private theorem proof_reads :
    (RawTerm.elaborate host scope (.memberRefl (.variable 1) (.variable 2))).bind Value.eraseCore = some reflexive :=
  congrArg (fun option => option.bind Value.eraseCore) raw_reflexive_reads

private theorem outer_kernel_present :
    (kernelCheck host.identity rawStart rfl outerPremises.data outerPremises.body outerPremises.converted rawStart reflexive).isSome := by
  have conditions : SignatureSurface.Binding.MemberPremises host.identity unitMember rawStart reflexive := by
    refine ⟨show unitCode.name = unitCode.name from rfl, ?_⟩
    rfl
  obtain ⟨result, accepted⟩ := (SignatureSurface.Binding.member_succeeds host.identity unitMember outerPremises.data
    outerPremises.body outerPremises.converted rawStart reflexive).mpr conditions
  have actual : (kernelCheck host.identity rawStart rfl outerPremises.data
      outerPremises.body outerPremises.converted rawStart reflexive).map KernelResult.output = some result :=
    (kernel_check_exact host.identity rawStart rfl outerPremises.data
      outerPremises.body outerPremises.converted rawStart reflexive).trans accepted
  obtain ⟨checked, found, _⟩ := Option.map_eq_some_iff.mp actual
  exact Option.isSome_of_eq_some found

def outerJ : JRead host scope rawStart motiveSource (.variable 0) (.variable 2) (.memberRefl (.variable 1) (.variable 2)) :=
  ⟨outerBinder, rfl, outerPremises, rawStart, rfl, reflexive, proof_reads,
    Option.get _ outer_kernel_present, (Option.some_get outer_kernel_present).symm⟩

def outerComputed : CoreRead host scope functionSource :=
  CoreRead.memberJ outer_code_reads outer_point_reads outerJ

theorem outer_function_reads :
    RawTerm.elaborate host scope functionSource = some (.core (.member outerComputed.code outerComputed.member)) :=
  outerComputed.checked

private theorem member_reflexive_substitution {H : Host.{0}} {current : Scope.{0}}
    {value : Map current.total russellUniverse.{0}} (member : MemberAt value)
    {body method endpoint proof : RawTerm}
    (read : JRead H current (.member value member) body method endpoint proof)
    (atPoint : read.endpoint = .member value member)
    (reflected : SignatureSurface.Binding.reflectReflexivity (.member value member) = some read.proof) :
    read.result.arguments.identity = read.binder.refl := by
  have chosen := read.kernelAt
  rw [atPoint] at chosen
  exact congrArg (fun entry : Arguments read.binder => entry.identity)
    (kernel_reflexivity H.identity (.member value member) read.inferred read.premises.data
      read.premises.body read.premises.converted reflected chosen)

theorem outer_native_substitution : outerJ.result.arguments.identity = outerBinder.refl :=
  member_reflexive_substitution (H := host) (current := scope) (value := unitCode.name)
    unitMember outerJ rfl rfl

def outerFormation : Formation host (scope.underMotive outerBinder) 7 codeSource outerJ.premises.code :=
  ⟨outerExternal, rfl, computedCodomain chosenMethod, computed_codomain_reads chosenMethod,
    Option.some.inj (outer_motive_reads.symm.trans outerJ.premises.codeAt)⟩

abbrev actualOuterHead : Host.ComputedProductHead scope :=
  ⟨outerScope.total, outerProduct chosenMethod, outerJ.result.arguments.identity⟩

abbrev outerProvenance : Host.ComputedProductProvenance scope :=
  ⟨actualOuterHead, .transported operandProduct (operandJ chosenMethod producerAtBase).result.arguments.identity
    (computed_origin_name chosenMethod) .last⟩

/-- Recovery follows the actual positive operand whose Π code the codomain emits. -/
theorem outer_origin_reads :
    RawTerm.readComputedProductProvenance host scope functionSource = some outerProvenance := by
  have outer := readComputedProductProvenance_memberJ host scope outer_code_reads outer_point_reads outerJ outerFormation
  have tail := Formation.readTail_positive host outerFormation (operand_origin_reads chosenMethod) (computed_origin_name chosenMethod)
  exact outer.trans (congrArg (fun selected => some (⟨actualOuterHead, selected⟩ : Host.ComputedProductProvenance scope)) tail)

theorem outer_code_exact : actualOuterHead.substitution.thenMap actualOuterHead.product.form.name = outerComputed.code :=
  (ofJReadFromFormation outerJ outerComputed rfl outerFormation).exactCode

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
