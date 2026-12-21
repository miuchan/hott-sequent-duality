import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term MemberAt SectionAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base terminalMap naturals numeral shiftTerm abstract_product A)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck kernel_reflexivity)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

abbrev extensionProjection := (sourceDomain outerScope outerExternal).family.projection

def inheritedA : Term bodyScope.total russellUniverse.{0} :=
  shiftTerm extensionProjection (shiftTerm outerBinder.forget A)

abbrev operandBinder := Binder.codes inheritedA.name
abbrev operandScope := bodyScope.underMotive operandBinder
abbrev operandExternal := naturals bodyScope.base
abbrev operandExtension := operandScope.underExternal operandExternal

def operandLeaf : Term operandExtension.total russellUniverse.{0} :=
  shiftTerm (sourceDomain operandScope operandExternal).family.projection
    (shiftTerm operandBinder.forget inheritedA)

def operandProduct : Product operandScope.total :=
  smallProduct (scope := operandScope) (domain := operandExternal) operandLeaf

private theorem operand_leaf_classify : operandLeaf.name = (naturals operandExtension.total).classify := by
  let change := (sourceDomain operandScope operandExternal).family.projection.thenMap
    (operandBinder.forget.thenMap forgetBody)
  exact (classify_change (naturals base) change).symm.trans
    (congrArg Fibrant.classify (PresheafNat.fibrantNat.reindex_compose (terminalMap base) change))

private def operandLeafMember : MemberAt operandLeaf.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals operandExtension.total)).symm.trans
    (congrArg Russell.decodeFibrant operand_leaf_classify.symm)))
    (show SectionAt (naturals operandExtension.total) from ⟨(numeral operandExtension.total 0).term, fun _ => rfl⟩)

abbrev operandMethodCode := operandBinder.refl.thenMap operandProduct.form.name

def operandMethod : MemberAt operandMethodCode :=
  let body := abstract_product operandProduct operandLeafMember
  SignatureLexical.member operandBinder.refl operandProduct.form.name
    (operandBinder.refl.thenMap body.term.name) (fun point => body.atParameter (operandBinder.refl.apply point))

def methodAtBase : Value base :=
  Value.weaken sectionBody (.core (.member operandMethodCode operandMethod))

def bodyAt (outerMethod function : Value base) : Scope.{0} :=
  ((context outerMethod methodAtBase function).underMotive outerBinder).underExternal outerExternal

def operandMotive : RawTerm := .infinitaryProduct 8 (.variable 7)

def operandSource : RawTerm :=
  .codeJ (.variable 5) operandMotive (.variable 6) (.variable 5) (.codeRefl (.variable 5))

variable (outerMethod function : Value base)

theorem inherited_A_reads : RawTerm.code host (bodyAt outerMethod function) (.variable 5) = some inheritedA := rfl

theorem operand_leaf_reads :
    RawTerm.code host (((bodyAt outerMethod function).underMotive operandBinder).underExternal operandExternal)
      (.variable 7) = some operandLeaf := rfl

theorem operand_motive_reads :
    RawTerm.code host ((bodyAt outerMethod function).underMotive operandBinder) operandMotive =
      some operandProduct.form := by
  have accepted := (RawTerm.infinitary_product_iff host ((bodyAt outerMethod function).underMotive operandBinder)
    8 (.variable 7) _).mpr ⟨operandExternal, rfl, operandLeaf, operand_leaf_reads outerMethod function, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

private def methodInBody : Synthesized bodyScope.total :=
  SignatureLexical.weaken extensionProjection
    (SignatureLexical.weaken outerBinder.forget
      (SignatureLexical.weaken sectionBody (.member operandMethodCode operandMethod)))

private theorem restored_method_type :
    SignatureSurface.Binding.MethodPremise host.identity operandBinder operandProduct.form methodInBody := by
  change (forgetBody.thenMap sectionBody).thenMap operandMethodCode = operandMethodCode
  rw [section_body_right]
  rfl

private abbrev nativeStart : Synthesized bodyScope.total := .code inheritedA
private abbrev operandIdentity := SignatureIdentityCompiler.CodeIdentity.reflexive inheritedA.name
private abbrev path := SignatureIdentityCompiler.CodeIdentity.refl inheritedA.name
private def nativeProof : Synthesized bodyScope.total := .codePath operandIdentity ⟨Term.named path, fun _ => rfl⟩

private theorem premises_present :
    Nonempty (BasedRead host (bodyAt outerMethod function) operandBinder operandMotive (.variable 6)) := by
  obtain ⟨⟨data, inferred, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity operandBinder operandProduct.form methodInBody).mpr restored_method_type
  exact ⟨⟨operandProduct.form, operand_motive_reads outerMethod function, methodInBody, rfl, data, inferred, converted, prepared⟩⟩

def operandPremises := Classical.choice (premises_present outerMethod function)

private theorem native_accepts :
    (kernelCheck host.identity nativeStart rfl (operandPremises outerMethod function).data
      (operandPremises outerMethod function).body (operandPremises outerMethod function).converted
      nativeStart nativeProof).isSome := by
  obtain ⟨conversion, found⟩ := (host.identity.conversion_exists inheritedA.name inheritedA.name).mpr rfl
  unfold kernelCheck
  change ((host.identity.conversion inheritedA.name inheritedA.name).bind fun a =>
    (host.identity.conversion inheritedA.name inheritedA.name).bind fun b =>
      some (_ : KernelResult (operandPremises outerMethod function).data)).isSome
  rw [found, Option.bind_some, Option.bind_some]
  rfl

def operandJ :
    JRead host (bodyAt outerMethod function) nativeStart operandMotive (.variable 6) (.variable 5)
      (.codeRefl (.variable 5)) :=
  ⟨operandBinder, rfl, operandPremises outerMethod function, nativeStart, rfl, nativeProof, rfl,
    Option.get _ (native_accepts outerMethod function), (Option.some_get (native_accepts outerMethod function)).symm⟩

def operandCore : CoreRead host (bodyAt outerMethod function) operandSource :=
  CoreRead.codeJ (inherited_A_reads outerMethod function) (operandJ outerMethod function)

/-- The operand is a genuine J-produced member of the literal small product in its actual scope. -/
theorem operand_reads :
    RawTerm.elaborate host (bodyAt outerMethod function) operandSource =
      some (.core (.member (operandCore outerMethod function).code (operandCore outerMethod function).member)) :=
  (operandCore outerMethod function).checked

theorem operand_native_substitution :
    (operandJ outerMethod function).result.arguments.identity = operandBinder.refl := by
  let call := operandJ outerMethod function
  have specialized := kernel_reflexivity host.identity nativeStart call.inferred call.premises.data call.premises.body
    call.premises.converted (show SignatureSurface.Binding.reflectReflexivity nativeStart = some nativeProof from rfl) call.kernelAt
  exact congrArg (fun input : Arguments operandBinder => input.identity) specialized

theorem operand_code :
    (operandCore outerMethod function).code = operandMethodCode := by
  let call := operandJ outerMethod function
  have body : call.premises.code = operandProduct.form :=
    Option.some.inj (call.premises.codeAt.symm.trans (operand_motive_reads outerMethod function))
  change call.result.arguments.identity.thenMap call.premises.data.code = _
  exact (congrArg call.result.arguments.identity.thenMap (call.premises.code_exact.trans (congrArg Term.name body))).trans
    (congrArg (fun map => map.thenMap operandProduct.form.name) (operand_native_substitution outerMethod function))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
