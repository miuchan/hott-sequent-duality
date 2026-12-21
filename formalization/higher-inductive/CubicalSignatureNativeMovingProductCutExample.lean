import CubicalSignatureNativeExternalKernelExample
import CubicalSignatureKaposiKovacsNativeComputedProductCut
import CubicalSignatureNativeRawSmallApplicationRead
import CubicalSignatureNativeRawSequentialCodeJApplication

namespace NatCubical.Glue.Sections.SignatureNativeMovingProductCutExample

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term SectionAt MemberAt LargePathAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over externalArgument externalArgument_at codePathLine decodedArgument decodedArgument_at)
open SignatureLargeFormations (Formed)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck)
open SignatureNativeExternalKernelExample (host)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureNativeRawSmallApplicationRead (Selected read read_complete)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section
set_option maxHeartbeats 1800000

/-- The caller parameter is itself an arbitrary Russell code line. -/
abbrev base : Context.{0} := paths russellUniverse.{0}

def genericLine : NamedLine base russellUniverse.{0} where
  value := fun line => line
  natural _ _ := rfl
  endpoint := endpoint _
  end_at _ _ := rfl

abbrev firstCode : Term base russellUniverse.{0} := Term.named genericLine.codeIdentity.first
abbrev nextCode : Term base russellUniverse.{0} := Term.named genericLine.codeIdentity.next
abbrev resultFamily : Term base russellUniverse.{0} := Term.named (units base).classify
abbrev binder := Binder.codes firstCode.name

private abbrev external := units base
private abbrev trivial := Map.identityMap base
private abbrev pathBodyLine := genericLine.substitute external.family.projection
private abbrev pathBody : TypeForm external.family.total :=
  .codeIdentity (Term.named pathBodyLine.codeIdentity.first) (Term.named pathBodyLine.codeIdentity.next)
private abbrev pathForm : TypeForm base := .externalProduct external pathBody

private def pathFunctionTerm : Term base pathForm.formed.total :=
  Term.named (DependentProduct.abstract (a := external.family.projection) (b := pathBody.formed.projection)
    pathBodyLine.codeProof (fun _ => rfl))

private theorem pathFunctionAt : Over pathForm.formed.projection trivial pathFunctionTerm := fun _ => rfl

private def pathFunction : Value base := .bound ⟨base, pathForm, trivial⟩ pathFunctionTerm pathFunctionAt

private abbrev pathArgument := externalArgument trivial external (ExternalTheory.pullArgument trivial (singleton base))

private theorem pathArgumentAt : Over external.family.projection trivial pathArgument := externalArgument_at _ _ _

private def pathTerm : Term base pathBody.formed.total :=
  SignatureLargeApplication.apply trivial pathBody.formed pathFunctionTerm pathFunctionAt pathArgument pathArgumentAt

private theorem pathTermAt : Over pathBody.formed.projection pathArgument.name pathTerm :=
  SignatureLargeApplication.apply_at trivial pathBody.formed pathFunctionTerm pathFunctionAt pathArgument pathArgumentAt

def suppliedLine : NamedLine base russellUniverse.{0} := codePathLine pathArgument.name pathBodyLine.codeIdentity pathTerm pathTermAt

def actualProof : LargePathAt suppliedLine.codeIdentity := ⟨Term.named suppliedLine.codeProof, fun _ => rfl⟩

private def suppliedProof : Synthesized base :=
  .codePath suppliedLine.codeIdentity actualProof

private abbrev positiveDomain := Russell.decodeFibrant resultFamily.name
private abbrev positiveType : TypeForm base := .inductiveProduct resultFamily .universeType
private abbrev positiveResult := Formed.universeFamily positiveDomain.family.total

private def producerBody : Map positiveDomain.family.total positiveResult.family.total where
  apply point := ⟨point, resultFamily.name.apply point.1⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (resultFamily.name.natural point.1 sub))

private def producerTerm : Term base positiveType.formed.total :=
  Term.named (DependentProduct.abstract (a := positiveDomain.family.projection) (b := positiveResult.family.projection)
    producerBody (fun _ => rfl))

private theorem producerAt : Over positiveType.formed.projection trivial producerTerm := fun _ => rfl

private def producer : Value base := .bound ⟨base, positiveType, trivial⟩ producerTerm producerAt

private def withMethod (method : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap _, [method, .core (.code firstCode), .core (.code nextCode),
    pathFunction, .core (.code resultFamily), producer]⟩

private abbrev prototype := withMethod (.core (.code firstCode))
private abbrev opened := prototype.underMotive binder
private abbrev extension := opened.underExternal external

private def shiftTerm {X Y : Context.{0}} (change : Map X Y) (term : Term Y russellUniverse.{0}) :
    Term X russellUniverse.{0} :=
  ⟨change.thenMap term.name, .substitute term.expr (.named change)⟩

private def leaf : Term extension.total russellUniverse.{0} :=
  shiftTerm (sourceDomain opened external).family.projection (shiftTerm binder.forget resultFamily)

private def product : Product opened.total := smallProduct (scope := opened) (domain := external) leaf

private theorem leaf_classified : leaf.name = (units extension.total).classify :=
  let change := (sourceDomain opened external).family.projection.thenMap binder.forget
  (classify_change (units base) change).symm.trans (congrArg Fibrant.classify (units_reindex change))

private def nativeLeaf : MemberAt leaf.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (units extension.total)).symm.trans
    (congrArg Russell.decodeFibrant leaf_classified.symm)))
      (show SectionAt (units extension.total) from ⟨(singleton extension.total).term, fun _ => rfl⟩)

private def productSection : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
  ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family nativeLeaf.term.name
    nativeLeaf.atParameter), fun _ => rfl⟩

private def openedMember : MemberAt product.form.name := cast (congrArg SectionAt product.form_decodes.symm) productSection
private abbrev methodType := binder.refl.thenMap product.form.name

private def methodMember : MemberAt methodType :=
  SignatureLexical.member binder.refl product.form.name (binder.refl.thenMap openedMember.term.name)
    (fun point => openedMember.atParameter (binder.refl.apply point))

abbrev scope := withMethod (.core (.member methodType methodMember))

def proofSource : RawTerm := .externalApply (.variable 3) 9
def motiveSource : RawTerm := .infinitaryProduct 7 (.variable 6)
def functionSource : RawTerm := .codeJ (.variable 1) motiveSource (.variable 0) (.variable 2) proofSource
def applicationSource : RawTerm := .infinitaryApply functionSource 4
def writtenSpine : RawTerm := .positiveApply (.variable 5) applicationSource

private theorem start_reads : RawTerm.code host scope (.variable 1) = some firstCode := rfl

private theorem proof_kernel_reads : (RawTerm.elaborate host scope proofSource).bind Value.eraseCore = some suppliedProof := by
  have applied := (Host.largeApply_iff host scope trivial external pathBody pathFunctionTerm pathFunctionAt 9 _).mpr
    ⟨external, singleton base, rfl, rfl, rfl⟩
  rw [proofSource, RawTerm.elaborate]
  change (host.largeApply scope pathFunction 9).bind Value.eraseCore = _
  exact Option.bind_eq_some_iff.mpr ⟨_, applied, rfl⟩

theorem proof_checks :
    (RawTerm.elaborate host scope proofSource).bind Value.eraseCore = some (.codePath suppliedLine.codeIdentity actualProof) :=
  proof_kernel_reads

theorem proof_endpoints : suppliedLine.codeIdentity.first = firstCode.name ∧ suppliedLine.codeIdentity.next = nextCode.name := by
  constructor
  · exact Map.equal_of_apply_eq (fun probe => congrArg firstCode.name.apply (pathArgumentAt probe))
  · exact Map.equal_of_apply_eq (fun probe => congrArg nextCode.name.apply (pathArgumentAt probe))

private theorem body_reads : RawTerm.code host ((scope.underMotive binder).underExternal external) (.variable 6) = some leaf := rfl

private theorem motive_reads : RawTerm.code host (scope.underMotive binder) motiveSource = some product.form := by
  have accepted := (RawTerm.infinitary_product_iff host (scope.underMotive binder) 7 (.variable 6) _).mpr
    ⟨external, rfl, leaf, body_reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

private abbrev rawStart : Synthesized base := .code firstCode
private abbrev rawMethod : Synthesized base := .member methodType methodMember

private theorem premises_present : Nonempty (BasedRead host scope binder motiveSource (.variable 0)) := by
  have premise : SignatureSurface.Binding.MethodPremise host.identity binder product.form rawMethod := rfl
  obtain ⟨⟨data, inferred, converted⟩, constructed⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder product.form rawMethod).mpr premise
  exact ⟨⟨product.form, motive_reads, rawMethod, rfl, data, inferred, converted, constructed⟩⟩

private def premises := Classical.choice premises_present

private theorem native_call_present :
    (kernelCheck host.identity rawStart rfl premises.data premises.body premises.converted (.code nextCode) suppliedProof).isSome := by
  obtain ⟨lower, lowerAt⟩ := (host.identity.conversion_exists suppliedLine.codeIdentity.first firstCode.name).mpr proof_endpoints.1
  obtain ⟨upper, upperAt⟩ := (host.identity.conversion_exists suppliedLine.codeIdentity.next nextCode.name).mpr proof_endpoints.2
  unfold kernelCheck
  change ((host.identity.conversion suppliedLine.codeIdentity.first firstCode.name).bind fun lower =>
    (host.identity.conversion suppliedLine.codeIdentity.next nextCode.name).bind fun upper => some (_ : KernelResult premises.data)).isSome
  rw [lowerAt, Option.bind_some, upperAt, Option.bind_some]
  rfl

def kernel : JRead host scope rawStart motiveSource (.variable 0) (.variable 2) proofSource :=
  ⟨binder, rfl, premises, .code nextCode, rfl, suppliedProof, proof_kernel_reads,
    Option.get _ native_call_present, (Option.some_get native_call_present).symm⟩

def elimination : Elimination host scope (.variable 1) motiveSource (.variable 0) (.variable 2) proofSource :=
  ⟨firstCode, start_reads, kernel⟩

theorem read_j : readCodeJ host scope (.variable 1) motiveSource (.variable 0) (.variable 2) proofSource = some elimination :=
  elimination.replays

def generated : CoreRead host scope functionSource := CoreRead.codeJ start_reads kernel

def recovered : RecoveredProduct host scope functionSource := ⟨generated, ofCodeJ start_reads kernel⟩

theorem recovered_native : recoverFromSource host scope functionSource = some recovered :=
  recoverFromSource_codeJ_replays host scope start_reads kernel

theorem proof_is_whole {d : Nat} (probe : base.At d) :
    (SignatureLexical.largeLine suppliedLine.codeIdentity actualProof).value probe = probe := by
  change external.family.projection.apply (pathArgument.name.apply probe) = probe
  exact pathArgumentAt probe

theorem selected_kernel_whole {d : Nat} (probe : base.At d) :
    (elimination.fixed.result.arguments.identity.apply probe).path.2 = probe := by
  let getLine : Synthesized base → Option (base.At d)
    | .codePath type proof => some ((SignatureLexical.largeLine type proof).value probe)
    | _ => none
  have original := Option.some.inj (congrArg getLine elimination.selected.proofExact)
  exact (congrArg (fun arguments => (arguments.identity.apply probe).path.2) elimination.selected_arguments).trans
    ((elimination.selected.arguments_whole probe).trans (original.symm.trans (proof_is_whole probe)))

theorem retained_kernel_substitution : recovered.2.substitution = kernel.result.arguments.identity := rfl

theorem computed_head : RawTerm.readComputedProduct host scope functionSource = some recovered.2.head :=
  readComputedProduct_of_recovered host scope recovered_native

theorem previous_cut_absent : host.smallApplyWithOrigin scope (.core (.member generated.code generated.member)) 4 = none := by
  apply (Host.smallApplyWithOrigin_eq_none_iff host scope _ _).mpr
  exact ⟨rfl, Host.smallApplyAtOrigin_core host scope (.member generated.code generated.member) 4⟩

private theorem argument_domain : external.reindex scope.parameters = recovered.2.product.domain.reindex recovered.2.substitution := by
  have domain : recovered.2.product.domain = external.reindex (scope.underMotive kernel.binder).parameters :=
    congrArg (fun choice : Fibrant.{1,0} base => choice.reindex (scope.underMotive kernel.binder).parameters)
      (Option.some.inj ((productOfJ kernel).externalRead.symm.trans (show host.external.type _ 7 = some external from rfl)))
  have parameters : recovered.2.substitution.thenMap (scope.underMotive kernel.binder).parameters = scope.parameters :=
    Map.equal_of_apply_eq (fun probe => kernel.result.arguments.parameter_at probe)
  exact ((congrArg external.reindex parameters.symm).trans
    (external.reindex_compose (scope.underMotive kernel.binder).parameters recovered.2.substitution).symm).trans
    (congrArg (fun (family : Fibrant.{1,0} (scope.underMotive kernel.binder).total) =>
      family.reindex recovered.2.substitution) domain.symm)

def argument : Argument (recovered.2.product.domain.reindex recovered.2.substitution) :=
  argument_domain ▸ ExternalTheory.pullArgument scope.parameters (singleton base)

abbrev resultCode := recovered.2.resultCode argument
abbrev resultMember := recovered.2.resultMember argument

/-- The resulting code specializes the written inherited codomain
through the actual selected J substitution and external argument. -/
theorem result_code : resultCode = resultFamily.name := by
  let formed := productOfJ kernel
  let domain := formed.external.reindex (scope.underMotive binder).parameters
  let actualBody := shiftTerm domain.family.projection (shiftTerm binder.forget resultFamily)
  have atBody : RawTerm.code host ((scope.underMotive binder).underExternal formed.external) (.variable 6) = some actualBody := rfl
  have bodyName : recovered.2.product.body.name = recovered.2.product.domain.family.projection.thenMap
      (binder.forget.thenMap resultFamily.name) :=
    congrArg Term.name (Option.some.inj (formed.bodyRead.symm.trans atBody))
  let restore := recovered.2.product.domain.family.reindexFamilyMap recovered.2.substitution
  have through : (argument.term.name.thenMap restore.value).thenMap recovered.2.product.domain.family.projection =
      recovered.2.substitution := by
    apply Map.equal_of_apply_eq
    intro d probe
    exact (restore.over (argument.term.name.apply probe)).trans
      (congrArg recovered.2.substitution.apply (argument.over probe))
  have specializes : recovered.2.substitution.thenMap (binder.forget.thenMap resultFamily.name) = resultFamily.name := by
    apply Map.equal_of_apply_eq
    intro d probe
    have reads := congrArg (@resultFamily.name.apply d) (kernel.result.arguments.parameter_at probe)
    exact reads
  exact (congrArg (argument.term.name.thenMap restore.value).thenMap bodyName).trans
    ((congrArg (fun move => move.thenMap (binder.forget.thenMap resultFamily.name)) through).trans specializes)

/-- The direct ordinary checker uses the recovered Π after code J along
the written external path application. The host has no registered small head. -/
theorem application_checks : RawTerm.elaborate host scope applicationSource = some (.core (.member resultCode resultMember)) :=
  elaborate_infinitary_apply_recovered host scope recovered_native rfl (singleton base) rfl argument_domain

/-- Replay the ordered cut through the native supported reader's own
lexical entry, retaining the exact complete ordinary result. -/
theorem selected_cut : ∃ cut : Selected host scope functionSource 4,
    read host scope functionSource 4 = some cut ∧ cut.value = .core (.member resultCode resultMember) :=
  read_complete application_checks

private theorem producer_argument : Nonempty {argument : MemberAt (trivial.thenMap resultFamily.name) //
    host.identity.member resultMember = some argument} := by
  obtain ⟨argument, found⟩ := (host.identity.member_exists resultMember).mpr (show resultCode = trivial.thenMap resultFamily.name from result_code)
  exact ⟨⟨argument, found⟩⟩

private def producerArgument := Classical.choice producer_argument

private def specialized : Value base := Value.applyAt trivial .universeType producerTerm producerAt
  (decodedArgument trivial resultFamily producerArgument.val) (decodedArgument_at trivial resultFamily producerArgument.val)

/-- The actual positive producer consumes the ordinary small-cut result.
The whole written spine elaborates as a universe code. -/
theorem spine_checks : ∃ result, RawTerm.code host scope writtenSpine = some result ∧ result.name = resultFamily.name := by
  have cut := (Value.positiveApply_product_iff host.identity trivial resultFamily .universeType producerTerm producerAt
    (.core (.member resultCode resultMember)) specialized).mpr
    ⟨resultCode, resultMember, producerArgument.val, rfl, producerArgument.property, rfl⟩
  have ordinary : RawTerm.elaborate host scope writtenSpine = some specialized := by
    rw [writtenSpine, RawTerm.elaborate]
    exact Option.bind_eq_some_iff.mpr ⟨producer, rfl, Option.bind_eq_some_iff.mpr ⟨_, application_checks, cut⟩⟩
  refine ⟨_, Option.bind_eq_some_iff.mpr ⟨specialized, ordinary, rfl⟩, ?_⟩
  apply Map.equal_of_apply_eq
  intro d probe
  change resultFamily.name.apply (positiveDomain.family.projection.apply
    ((decodedArgument trivial resultFamily producerArgument.val).name.apply probe)) = resultFamily.name.apply probe
  exact congrArg (@resultFamily.name.apply d) (decodedArgument_at trivial resultFamily producerArgument.val probe)

theorem spine_needs_sequential_resolution : SignatureNativeRawSequentialCodeJApplication.needsSequentialResolution writtenSpine :=
  SignatureNativeRawSequentialCodeJApplication.needsSequentialResolution_infinitary
    (address := 5) (operands := [.positive applicationSource]) rfl (List.mem_cons_self ..)

end
end NatCubical.Glue.Sections.SignatureNativeMovingProductCutExample
