import CubicalSignatureKaposiKovacsDisplayedComputedProductOrigin
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsNativeComputedProductCut

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term SectionAt MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck kernel_reflexivity)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

def base : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def terminalMap (X : Context.{0}) : Map X PresheafNat.terminal := ⟨fun _ => (), fun _ _ => rfl⟩

def naturals (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex (terminalMap X)

def numeral (X : Context.{0}) (n : Nat) : Argument (naturals X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def host : Host.{0} where
  external := ⟨fun X _ => some (naturals X), fun X n => some ⟨naturals X, numeral X n⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

def A : Term base russellUniverse.{0} := Term.named (naturals base).classify
abbrev bind := Binder.codes A.name

def nativeScope (method : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap _, [method, .core (.code A)]⟩

abbrev prototype := nativeScope (.core (.code A))
abbrev origin := prototype.underMotive bind
abbrev external := naturals base
abbrev extension := origin.underExternal external
abbrev innerExternal := naturals extension.base
abbrev leafScope := extension.underExternal innerExternal

def shiftTerm {X Y : Context.{0}} (change : Map X Y) (term : Term Y russellUniverse.{0}) :
    Term X russellUniverse.{0} :=
  ⟨change.thenMap term.name, .substitute term.expr (.named change)⟩

def terminalLeaf : Term leafScope.total russellUniverse.{0} :=
  shiftTerm (sourceDomain extension innerExternal).family.projection
    (shiftTerm (sourceDomain origin external).family.projection (shiftTerm bind.forget A))

def innerProduct : Product extension.total :=
  smallProduct (scope := extension) (domain := innerExternal) terminalLeaf

abbrev leaf := innerProduct.form
def product : Product origin.total := smallProduct (scope := origin) (domain := external) leaf

theorem terminal_leaf_classified : terminalLeaf.name = (naturals leafScope.total).classify := by
  let change := (sourceDomain extension innerExternal).family.projection.thenMap
    ((sourceDomain origin external).family.projection.thenMap bind.forget)
  have fitted : (naturals base).reindex change = naturals leafScope.total :=
    PresheafNat.fibrantNat.reindex_compose (terminalMap base) change
  exact (classify_change (naturals base) change).symm.trans (congrArg Fibrant.classify fitted)

def terminalMember : MemberAt terminalLeaf.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals leafScope.total)).symm.trans
    (congrArg Russell.decodeFibrant terminal_leaf_classified.symm)))
      (show SectionAt (naturals leafScope.total) from ⟨(numeral leafScope.total 0).term, fun _ => rfl⟩)

def abstract_product {X : Context.{0}} (product : Product X)
    (body : MemberAt product.body.name) : MemberAt product.form.name :=
  cast (congrArg SectionAt product.form_decodes.symm)
    (show SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) from
      ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family body.term.name
        body.atParameter), fun _ => rfl⟩)

def openedMember : MemberAt product.form.name :=
  abstract_product product (abstract_product innerProduct terminalMember)

abbrev methodType := bind.refl.thenMap product.form.name

def method : MemberAt methodType :=
  SignatureLexical.member bind.refl product.form.name (bind.refl.thenMap openedMember.term.name)
    (fun point => openedMember.atParameter (bind.refl.apply point))

abbrev scope := nativeScope (.core (.member methodType method))

abbrev innerSource : RawTerm := .infinitaryProduct 8 (.variable 3)
def motiveSource : RawTerm := .infinitaryProduct 7 innerSource
def functionSource : RawTerm := .codeJ (.variable 1) motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1))
def firstApplication : RawTerm := .infinitaryApply functionSource 4
def applicationSource : RawTerm := .infinitaryApply firstApplication 6

theorem start_reads : RawTerm.code host scope (.variable 1) = some A := rfl

theorem terminal_body_reads :
    RawTerm.code host (((scope.underMotive bind).underExternal external).underExternal innerExternal)
      (.variable 3) = some terminalLeaf :=
  rfl

theorem body_reads :
    RawTerm.code host ((scope.underMotive bind).underExternal external) innerSource = some leaf := by
  let site := (scope.underMotive bind).underExternal external
  have exactDomain : host.external.type site.base 8 = some innerExternal := rfl
  have accepted := (RawTerm.infinitary_product_iff host site 8 (.variable 3) _).mpr
    ⟨innerExternal, exactDomain, terminalLeaf, terminal_body_reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

theorem motive_reads :
    RawTerm.code host (scope.underMotive bind) motiveSource = some product.form := by
  have exactDomain : host.external.type (scope.underMotive bind).base 7 = some external := rfl
  have accepted := (RawTerm.infinitary_product_iff host (scope.underMotive bind) 7 innerSource _).mpr
    ⟨external, exactDomain, leaf, body_reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

abbrev rawStart : Synthesized base := .code A
abbrev rawMethod : Synthesized base := .member methodType method

theorem premises_present : Nonempty (BasedRead host scope bind motiveSource (.variable 0)) := by
  have premise : SignatureSurface.Binding.MethodPremise host.identity bind product.form rawMethod := rfl
  obtain ⟨⟨data, inferred, converted⟩, constructed⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity bind product.form rawMethod).mpr premise
  exact ⟨⟨product.form, motive_reads, rawMethod, rfl, data, inferred, converted, constructed⟩⟩

def premises := Classical.choice premises_present
abbrev argumentIdentity := SignatureIdentityCompiler.CodeIdentity.reflexive A.name
abbrev argumentProof := SignatureIdentityCompiler.CodeIdentity.refl A.name

def rawProof : Synthesized base :=
  .codePath argumentIdentity ⟨Term.named argumentProof, fun _ => rfl⟩

theorem proof_reads :
    (RawTerm.elaborate host scope (.codeRefl (.variable 1))).bind Value.eraseCore = some rawProof := by
  rfl

theorem native_call_present :
    (kernelCheck host.identity rawStart rfl premises.data premises.body premises.converted rawStart rawProof).isSome := by
  obtain ⟨conv, hc⟩ := (host.identity.conversion_exists A.name A.name).mpr rfl
  unfold kernelCheck
  change ((host.identity.conversion A.name A.name).bind fun lower =>
    (host.identity.conversion A.name A.name).bind fun upper => some (_ : KernelResult premises.data)).isSome
  rw [hc, Option.bind_some, Option.bind_some]
  rfl

def kernel : JRead host scope rawStart motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1)) :=
  ⟨bind, rfl, premises, rawStart, rfl, rawProof, proof_reads, Option.get _ native_call_present, (Option.some_get native_call_present).symm⟩

def computed : CoreRead host scope functionSource := CoreRead.codeJ start_reads kernel

/-- The native checker actually evaluates the written universe J. -/
theorem function_native :
    RawTerm.elaborate host scope functionSource = some (.core (.member computed.code computed.member)) :=
  computed.checked

def recovered : RecoveredProduct host scope functionSource :=
  ⟨computed, ofCodeJ start_reads kernel⟩

theorem recovered_native : recoverFromSource host scope functionSource = some recovered :=
  recoverFromSource_codeJ_replays host scope start_reads kernel

theorem missing_current_head : host.smallProduct scope.total computed.code = none := rfl

theorem retained_reflexive_substitution : recovered.2.substitution = bind.refl := by
  have fixed := kernel_reflexivity host.identity rawStart kernel.inferred premises.data premises.body premises.converted
    (show SignatureSurface.Binding.reflectReflexivity rawStart = some rawProof from rfl) kernel.kernelAt
  exact congrArg (fun args : Arguments bind => args.identity) fixed

theorem native_domain_aligned : external.reindex scope.parameters =
    recovered.2.product.domain.reindex recovered.2.substitution := by
  have selectedDomain : (productOfJ kernel).external = external :=
    Option.some.inj ((productOfJ kernel).externalRead.symm.trans rfl)
  have domainEq : recovered.2.product.domain = external.reindex (scope.underMotive bind).parameters :=
    congrArg (fun chosen : Fibrant.{1,0} base => chosen.reindex (scope.underMotive bind).parameters) selectedDomain
  have parameters : bind.refl.thenMap (scope.underMotive bind).parameters = scope.parameters :=
    Map.equal_of_apply_eq fun entry => bind.refl_over entry
  exact ((congrArg external.reindex parameters.symm).trans
    (external.reindex_compose (scope.underMotive bind).parameters bind.refl).symm).trans
    (by rw [domainEq, retained_reflexive_substitution]; rfl)

def selectedArgument : Argument (recovered.2.product.domain.reindex recovered.2.substitution) :=
  native_domain_aligned ▸ ExternalTheory.pullArgument scope.parameters (numeral base 4)

abbrev resultCode := recovered.2.resultCode selectedArgument
abbrev resultMember := recovered.2.resultMember selectedArgument

theorem residual_cut_reads :
    cutFromSource host scope functionSource 4 = some (.core (.member resultCode resultMember)) :=
  cutFromSource_recovered host scope recovered_native missing_current_head (numeral base 4) rfl native_domain_aligned


/-- The direct native checker executes the recovered cut without a current product-head entry. -/
theorem native_first_application_reads :
    RawTerm.elaborate host scope firstApplication = some (.core (.member resultCode resultMember)) :=
  elaborate_infinitary_apply_recovered host scope recovered_native missing_current_head (numeral base 4) rfl native_domain_aligned

abbrev nativeSite := scope.underMotive bind
abbrev nativeInnerSite := nativeSite.underExternal external

abbrev innerFormation : Host.ProductReading nativeInnerSite.total := ⟨innerProduct, .last⟩
abbrev outerFormation : Host.ProductReading nativeSite.total := ⟨product, .next innerProduct rfl .last⟩

theorem literal_inner : RawTerm.readProductFormation host nativeInnerSite innerSource = some innerFormation :=
  RawTerm.readProductFormation_replays host nativeInnerSite rfl terminal_body_reads

theorem literal_outer : RawTerm.readProductFormation host nativeSite motiveSource = some outerFormation := by
  have read := RawTerm.readProductFormation_replays host nativeSite
    (token := 7) (body := innerSource) (external := external) rfl body_reads
  have retained : Host.ProductTail.ofBody product (RawTerm.readProductFormation host nativeInnerSite innerSource) =
      .next innerProduct rfl .last :=
    (congrArg (Host.ProductTail.ofBody product) literal_inner).trans
      (Host.ProductTail.ofBody_replays product innerFormation rfl)
  exact read.trans (congrArg (fun tail => some (⟨product, tail⟩ : Host.ProductReading nativeSite.total)) retained)

abbrev outerHead : Host.ComputedProductHead scope :=
  ⟨nativeSite.total, product, kernel.result.arguments.identity⟩

abbrev initialProvenance : Host.ComputedProductProvenance scope :=
  ⟨outerHead, outerFormation.tail⟩

theorem premises_code : premises.code = product.form := Option.some.inj (premises.codeAt.symm.trans motive_reads)

private theorem exact_prepared :
    SignatureSurface.Binding.motive host.identity bind product.form rawMethod =
      some ⟨premises.data, premises.body, premises.converted⟩ := by
  have methodAt : premises.method = rawMethod := Option.some.inj (premises.methodAt.symm.trans rfl)
  rw [← premises_code, ← methodAt]
  exact premises.prepared

theorem initial_native_provenance :
    RawTerm.readComputedProductProvenance host scope functionSource = some initialProvenance := by
  unfold functionSource
  rw [RawTerm.readComputedProductProvenance]
  change (RawTerm.code host scope (.variable 1)).bind _ = _
  rw [start_reads]
  erw [Option.bind_some]
  exact host.readJProductWith_replays scope kernel.inferred
    (fun bound => RawTerm.readProductFormation host (scope.underMotive bound) motiveSource)
    outerFormation literal_outer _ _ _ rfl rfl proof_reads exact_prepared kernel.kernelAt

theorem exact_outer_code : outerHead.substitution.thenMap product.form.name = computed.code :=
  congrArg outerHead.substitution.thenMap ((congrArg Term.name premises_code).symm.trans premises.code_exact.symm)

theorem outer_substitution : outerHead.substitution = bind.refl := retained_reflexive_substitution

theorem naturals_reindex {X Y : Context} (change : Map Y X) : (naturals X).reindex change = naturals Y :=
  PresheafNat.fibrantNat.reindex_compose (terminalMap X) change

private theorem aligned_outer :
    external.reindex scope.parameters = product.domain.reindex outerHead.substitution :=
  (naturals_reindex scope.parameters).trans
    (((congrArg (fun (family : Fibrant.{1,0} nativeSite.total) => family.reindex outerHead.substitution)
      (naturals_reindex nativeSite.parameters)).trans (naturals_reindex outerHead.substitution)).symm)

def outerArgument : Argument (product.domain.reindex outerHead.substitution) :=
  aligned_outer ▸ ExternalTheory.pullArgument scope.parameters (numeral base 4)

abbrev firstCode := outerArgument.term.name.thenMap (product.reindex outerHead.substitution).body.name
def firstMember : MemberAt firstCode := product.headAlong outerHead.substitution exact_outer_code computed.member outerArgument
def firstValue : Value scope.total := .core (.member firstCode firstMember)

private theorem old_cut_missed {code : Map scope.total russellUniverse.{0}} (member : MemberAt code) (token : Nat) :
    host.smallApplyWithOrigin scope (.core (.member code member)) token = none := by
  apply (host.smallApplyWithOrigin_eq_none_iff scope (.core (.member code member)) token).mpr
  exact ⟨rfl, host.smallApplyAtOrigin_core scope (.member code member) token⟩

theorem native_first_cut :
    RawTerm.elaborate host scope firstApplication = some firstValue := by
  apply RawTerm.infinitary_apply_of_computed host scope function_native (old_cut_missed computed.member 4)
  have recoveredHead := congrArg (Option.map Host.ComputedProductProvenance.head) initial_native_provenance
  exact host.smallApplyComputed_replays scope computed.member
    (fun _ => RawTerm.readComputedProduct host scope functionSource) outerHead recoveredHead
    exact_outer_code (numeral base 4) rfl aligned_outer

abbrev innerHead : Host.ComputedProductHead scope :=
  ⟨nativeInnerSite.total, innerProduct, outerHead.bodySubstitution outerArgument⟩

theorem exact_inner_code : innerHead.substitution.thenMap innerProduct.form.name = firstCode :=
  outerHead.bodySubstitution_code outerArgument innerProduct rfl

theorem first_native_provenance :
    RawTerm.readComputedProductProvenance host scope firstApplication = some ⟨innerHead, .last⟩ := by
  have stepped := RawTerm.readComputedProductProvenance_of_apply host scope function_native
    initial_native_provenance native_first_cut
  have accepted := host.advanceProduct_replays scope outerHead innerProduct rfl .last
    (numeral base 4) rfl aligned_outer firstMember exact_inner_code
  exact stepped.trans accepted

private theorem aligned_inner :
    external.reindex scope.parameters = innerProduct.domain.reindex innerHead.substitution :=
  (naturals_reindex scope.parameters).trans
    (((congrArg (fun (family : Fibrant.{1,0} nativeInnerSite.total) => family.reindex innerHead.substitution)
      (naturals_reindex nativeInnerSite.parameters)).trans (naturals_reindex innerHead.substitution)).symm)

def innerArgument : Argument (innerProduct.domain.reindex innerHead.substitution) :=
  aligned_inner ▸ ExternalTheory.pullArgument scope.parameters (numeral base 6)

abbrev finalCode := innerArgument.term.name.thenMap (innerProduct.reindex innerHead.substitution).body.name
def finalMember : MemberAt finalCode :=
  innerProduct.headAlong innerHead.substitution exact_inner_code firstMember innerArgument

/-- Both applications use the precise retained literal tail, with no current product head. -/
theorem native_second_cut :
    RawTerm.elaborate host scope applicationSource = some (.core (.member finalCode finalMember)) := by
  apply RawTerm.infinitary_apply_of_computed host scope native_first_cut (old_cut_missed firstMember 6)
  have recoveredHead := congrArg (Option.map Host.ComputedProductProvenance.head) first_native_provenance
  exact host.smallApplyComputed_replays scope firstMember
    (fun _ => RawTerm.readComputedProduct host scope firstApplication) innerHead recoveredHead
    exact_inner_code (numeral base 6) rfl aligned_inner

/-- The second cut returns exactly the original universe code beneath the two external fields. -/
theorem native_last_code : finalCode = A.name := by
  let last := innerHead.bodySubstitution innerArgument
  have first := innerHead.bodySubstitution_over innerArgument
  have next := outerHead.bodySubstitution_over outerArgument
  change ((last.thenMap innerProduct.domain.family.projection).thenMap product.domain.family.projection).thenMap
    (bind.forget.thenMap A.name) = A.name
  erw [first, next, outer_substitution]
  exact Map.equal_of_apply_eq (fun point => congrArg A.name.apply (bind.refl_over point))
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
