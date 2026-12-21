import CubicalSignatureNativeComputedProductMotives
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample
import CubicalSignatureNativePrefixCodeLineEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativePositiveProductMotiveExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder MemberIdentity)
open SignatureSurface (Term SectionAt MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at weakenTerm)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead memberJ_replay)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (naturals numeral terminalMap abstract_product)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureBasedJReplay (kernelCheck)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

/-- The original point varies with a genuine generalized Nat parameter. -/
def base : Context.{0} where
  At _ := ULift Nat
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

def startCode : Term base russellUniverse.{0} := Term.named (naturals base).classify

abbrev decoded := Russell.decodeFibrant startCode.name

private def parameterPoint : SectionAt (naturals base) :=
  ⟨Term.named ⟨fun n => ⟨n, n.down⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def point : MemberAt startCode.name :=
  cast (congrArg SectionAt (Russell.decodeFibrant_classify (naturals base)).symm) parameterPoint

abbrev binder := Binder.members startCode.name point.term.name point.atParameter

def index : Map decoded.family.total PresheafNat.naturals :=
  (readSame (Russell.decodeFibrant_classify (naturals base)).symm).thenMap
    ⟨fun value => value.2, fun _ _ => rfl⟩

def familyAtArgument : Fibrant.{1,0} decoded.family.total :=
  (PresheafNat.discreteMotive fun n => Fin (n + 1)).reindex index

def producerProduct : Product decoded.family.total :=
  ⟨familyAtArgument, Term.named (naturals familyAtArgument.family.total).classify⟩

abbrev producerType : TypeForm base := .inductiveProduct startCode .universeType

/-- The positive producer is an ordinary dependent section of
    `(y : Nat) → U`. It returns the small product indexed by its own
    input rather than a constant universe code. -/
def returnCode : Map decoded.family.total (Formed.universeFamily decoded.family.total).family.total where
  apply item := ⟨item, producerProduct.form.name.apply item⟩
  natural item sub := Sigma.ext rfl (heq_of_eq (producerProduct.form.name.natural item sub))

def producer : Term base producerType.formed.total :=
  Term.named (DependentProduct.abstract (b := (Formed.universeFamily decoded.family.total).family.projection)
    returnCode (fun _ => rfl))

def sourceScope (supplied : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap _,
    [supplied, .bound (TypeAt.here producerType) producer (fun _ => rfl), .core (.code startCode),
      .core (.member startCode.name point)]⟩

private abbrev prototype := sourceScope (.core (.code startCode))
private abbrev opened := prototype.underMotive binder
private abbrev weakened := weakenTerm binder.forget producer
private theorem weakened_at : Over producerType.formed.projection binder.forget weakened := fun _ => rfl

def selectedEndpoint : MemberAt (binder.forget.thenMap startCode.name) :=
  SignatureLexical.member binder.forget startCode.name binder.endpoint binder.endpoint_over

abbrev argument := decodedArgument binder.forget startCode selectedEndpoint

theorem argument_reads : argument.name = binder.endpoint :=
  Map.equal_of_apply_eq fun point =>
    SignatureLexical.member_reads binder.forget startCode.name binder.endpoint binder.endpoint_over point

abbrev argument_at : Over decoded.family.projection binder.forget argument :=
  fun point => decodedArgument_at binder.forget startCode selectedEndpoint point

def canonicalProduct : Product opened.total := producerProduct.reindex argument.name

def motiveSource : RawTerm := .positiveApply (.variable 3) (.variable 1)

def value := Value.applyAt binder.forget .universeType weakened weakened_at argument argument_at

def computedCode : Term opened.total russellUniverse.{0} :=
  (SignatureLargeApplication.apply binder.forget (Formed.typeUniverse decoded.family.total)
    weakened weakened_at argument argument_at).follow ⟨fun result => result.2, fun _ _ => rfl⟩

/-- The root positive cut selects the product built at the actual
    member argument by the previously checked positive producer. -/
theorem computed_name : computedCode.name = canonicalProduct.form.name :=
  (Map.equal_of_apply_eq fun _ => rfl : computedCode.name = argument.name.thenMap producerProduct.form.name).trans
    (producerProduct.form_reindex argument.name).symm

theorem selected_fibre {d : Nat} (probe : opened.total.At d) :
    canonicalProduct.domain.family.fibre probe = Fin (index.apply (binder.endpoint.apply probe) + 1) := by
  change Fin (index.apply (argument.name.apply probe) + 1) = _
  exact congrArg (fun (map : Map opened.total decoded.family.total) => Fin (index.apply (map.apply probe) + 1))
    argument_reads


private theorem index_point {d : Nat} (parameter : base.At d) :
    index.apply (point.term.name.apply parameter) = parameter.down := by
  have read {first next : Fibrant.{1,0} base} (same : first = next)
      (term : SectionAt first) :
      (readSame same).apply ((cast (congrArg SectionAt same) term).term.name.apply parameter) =
        term.term.name.apply parameter := by
    cases same
    rfl
  exact congrArg (fun (value : (naturals base).family.total.At d) => value.2)
    (read (Russell.decodeFibrant_classify (naturals base)).symm parameterPoint)

theorem fibre_at_reflexivity {d : Nat} (parameter : base.At d) :
    canonicalProduct.domain.family.fibre (binder.refl.apply parameter) = Fin (parameter.down + 1) :=
  (selected_fibre (binder.refl.apply parameter)).trans
    (congrArg (fun value => Fin (value + 1))
      ((congrArg index.apply (binder.refl_endpoint parameter)).trans (index_point parameter)))

/-- The actual opened motive exposes different arities at two genuine
    exterior parameters, witnessed in its own checked fibre. -/
theorem distinct_fibres :
    canonicalProduct.domain.family.fibre (binder.refl.apply (d := 0) ⟨0⟩) ≠
      canonicalProduct.domain.family.fibre (binder.refl.apply (d := 0) ⟨1⟩) := by
  intro same
  have finite : Fin 1 = Fin 2 := (fibre_at_reflexivity (d := 0) ⟨0⟩).symm.trans
    (same.trans (fibre_at_reflexivity (d := 0) ⟨1⟩))
  have one : Subsingleton (Fin 1) := ⟨fun a b => Fin.ext (by
    have left := a.isLt
    have right := b.isLt
    omega)⟩
  have two : Subsingleton (Fin 2) := finite ▸ one
  have unequal := two.allEq (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩
  exact Nat.zero_ne_one (congrArg Fin.val unequal)

theorem computed_reads (supplied : Value base) :
    RawTerm.code host ((sourceScope supplied).underMotive binder) motiveSource = some computedCode := by
  have selection : host.identity.member selectedEndpoint = some selectedEndpoint :=
    (host.identity.member_eq_some selectedEndpoint selectedEndpoint).mpr ⟨rfl, rfl⟩
  have cut := (Value.positiveApply_product_iff host.identity binder.forget startCode .universeType
    weakened weakened_at (.core (.member (binder.forget.thenMap startCode.name) selectedEndpoint)) value).mpr
      ⟨binder.forget.thenMap startCode.name, selectedEndpoint, selectedEndpoint, rfl, selection, rfl⟩
  have source := (RawTerm.positive_apply_iff host ((sourceScope supplied).underMotive binder)
      (.variable 3) (.variable 1) value).mpr
      ⟨.bound ⟨base, producerType, binder.forget⟩ weakened weakened_at,
        .core (.member _ selectedEndpoint), rfl, rfl, cut⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, source, rfl⟩

private theorem method_body_name :
    canonicalProduct.body.name = (naturals canonicalProduct.domain.family.total).classify :=
  (classify_change (naturals familyAtArgument.family.total) (familyAtArgument.family.reindexFamilyMap argument.name).value).symm.trans
    (congrArg Fibrant.classify (PresheafNat.fibrantNat.reindex_compose
      (terminalMap familyAtArgument.family.total) (familyAtArgument.family.reindexFamilyMap argument.name).value))

private def zeroBody : MemberAt canonicalProduct.body.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals canonicalProduct.domain.family.total)).symm.trans
    (congrArg Russell.decodeFibrant method_body_name.symm)))
      (show SectionAt (naturals canonicalProduct.domain.family.total) from
        ⟨(numeral canonicalProduct.domain.family.total 0).term, fun _ => rfl⟩)

private abbrev openedMethod := abstract_product canonicalProduct zeroBody

def method : MemberAt (binder.refl.thenMap canonicalProduct.form.name) :=
  SignatureLexical.member binder.refl canonicalProduct.form.name
    (binder.refl.thenMap openedMethod.term.name) (fun item => openedMethod.atParameter (binder.refl.apply item))

abbrev supplied : Value base := .core (.member (binder.refl.thenMap canonicalProduct.form.name) method)
abbrev scope := sourceScope supplied

def written : RawTerm := .memberJ (.variable 2) (.variable 3) motiveSource (.variable 0) (.variable 3)
  (.memberRefl (.variable 2) (.variable 3))

private abbrev rawStart : Synthesized base := .member startCode.name point
private abbrev rawMethod : Synthesized base := .member (binder.refl.thenMap canonicalProduct.form.name) method

private theorem method_exists : Nonempty (BasedRead host scope binder motiveSource (.variable 0)) := by
  have compatible : SignatureSurface.Binding.MethodPremise host.identity binder computedCode rawMethod :=
    congrArg binder.refl.thenMap computed_name.symm
  obtain ⟨⟨data, body, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder computedCode rawMethod).mpr compatible
  exact ⟨⟨computedCode, computed_reads supplied, rawMethod, rfl, data, body, converted, prepared⟩⟩

def premises := Classical.choice method_exists

private abbrev identity := MemberIdentity.reflexive startCode.name point.term.name point.atParameter
private abbrev reflexiveCode := identity.code
private def reflected : Synthesized base :=
  .member reflexiveCode (cast (congrArg SectionAt identity.code_decodes.symm)
    (show SectionAt identity.family from
      ⟨Term.named (MemberIdentity.refl startCode.name point.term.name point.atParameter), fun _ => rfl⟩))

private theorem point_reads :
    (RawTerm.elaborate host scope (.variable 3)).bind (host.atMember startCode) = some point :=
  (host.identity.member_eq_some point point).mpr ⟨rfl, rfl⟩

private theorem reflected_reads :
    (RawTerm.elaborate host scope (.memberRefl (.variable 2) (.variable 3))).bind Value.eraseCore = some reflected := by
  rw [RawTerm.elaborate]
  change (((some startCode).bind fun domain => ((RawTerm.elaborate host scope (.variable 3)).bind (host.atMember domain)).bind
    fun member => (SignatureSurface.Binding.reflectReflexivity (.member domain.name member)).map Value.core).bind Value.eraseCore) = _
  simp only [Option.bind_some, point_reads]
  rfl

private theorem kernel_present : (kernelCheck host.identity rawStart rfl premises.data premises.body
    premises.converted rawStart reflected).isSome :=
  (SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity rawStart rfl premises.data premises.body
    premises.converted rawStart reflected).mpr ⟨rfl, rfl⟩

def call : JRead host scope rawStart motiveSource (.variable 0) (.variable 3) (.memberRefl (.variable 2) (.variable 3)) :=
  ⟨binder, rfl, premises, rawStart, rfl, reflected, reflected_reads, Option.get _ kernel_present,
    (Option.some_get kernel_present).symm⟩

theorem reads : RawTerm.elaborate host scope written = some (.core call.result.output) :=
  memberJ_replay (show RawTerm.code host scope (.variable 2) = some startCode from rfl) point_reads call

open SignatureNativeComputedProductMotives (Selected ordinary encode coded outputName)

def selected : Selected call.premises where
  product := canonicalProduct
  code_exact := (congrArg Term.name
    (Option.some.inj (call.premises.codeAt.symm.trans (computed_reads supplied)))).trans computed_name

theorem original_emitted_name :
    (selected.product.reindex call.result.arguments.identity).form.name =
      call.premises.data.atArguments call.result.arguments.identity :=
  SignatureNativeComputedProductMotives.emitted_code selected call.result

theorem whole_result {d : Nat} (probe : base.At d) :
    (ordinary selected).family.total.restrict
      ((encode selected).value.apply ((coded call.premises).motive.filler (call.result.arguments.identity.apply probe)))
      (CubeSub.close true) = (outputName selected call.result).apply probe :=
  SignatureNativeComputedProductMotives.filler_top selected call.result probe

end
end NatCubical.Glue.Sections.SignatureNativePositiveProductMotiveExample
