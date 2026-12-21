import CubicalSignatureNativeCheckedProductMotive
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample
import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedDependentProductJ

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder CodeIdentity)
open SignatureSurface (Term SectionAt MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (base naturals numeral terminalMap abstract_product shiftTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead codeJ_replay)
open SignatureBasedJReplay (KernelResult kernelCheck)
open SignatureKaposiKovacsNativeProductResidual (Formation formation_of_checked)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

def startCode : Term base russellUniverse.{0} := Term.named (naturals base).classify
abbrev binder := Binder.codes startCode.name

def state (method : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap base, [method, .core (.code startCode)]⟩

private abbrev prototype := state (.core (.code startCode))
abbrev opened := prototype.underMotive binder
abbrev external := naturals base
abbrev externalScope := opened.underExternal external

def firstIndex : Map externalScope.base PresheafNat.naturals :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

/-- The type of the second external argument genuinely depends on the
    first numeral. At numeral `n` it has the fibre `Fin (n + 1)`. -/
def second : Fibrant.{1,0} externalScope.base :=
  (PresheafNat.discreteMotive fun n => Fin (n + 1)).reindex firstIndex

theorem second_fibre {d : Nat} (argument : externalScope.base.At d) : second.family.fibre argument = Fin (firstIndex.apply argument + 1) :=
  rfl

def host : Host.{0} := by
  classical
  exact {
    external := ⟨fun X token =>
      if token = 7 then some (naturals X) else
        if token = 8 then
          if named : externalScope.base = X then some (named ▸ second) else none
        else none, fun _ _ => none⟩
    identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
    smallProduct := fun _ _ => none }

theorem second_reads : host.external.type externalScope.base 8 = some second := by
  classical
  change (if named : externalScope.base = externalScope.base then some (named ▸ second) else none) = _
  exact dite_eq_left rfl

abbrev twice := externalScope.underExternal second

def openedEndpoint : Term opened.total russellUniverse.{0} :=
  Term.named ((SignatureLexical.boundCodeLine startCode.name).endpoint true)

/-- Under both external binders the codomain is still the actual
    opened endpoint code, with each original lexical projection. -/
def leaf : Term twice.total russellUniverse.{0} :=
  shiftTerm (sourceDomain externalScope second).family.projection
    (shiftTerm (sourceDomain opened external).family.projection openedEndpoint)

def inner : Product externalScope.total := smallProduct (scope := externalScope) (domain := second) leaf

def product : Product opened.total := smallProduct (scope := opened) (domain := external) inner.form

private abbrev openedInner := inner.reindex ((product.domain.family.reindexFamilyMap binder.refl).value)
private abbrev openedProduct := product.reindex binder.refl

private theorem endpoint_refl : binder.refl.thenMap openedEndpoint.name = startCode.name :=
  Map.equal_of_apply_eq fun parameter => congrArg (fun (value : binder.pointed.total.At _) => value.2)
    (binder.refl_endpoint parameter)

abbrev reflexiveParameter : Map openedInner.domain.family.total base :=
  openedInner.domain.family.projection.thenMap openedProduct.domain.family.projection

theorem leaf_at_reflexivity : openedInner.body.name = reflexiveParameter.thenMap startCode.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := product.domain.family.reindexFamilyMap binder.refl
  let second := inner.domain.family.reindexFamilyMap first.value
  let lower := openedInner.domain.family.projection.apply point
  have stepOne := second.over point
  have stepTwo := first.over lower
  exact (congrArg (fun item => openedEndpoint.name.apply (product.domain.family.projection.apply item)) stepOne).trans
    ((congrArg openedEndpoint.name.apply stepTwo).trans
      (congrArg (fun map => map.apply (reflexiveParameter.apply point)) endpoint_refl))

private theorem opened_leaf_name :
    openedInner.body.name = (naturals openedInner.domain.family.total).classify :=
  leaf_at_reflexivity.trans ((classify_change (naturals base) reflexiveParameter).symm.trans
    (congrArg Fibrant.classify (PresheafNat.fibrantNat.reindex_compose (terminalMap base) reflexiveParameter)))

private def zeroLeaf : MemberAt openedInner.body.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals openedInner.domain.family.total)).symm.trans
    (congrArg Russell.decodeFibrant opened_leaf_name.symm)))
      (show SectionAt (naturals openedInner.domain.family.total) from
        ⟨(numeral openedInner.domain.family.total 0).term, fun _ => rfl⟩)

def method : MemberAt (binder.refl.thenMap product.form.name) :=
  let bodyName : openedInner.form.name = openedProduct.body.name :=
    inner.form_reindex (product.domain.family.reindexFamilyMap binder.refl).value
  let body : MemberAt openedProduct.body.name := bodyName ▸ abstract_product openedInner zeroLeaf
  product.form_reindex binder.refl ▸ abstract_product openedProduct body

abbrev scope := state (.core (.member (binder.refl.thenMap product.form.name) method))

def innerSource : RawTerm := .infinitaryProduct 8 (.variable 1)

def motiveSource : RawTerm := .infinitaryProduct 7 innerSource

def written : RawTerm := .codeJ (.variable 1) motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1))

theorem leaf_reads :
    RawTerm.code host (((scope.underMotive binder).underExternal external).underExternal second)
      (.variable 1) = some leaf := rfl

theorem inner_reads : RawTerm.code host ((scope.underMotive binder).underExternal external)
    innerSource = some inner.form :=
  SignatureKaposiKovacsScopedVariableReplay.code_iff_erase.mpr
    (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.infinitary_product_iff host _ _ _ _).mpr
      ⟨second, second_reads, leaf, leaf_reads, rfl⟩, rfl⟩)

theorem motive_reads : RawTerm.code host (scope.underMotive binder) motiveSource = some product.form :=
  SignatureKaposiKovacsScopedVariableReplay.code_iff_erase.mpr
    (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.infinitary_product_iff host _ _ _ _).mpr
      ⟨external, rfl, inner.form, inner_reads, rfl⟩, rfl⟩)

private abbrev start : Synthesized base := .code startCode
private abbrev rawMethod : Synthesized base := .member (binder.refl.thenMap product.form.name) method

theorem premises_present : Nonempty (BasedRead host scope binder motiveSource (.variable 0)) := by
  obtain ⟨⟨data, body, converted⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder product.form rawMethod).mpr rfl
  exact ⟨⟨product.form, motive_reads, rawMethod, rfl, data, body, converted, prepared⟩⟩

def premises := Classical.choice premises_present

private def reflexive : Synthesized base :=
  .codePath (CodeIdentity.reflexive startCode.name) ⟨Term.named (CodeIdentity.refl startCode.name), fun _ => rfl⟩

private theorem reflective :
    (RawTerm.elaborate host scope (.codeRefl (.variable 1))).bind Value.eraseCore = some reflexive := rfl

private theorem kernel_present :
    (kernelCheck host.identity start rfl premises.data premises.body premises.converted start reflexive).isSome :=
  (SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity start rfl premises.data premises.body
    premises.converted start reflexive).mpr ⟨rfl, rfl⟩

def call : JRead host scope start motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1)) :=
  ⟨binder, rfl, premises, start, rfl, reflexive, reflective, Option.get _ kernel_present,
    (Option.some_get kernel_present).symm⟩

theorem reads : RawTerm.elaborate host scope written = some (.core call.result.output) :=
  codeJ_replay (show RawTerm.code host scope (.variable 1) = some startCode from rfl) call

private theorem formation_unique {site : Scope.{0}} {token : Nat} {source : RawTerm}
    {code : Term site.total russellUniverse.{0}}
    (left right : Formation host site token source code) : left = right := by
  rcases left with ⟨leftDomain, leftRead, leftBody, leftBodyRead, leftExact⟩
  rcases right with ⟨rightDomain, rightRead, rightBody, rightBodyRead, rightExact⟩
  have domains := Option.some.inj (leftRead.symm.trans rightRead)
  subst rightDomain
  have members := Option.some.inj (leftBodyRead.symm.trans rightBodyRead)
  subst rightBody
  rfl

def outerFormation : Formation host (scope.underMotive binder) 7 innerSource call.premises.code :=
  ⟨external, rfl, inner.form, inner_reads, Option.some.inj (motive_reads.symm.trans call.premises.codeAt)⟩

theorem actual_formation : SignatureNativeCheckedProductMotive.formation call.premises = outerFormation :=
  formation_unique _ _

/-- Read the nested small product from the actual selected outer body,
    with its inner domain still over the preceding external input. -/
def selectedInner : Formation host ((scope.underMotive binder).underExternal outerFormation.external)
    8 (.variable 1) outerFormation.body :=
  Classical.choose (formation_of_checked host _ 8 (.variable 1) outerFormation.bodyRead)

theorem selected_inner : selectedInner.external = second :=
  Option.some.inj (selectedInner.externalRead.symm.trans second_reads)

theorem selected_inner_fibre {d : Nat} (parameter : externalScope.base.At d) :
    selectedInner.external.family.fibre parameter = Fin (firstIndex.apply parameter + 1) := by
  have reads := congrArg (fun (external : Fibrant.{1,0} externalScope.base) => external.family.fibre parameter) selected_inner
  exact reads.trans (second_fibre parameter)

open SignatureNativeCheckedProductMotive (ordinary filler outputName)

theorem whole_result {d : Nat} (parameter : base.At d) :
    (ordinary call.premises).family.total.restrict (filler call.premises (call.result.arguments.identity.apply parameter))
      (CubeSub.close true) = (outputName call).apply parameter :=
  SignatureNativeCheckedProductMotive.outputName_filler call parameter

end
end NatCubical.Glue.Sections.SignatureNativeCheckedDependentProductJ
