import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeOuter

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base A naturals numeral naturals_reindex)

noncomputable section

private theorem first_fits :
    (units base).reindex scope.parameters = actualOuterHead.product.domain.reindex actualOuterHead.substitution :=
  (units_reindex scope.parameters).trans
    (((congrArg (fun (F : Fibrant.{1,0} outerScope.total) => F.reindex actualOuterHead.substitution)
       (units_reindex outerScope.parameters)).trans (units_reindex actualOuterHead.substitution)).symm)

def firstArgument : Argument (actualOuterHead.product.domain.reindex actualOuterHead.substitution) :=
  first_fits ▸ ExternalTheory.pullArgument scope.parameters (singleton base)

abbrev firstCode := firstArgument.term.name.thenMap (actualOuterHead.product.reindex actualOuterHead.substitution).body.name
def firstMember : MemberAt firstCode :=
  actualOuterHead.product.headAlong actualOuterHead.substitution outer_code_exact outerComputed.member firstArgument

def firstValue : Value scope.total := .core (.member firstCode firstMember)

private theorem no_old_head {code : Map scope.total russellUniverse.{0}} (member : MemberAt code) (token : Nat) :
    host.smallApplyWithOrigin scope (.core (.member code member)) token = none := by
  refine (host.smallApplyWithOrigin_eq_none_iff scope (.core (.member code member)) token).mpr
    ⟨?_, host.smallApplyAtOrigin_core scope (.member code member) token⟩
  unfold Host.smallApply
  cases host.external.term scope.base token with
  | none => rfl
  | some selected => cases selected; rfl

/-- The first accepted cut returns a function in the actual computed codomain. -/
theorem first_cut_reads :
    RawTerm.elaborate host scope firstApplication = some firstValue := by
  apply RawTerm.infinitary_apply_of_computed host scope outer_function_reads (no_old_head outerComputed.member 4)
  have head := congrArg (Option.map Host.ComputedProductProvenance.head) outer_origin_reads
  exact host.smallApplyComputed_replays scope outerComputed.member
    (fun _ => RawTerm.readComputedProduct host scope functionSource) actualOuterHead head
    outer_code_exact (singleton base) rfl first_fits

abbrev actualOperandChange := (operandJ chosenMethod producerAtBase).result.arguments.identity

abbrev actualInnerHead : Host.ComputedProductHead scope :=
  ⟨operandScope.total, operandProduct,
    (actualOuterHead.bodySubstitution firstArgument).thenMap actualOperandChange⟩

theorem first_inherited_code : actualInnerHead.substitution.thenMap operandProduct.form.name = firstCode :=
  actualOuterHead.bodySubstitution_transported_code firstArgument operandProduct actualOperandChange
    (computed_origin_name chosenMethod)

theorem first_native_provenance :
    RawTerm.readComputedProductProvenance host scope firstApplication = some ⟨actualInnerHead, .last⟩ := by
  have accepted := RawTerm.readComputedProductProvenance_of_apply host scope outer_function_reads
    outer_origin_reads first_cut_reads
  exact accepted.trans
    (host.advanceProduct_transported_replays scope actualOuterHead operandProduct actualOperandChange
      (computed_origin_name chosenMethod) .last (singleton base) rfl first_fits firstMember first_inherited_code)

private theorem second_fits :
    (naturals base).reindex scope.parameters = operandProduct.domain.reindex actualInnerHead.substitution :=
  (naturals_reindex scope.parameters).trans
    (((congrArg (fun (F : Fibrant.{1,0} operandScope.total) => F.reindex actualInnerHead.substitution)
      (naturals_reindex operandScope.parameters)).trans (naturals_reindex actualInnerHead.substitution)).symm)

def secondArgument : Argument (operandProduct.domain.reindex actualInnerHead.substitution) :=
  second_fits ▸ ExternalTheory.pullArgument scope.parameters (numeral base 6)

abbrev finalCode := secondArgument.term.name.thenMap (operandProduct.reindex actualInnerHead.substitution).body.name
def finalMember : MemberAt finalCode :=
  operandProduct.headAlong actualInnerHead.substitution first_inherited_code firstMember secondArgument

/-- The original product reached through a computed code executes the actual second cut. -/
theorem second_cut_reads :
    RawTerm.elaborate host scope applicationSource = some (.core (.member finalCode finalMember)) := by
  apply RawTerm.infinitary_apply_of_computed host scope first_cut_reads (no_old_head firstMember 6)
  have head := congrArg (Option.map Host.ComputedProductProvenance.head) first_native_provenance
  exact host.smallApplyComputed_replays scope firstMember
    (fun _ => RawTerm.readComputedProduct host scope firstApplication) actualInnerHead head
    first_inherited_code (numeral base 6) rfl second_fits

/-- The two cuts return the actual inherited code of the original operand motive. -/
theorem final_native_code : finalCode = A.name := by
  have last := actualInnerHead.bodySubstitution_over secondArgument
  have before := actualOuterHead.bodySubstitution_over firstArgument
  have operandReflects : actualOperandChange.thenMap operandBinder.forget = Map.identityMap bodyScope.total :=
    (congrArg (fun (map : Map bodyScope.total operandScope.total) => map.thenMap operandBinder.forget)
      (operand_native_substitution chosenMethod producerAtBase)).trans
      (Map.equal_of_apply_eq operandBinder.refl_over)
  have innerUsesOuter : actualInnerHead.substitution.thenMap operandBinder.forget =
      actualOuterHead.bodySubstitution firstArgument :=
    congrArg (actualOuterHead.bodySubstitution firstArgument).thenMap operandReflects
  have outerReflects : actualOuterHead.substitution.thenMap outerBinder.forget = Map.identityMap base := by
    change outerJ.result.arguments.identity.thenMap outerBinder.forget = _
    rw [outer_native_substitution]
    exact Map.equal_of_apply_eq outerBinder.refl_over
  calc
    _ =
        (((actualInnerHead.bodySubstitution secondArgument).thenMap operandProduct.domain.family.projection).thenMap
          operandBinder.forget).thenMap (forgetBody.thenMap A.name) := rfl
    _ = (actualInnerHead.substitution.thenMap operandBinder.forget).thenMap (forgetBody.thenMap A.name) :=
      congrArg (fun (map : Map scope.total operandScope.total) =>
        (map.thenMap operandBinder.forget).thenMap (forgetBody.thenMap A.name)) last
    _ = (actualOuterHead.bodySubstitution firstArgument).thenMap (forgetBody.thenMap A.name) :=
      congrArg (fun (map : Map scope.total bodyScope.total) => map.thenMap (forgetBody.thenMap A.name)) innerUsesOuter
    _ = (actualOuterHead.substitution.thenMap outerBinder.forget).thenMap A.name :=
      congrArg (fun (map : Map scope.total outerScope.total) =>
        (map.thenMap outerBinder.forget).thenMap A.name) before
    _ = _ := congrArg (fun map => map.thenMap A.name) outerReflects

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
