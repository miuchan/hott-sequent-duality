import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedSecondCut
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeOuterJ
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
open SignatureKaposiKovacsDisplayedScopedEvaluation
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (A)
open DisplayedCuts

noncomputable section

private abbrev actualResidual := actualOuterProduct.residual

private theorem native_exact : actualResidual.native = actualOuterHead.substitution :=
  actual_outer_native_substitution.trans outer_native_substitution.symm

private theorem outer_checked :
    RawTerm.elaborate host scope functionSource = some (.core (.member outerResult.ordinaryCode outerResult.ordinaryMember)) :=
  actualOuterCall.core.checked

abbrev firstSelected := firstDisplayed actualResidual native_exact outer_checked
abbrev secondSelected := secondDisplayed actualReader actualResidual native_exact outer_checked

private theorem first_computed (depth : Nat) :
    actualReader.readComputedApplication (fun opened source => evaluateRecovered (depth+1+1) opened source)
      outerResult 4 = some firstSelected :=
  (actualReader.readComputedApplication_of_product _ outerResult 4 (actual_outer_product_recovered depth)).trans
    (first_displayed_reads actualResidual native_exact outer_checked)

private theorem first_inherited_declines : actualReader.readInfinitaryApplication outerResult 4 = none := rfl
private theorem second_inherited_declines : actualReader.readInfinitaryApplication firstSelected 6 = none := rfl

private abbrev firstRecoveryDepth := sizeOf functionSource - 2

theorem first_scoped (depth : Nat) :
    readMember (depth+1+1+1+1) actualReader firstApplication = some firstSelected :=
  readMember_infinitaryApply_computed actualReader (depth+1+1+1+1) (actual_outer_read depth)
    first_inherited_declines rfl rfl (first_computed firstRecoveryDepth)

theorem first_recovered (depth : Nat) :
    evaluateRecovered (depth+1+1+1+1) actualReader firstApplication = some (.member firstSelected) :=
  evaluateRecovered_infinitaryApply_computed actualReader (depth+1+1+1)
    (congrArg (fun result => result.bind Readback.asMember) (actual_outer_recovered depth))
    first_inherited_declines rfl rfl (first_computed (depth+1))

private theorem ordinary_inner_declines (depth : Nat) :
    actualReader.readComputedApplication (fun opened source => evaluateRecovered (depth+1+1+1+1) opened source)
      firstSelected 6 = none := by
  let read : ScopeReader host := fun opened source => evaluateRecovered (depth+1+1+1+1) opened source
  have parentRead := congrArg (fun result => result.bind Readback.asMember) (actual_outer_recovered depth)
  have looked := actualReader.readComputedApplyProduct_replays read firstSelected parentRead
    (actual_outer_product_recovered (depth+1+1))
  change actualReader.readComputedApplication read firstSelected 6 = _
  let select (result : Option (ComputedProduct firstSelected)) :=
    result.bind fun product => product.residual.selection.readApplication 6
  exact (congrArg select looked).trans rfl

private theorem revealed_inner (depth budget : Nat) :
    actualReader.readComputedThrough (fun opened source => evaluateRecovered (depth+1+1+1+1) opened source)
      (revealProductCode (fun opened source => evaluateRecovered (depth+1+1+1+1) opened source) (budget+1))
      firstApplication firstSelected = some (innerComputedProduct actualReader actualResidual native_exact outer_checked) := by
  let read : ScopeReader host := fun opened source => evaluateRecovered (depth+1+1+1+1) opened source
  let reveal : CodeProductReader host := @revealProductCode host read (budget+1)
  have parentRead := congrArg (fun result => result.bind Readback.asMember) (actual_outer_recovered depth)
  have starts : actualReader.readComputedThrough read reveal functionSource outerResult = some actualOuterProduct :=
    (actualReader.readComputedThrough_memberJ read reveal outerResult).trans (actual_outer_product_recovered (depth+1+1))
  have body := actual_producer_reveals_product actualReader rfl rfl (depth+1+1) budget
  have selected := actualReader.readComputedThrough_apply_ofRevealed read reveal firstSelected parentRead starts rfl body
  exact selected.trans (advance_to_inner_reads actualReader actualResidual native_exact outer_checked)

private abbrev revealBudget := sizeOf firstApplication - 1

private theorem second_computed (depth : Nat) :
    actualReader.readRevealedApplication (fun opened source => evaluateRecovered (depth+1+1+1+1) opened source)
      firstSelected 6 = some secondSelected :=
  (actualReader.readRevealedApplication_of_product _ firstSelected 6 (revealed_inner depth revealBudget)).trans
    (second_displayed_reads actualReader actualResidual native_exact outer_checked)

private abbrev secondRecoveryDepth := sizeOf firstApplication - 4

/-- Both applications execute in the ordinary scoped evaluator. The
    second cut uses a product recovered from the actual positive operand. -/
theorem second_scoped (depth : Nat) :
    readMember (depth+1+1+1+1) actualReader applicationSource = some secondSelected :=
  readMember_infinitaryApply_revealed actualReader (depth+1+1+1+1) (first_scoped depth)
    second_inherited_declines rfl rfl (ordinary_inner_declines secondRecoveryDepth) (second_computed secondRecoveryDepth)

/-- The recovered evaluator also follows both actual cuts and selects
    the same full displayed member. -/
theorem second_recovered (depth : Nat) :
    evaluateRecovered (depth+1+1+1+1+1) actualReader applicationSource = some (.member secondSelected) :=
  evaluateRecovered_infinitaryApply_revealed actualReader (depth+1+1+1+1)
    (congrArg (fun result => result.bind Readback.asMember) (first_recovered (depth+1)))
    second_inherited_declines rfl rfl (ordinary_inner_declines depth) (second_computed depth)

theorem second_selected_native_code : secondSelected.ordinaryCode = A.name :=
  second_displayed_code actualReader actualResidual native_exact outer_checked

theorem second_selected_native_value : secondSelected.lexical = .core (.member finalCode finalMember) :=
  Option.some.inj (secondSelected.checked.symm.trans second_cut_reads)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
