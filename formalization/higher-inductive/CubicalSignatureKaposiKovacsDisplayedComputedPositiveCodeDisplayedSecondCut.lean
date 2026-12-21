import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedTransport

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.DisplayedCuts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawTerm Host ExternalTheory)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal (smallProduct sourceArgument)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
open SignatureKaposiKovacsDisplayedScopedEvaluation
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (base A naturals numeral naturals_reindex sigma_payload argument_cast_payload)

noncomputable section

variable (reader : Reader host outerErase)
  {selected : Reading host outerErase functionSource} (keep : CoreProductResidual selected outerOrigin)
  (native : keep.native = actualOuterHead.substitution)
  (checked : RawTerm.elaborate host scope functionSource =
    some (.core (.member selected.ordinaryCode selected.ordinaryMember)))

private theorem argument_sites_same {X Y B : Context.{0}}
    (left next : Product X) (leftChange nextChange : Map Y X)
    (same : left = next) (sameChange : leftChange = nextChange)
    (parameters : Map Y B) {family : Fibrant.{1,0} B} (value : Argument family)
    (fitsLeft : family.reindex parameters = left.domain.reindex leftChange)
    (fitsNext : family.reindex parameters = next.domain.reindex nextChange) :
    HEq (left.originalArgument leftChange (fitsLeft ▸ ExternalTheory.pullArgument parameters value))
      (next.originalArgument nextChange (fitsNext ▸ ExternalTheory.pullArgument parameters value)) := by
  cases same
  cases sameChange
  rfl

private theorem accepts_current_unit :
    (units base).reindex scope.parameters = actualOuterHead.product.domain.reindex actualOuterHead.substitution :=
  (units_reindex scope.parameters).trans
    (((congrArg (fun (F : Fibrant.{1,0} outerScope.total) => F.reindex actualOuterHead.substitution)
       (units_reindex outerScope.parameters)).trans (units_reindex actualOuterHead.substitution)).symm)

private theorem body_site_exact (native : keep.native = actualOuterHead.substitution) :
    RetainedCut.bodySite keep unitArgument (outer_fits keep) = actualOuterHead.bodySubstitution firstArgument :=
  eq_of_heq (argument_sites_same (RetainedCut.original (origin := outerOrigin)) actualOuterHead.product
    keep.native actualOuterHead.substitution outer_product_exact native scope.parameters unitArgument (outer_fits keep)
    accepts_current_unit)

private theorem operand_native_chart :
    (actualRevealedProduct reader).native = actualOperandChange := rfl

theorem inner_native_exact :
    (innerKeep reader keep native checked).native = actualInnerHead.substitution := by
  let compose (first : Map scope.total bodyScope.total) (next : Map bodyScope.total operandScope.total) :=
    first.thenMap next
  have first := congrArg (fun map => compose map (actualRevealedProduct reader).native) (body_site_exact keep native)
  exact first.trans (congrArg (compose (actualOuterHead.bodySubstitution firstArgument)) (operand_native_chart reader))

private theorem inner_product_exact :
    RetainedCut.original (origin := innerOrigin reader) = operandProduct := by
  let original := innerOrigin reader
  have leaf : original.body.code = operandLeaf :=
    Option.some.inj (original.body.checked.symm.trans (operand_leaf_reads chosenMethod producerAtBase))
  exact congrArg (smallProduct (scope := original.scope) (domain := operandExternal)) leaf

theorem inner_head :
    RawTerm.readComputedProduct host scope firstApplication = some (RetainedCut.head (innerKeep reader keep native checked)) := by
  have legacy := congrArg (Option.map Host.ComputedProductProvenance.head) first_native_provenance
  change RawTerm.readComputedProduct host scope firstApplication = some actualInnerHead at legacy
  have same : RetainedCut.head (innerKeep reader keep native checked) = actualInnerHead := by
    let packed (product : Product operandScope.total) (change : Map scope.total operandScope.total) :
        Host.ComputedProductHead scope := ⟨operandScope.total, product, change⟩
    exact (congrArg (fun product => packed product (innerKeep reader keep native checked).native)
      (inner_product_exact reader)).trans (congrArg (packed operandProduct) (inner_native_exact reader keep native checked))
  exact legacy.trans (congrArg some same.symm)

theorem inner_fits :
    (naturals base).reindex scope.parameters =
      (RetainedCut.original (origin := innerOrigin reader)).domain.reindex (innerKeep reader keep native checked).native :=
  (naturals_reindex scope.parameters).trans
    (((congrArg (fun (family : Fibrant.{1,0} (innerOrigin reader).scope.total) =>
      family.reindex (innerKeep reader keep native checked).native)
      (naturals_reindex (innerOrigin reader).scope.parameters)).trans
      (naturals_reindex (innerKeep reader keep native checked).native)).symm)

abbrev finalArgument := numeral base 6
abbrev originalFinalArgument := numeral (innerOrigin reader).scope.base 6

private theorem pulled_numeral {X Y : Context.{0}} (change : Map Y X) (n : Nat) {d : Nat} (entry : Y.At d) :
    ((ExternalTheory.pullArgument change (numeral X n)).term.name.apply entry).2 = n :=
  eq_of_heq (sigma_payload (congrArg (fun map => map.apply entry)
    (ExternalTheory.pulledArgument_over change (numeral X n))))

private theorem same_numeral_argument {X B Y I : Context.{0}} (nativeParameters : Map Y I)
    (originalParameters : Map X B) (change : Map Y X) (n : Nat)
    (fits : (naturals I).reindex nativeParameters = ((naturals B).reindex originalParameters).reindex change) :
    let argument : Argument (((naturals B).reindex originalParameters).reindex change) :=
      fits ▸ ExternalTheory.pullArgument nativeParameters (numeral I n)
    argument.term.name.thenMap (((naturals B).reindex originalParameters).family.reindexFamilyMap change).value =
      change.thenMap (ExternalTheory.pullArgument originalParameters (numeral B n)).term.name := by
  let selected : Argument (((naturals B).reindex originalParameters).reindex change) :=
    fits ▸ ExternalTheory.pullArgument nativeParameters (numeral I n)
  let original := ExternalTheory.pullArgument originalParameters (numeral B n)
  apply Map.equal_of_apply_eq
  intro d point
  have atParameter := (congrArg change.apply (selected.over point)).trans
    (original.over (change.apply point)).symm
  have current := pulled_numeral nativeParameters n point
  have inherited := pulled_numeral originalParameters n (change.apply point)
  have payload := argument_cast_payload fits (ExternalTheory.pullArgument nativeParameters (numeral I n)) point
  exact Sigma.ext atParameter (payload.trans (heq_of_eq (current.trans inherited.symm)))

theorem inner_argument_reads :
    RetainedCut.bodySite (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked) =
      (innerKeep reader keep native checked).native.thenMap (sourceArgument (innerOrigin reader).scope
        (innerOrigin reader).domain (originalFinalArgument reader)).term.name :=
  same_numeral_argument scope.parameters (innerOrigin reader).scope.parameters
    (innerKeep reader keep native checked).native 6 (inner_fits reader keep native checked)

theorem inner_native_cut :
    RawTerm.elaborate host scope applicationSource = some (.core (.member
      (RetainedCut.code (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked))
      (RetainedCut.member (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked)))) :=
  RetainedCut.checked_native (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked)
    (inner_head reader keep native checked) (outer_native_cut keep native checked)
    (no_head (firstDisplayed keep native checked).ordinaryMember 6) rfl

def secondDisplayed : Reading host outerErase applicationSource :=
  RetainedCut.displayed (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked)
    (originalFinalArgument reader) (inner_argument_reads reader keep native checked) (inner_native_cut reader keep native checked)

theorem second_displayed_reads :
    (innerKeep reader keep native checked).selection.readApplication 6 = some (secondDisplayed reader keep native checked) :=
  RetainedCut.displayed_reads (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked)
    (originalFinalArgument reader) (inner_argument_reads reader keep native checked) (inner_native_cut reader keep native checked) rfl

theorem second_displayed_code :
    (secondDisplayed reader keep native checked).ordinaryCode = A.name := by
  change RetainedCut.code (innerKeep reader keep native checked) finalArgument (inner_fits reader keep native checked) = A.name
  have raw := (inner_native_cut reader keep native checked).symm.trans second_cut_reads
  exact (SignatureSurface.Synthesized.member.inj (SignatureLexicalTypeClosure.Value.core.inj (Option.some.inj raw))).1.trans
    final_native_code

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.DisplayedCuts
