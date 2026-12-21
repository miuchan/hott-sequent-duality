import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedFirstCut

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.DisplayedCuts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawTerm Host ExternalTheory)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
open SignatureKaposiKovacsDisplayedScopedEvaluation
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

variable (reader : Reader host outerErase)
  {selected : Reading host outerErase functionSource} (keep : CoreProductResidual selected outerOrigin)
  (native : keep.native = actualOuterHead.substitution)
  (checked : RawTerm.elaborate host scope functionSource =
    some (.core (.member selected.ordinaryCode selected.ordinaryMember)))

def outerComputedProduct : ComputedProduct selected :=
  ⟨outerOrigin, reader.openMember outerDomain outerPoint, selected, rfl, keep⟩

abbrev innerOrigin := (actualRevealedProduct reader).origin

private abbrev atFirst := RetainedCut.bodySite keep unitArgument (outer_fits keep)
private abbrev shownAtFirst := keep.selection.bodyParameter unitArgument
private abbrev advancedNative := (atFirst keep).thenMap (actualRevealedProduct reader).native
private abbrev advancedShown := (shownAtFirst keep).thenMap (actualRevealedProduct reader).shown

private theorem compose_chart {A B D E F G : Context.{0}}
    (shown : Map A B) (native : Map D E) (throughShown : Map B F) (throughNative : Map E G)
    (erase : Map A D) (inErase : Map F G) (outErase : Map B E)
    (outerEq : shown.thenMap outErase = erase.thenMap native)
    (innerEq : throughShown.thenMap inErase = outErase.thenMap throughNative) :
    (shown.thenMap throughShown).thenMap inErase = erase.thenMap (native.thenMap throughNative) :=
  (congrArg shown.thenMap innerEq).trans (congrArg (fun map => map.thenMap throughNative) outerEq)

include native in
theorem inner_chart_commutes :
    (advancedShown reader keep).thenMap (innerOrigin reader).over = outerErase.thenMap (advancedNative reader keep) :=
  compose_chart (shownAtFirst keep) (atFirst keep)
    (actualRevealedProduct reader).shown (actualRevealedProduct reader).native outerErase (innerOrigin reader).over bodyShownErase
    (RetainedCut.selectedArgument keep unitArgument (outer_fits keep) unitArgument (outer_argument_reads keep native))
    (actualRevealedProduct reader).commutes

theorem inner_chart_code :
    (firstDisplayed keep native checked).ordinaryCode = (advancedNative reader keep).thenMap (innerOrigin reader).code.code.name :=
  congrArg (atFirst keep).thenMap (actualRevealedProduct reader).code_eq

theorem inner_chart_predicate :
    selectedPredicate (firstDisplayed keep native checked) =
      (advancedShown reader keep).thenMap (promoteWitness (innerOrigin reader).code.witness) :=
  (first_displayed_predicate keep native checked).trans
    (congrArg (shownAtFirst keep).thenMap (actualRevealedProduct reader).predicate_eq)

def innerKeep : CoreProductResidual (firstDisplayed keep native checked) (innerOrigin reader) :=
  ⟨advancedNative reader keep, advancedShown reader keep, inner_chart_commutes reader keep native,
    inner_chart_code reader keep native checked, inner_chart_predicate reader keep native checked⟩

def innerComputedProduct : ComputedProduct (firstDisplayed keep native checked) :=
  ⟨innerOrigin reader, (actualRevealedProduct reader).reader, firstDisplayed keep native checked, rfl,
    innerKeep reader keep native checked⟩

/-- The first displayed cut uses the historical native and displayed
    coordinates recovered from its actual universe-valued codomain. -/
theorem advance_to_inner_reads :
    (outerComputedProduct reader keep).advanceTo 4 (firstDisplayed keep native checked)
      (innerOrigin reader) (actualRevealedProduct reader).reader
      (actualRevealedProduct reader).native (actualRevealedProduct reader).shown =
      some (innerComputedProduct reader keep native checked) :=
  (outerComputedProduct reader keep).advanceTo_replays 4 (firstDisplayed keep native checked)
    (innerOrigin reader) (actualRevealedProduct reader).reader
    (actualRevealedProduct reader).native (actualRevealedProduct reader).shown
    unitArgument rfl unitArgument rfl (outer_fits keep)
    (inner_chart_commutes reader keep native) (inner_chart_code reader keep native checked)
    (inner_chart_predicate reader keep native checked)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.DisplayedCuts
