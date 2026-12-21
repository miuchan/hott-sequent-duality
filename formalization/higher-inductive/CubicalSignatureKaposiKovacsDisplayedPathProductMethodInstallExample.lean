import CubicalSignatureKaposiKovacsDisplayedPathProductOpenedExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial start previous erase)
open SignatureKaposiKovacsDisplayedPathProduct.Example
  (extended extendedScope extendedErase extendedDomain extendedPoint fieldType checkedRecipe field
   head opened_conversion reflexive_conversion)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (priorEnvironment actualOpenedCode actual_opened_code_reads)
open SignatureKaposiKovacsDisplayedProofMotive (readReflexiveMethod readReflexiveMethod_replays)
open SignatureKaposiKovacsDisplayedProofMotiveNative (read_head_exact)

noncomputable section

private theorem available_method_annotation :
    extended.accepted.codeExpression (.variable 2) = some extendedDomain := by
  apply extended.accepted.codeExpression_ofBase
  rfl

private abbrev universeErase := fieldErase (universeDisplay initial start)
private def originalAnnotation : CheckedCode host universeErase (.variable 0) := CheckedCode.ofUniverse start
private def originalLocals : Locals host universeErase := (Locals.empty (host := host) (over := start)).bindUniverse
private def originalPoint := canonicalStep originalAnnotation originalLocals

private theorem original_point_accepted :
    compileField noOtherCodes noCodeIdentities originalLocals (Recipe.ofDerives (.decode originalAnnotation.checked)) =
      some originalPoint :=
  compileField_expected originalAnnotation noOtherCodes noCodeIdentities originalLocals rfl

private def pointTail : Fields host previous [SignatureKaposiKovacsDisplayedPathProduct.Example.source] :=
  .extend fieldType checkedRecipe.recipe.derives (.empty _)

private def pointDisplay : DisplayedFields pointTail erase := .extend field.family (.empty _)

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities extendedScope
    pointDisplay.total.context pointDisplay.total.erase :=
  ⟨⟨initial.bind .universeType, _, universeErase, originalLocals, .decode (.variable 0), .decoded originalAnnotation.code,
    .decode originalAnnotation.checked, originalPoint, original_point_accepted⟩, _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩

private theorem method_point_present : 1 < extended.written.length := by change 1 < 3; decide

private abbrev pointIndex := Trace.slotIndex 1 method_point_present

private def selectedPoint : Point (host := host) extendedErase 1 :=
  Point.fromSuffix universeErase originalAnnotation.code originalAnnotation.witness pointTail pointDisplay

private theorem point_reference_found :
    pointReference.decodedPoint (token := .variable 0) rfl = some selectedPoint :=
  FieldSuffix.decodedPoint_known originalAnnotation originalLocals pointTail pointDisplay original_point_accepted (found := rfl)

private theorem reference_selected : (extended.accepted.locate pointIndex).2.2 = pointReference := rfl

private theorem history_selected_point :
    extended.accepted.points 1 = some selectedPoint := by
  let selected := extended.accepted.points_of_decodedPoint 1 method_point_present (source := .variable 0)
    rfl reference_selected rfl rfl point_reference_found
  exact selected

private theorem retained_point_is_weakening : Reading.ofPoint selectedPoint = extendedPoint := rfl

private theorem history_point_before_method : extended.accepted.members (.variable 1) = some extendedPoint := by
  change (extended.accepted.points 1).map Reading.ofPoint = _
  rw [history_selected_point]
  exact congrArg some retained_point_is_weakening

private theorem available_method_point :
    extended.accepted.memberExpression (.variable 1) = some extendedPoint := by
  apply extended.accepted.memberExpression_ofBase
  change (((extended.accepted.members (.variable 1)).map Readback.member).orElse fun _ =>
    (extended.accepted.roots 1).map Readback.stage).bind Readback.asMember = _
  rw [history_point_before_method]
  rfl

private theorem accepts_method_point : tryLiftAtCompatible extendedDomain extendedPoint = some startingPoint := by
  unfold tryLiftAtCompatible
  rw [starting_point_reads]
  rfl

private theorem reads_reflexive_method :
    readReflexiveMethod priorEnvironment extended.accepted.roots extended.accepted.members extendedDomain startingPoint
      (slot := 0) = some (actualOpenedCode, methodCode actualOpenedCode) :=
  readReflexiveMethod_replays priorEnvironment extended.accepted.roots extended.accepted.members extendedDomain startingPoint
    (read_head_exact extendedDomain head) rfl (opened_conversion startingPoint)
    (reflexive_conversion startingPoint) actual_opened_code_reads

private theorem installs_method_at :
    extended.advanceMotiveMethodAt 0 (.variable 2) (.variable 1) = some (withMethod actualOpenedCode) :=
  (extended.advanceMotiveMethodAt_replays available_method_annotation available_method_point
    accepts_method_point reads_reflexive_method).trans (installs_method actualOpenedCode)

/-- The default recursive compiler installs the method and its own
checked motive from the original accepted function and point. -/
theorem automatic_method_install (fallback : OtherCodes host) :
    extended.advanceRecursive fallback methodSource = some (withMethod actualOpenedCode) :=
  extended.advanceRecursive_ofMotiveMethod fallback methodSource
    ((extended.advanceMotiveMethod_at 0 (.variable 2) (.variable 1)).trans installs_method_at)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
