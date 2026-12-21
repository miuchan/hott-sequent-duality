import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOpening
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerWitnessGeometry
import CubicalSignatureKaposiKovacsDisplayedCodeStageReindex

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureKaposiKovacsDisplayedMixedSpine (Cursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage Stage)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader evaluate evaluateRecovered evaluate_variable_stage
  evaluateRecovered_variable_stage)
open SignatureKaposiKovacsDisplayedProofMotive (opening)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureLargeApplication (weakenTerm)

noncomputable section

variable (witness : CodeWitness operandMethodCode)

/-- The actual root of the universe-valued positive function before opening
    the member motive. It uses the section of the unit codomain chart. -/
def baseProducerCursor : Cursor (WitnessGeometry.producerPlan witness) outerErase (.variable 5) where
  change := sectionBody
  term := weakenTerm sectionBody producer
  atChange := fun _ => rfl
  sourceRead := rfl
  displayed := sectionBody.thenMap (WitnessGeometry.producerDisplayedFunction witness).name
  reads := congrArg (fun map => (sectionBody.thenMap map).thenMap producer.name)
    (WitnessGeometry.producerDisplayedFunction witness).over

abbrev baseProducerStage : CodeStage host outerErase (.variable 5) := CodeStage.ofCursor (baseProducerCursor witness)

abbrev bodyProducerStage : CodeStage host (current := actualBody chosenMethod) bodyShownErase (.variable 7) :=
  (WitnessGeometry.producerStage witness chosenMethod).changeDisplay bodyShownErase rfl

private theorem body_shown_from_origin : bodyShownForget.thenMap sectionBody = bodyShownErase :=
  (congrArg (fun map => map.thenMap sectionBody) body_shown_erase_over.symm).trans
    (congrArg bodyShownErase.thenMap section_body_right)

variable (reader : Reader host outerErase)

abbrev producerBodyReader := (reader.openMember outerDomain outerPoint).openExternal outerExternal

set_option maxHeartbeats 1600000 in
/-- The inherited producer is the exact cursor transported to the opened
    displayed codomain. It is reached through the ordinary root table. -/
theorem body_producer_root (found : reader.roots 5 = some (.code (baseProducerStage witness))) :
    (producerBodyReader reader).roots 7 = some (.code (bodyProducerStage witness)) := by
  have motiveRoot : (reader.openMember outerDomain outerPoint).roots 7 =
      some ((opening outerDomain outerPoint).stage (.code (baseProducerStage witness))) := by
    change (reader.roots 5).map (opening outerDomain outerPoint).stage = _
    rw [found]
    rfl
  change ((reader.openMember outerDomain outerPoint).roots 7).map _ = _
  rw [motiveRoot]
  change some (Stage.code ((WitnessGeometry.producerStage witness chosenMethod).changeDisplay
    (bodyShownForget.thenMap sectionBody) body_shown_from_origin)) = some (Stage.code (bodyProducerStage witness))
  have same (change : Map bodyShown bodyScope.total) (over : change = bodyShownErase) :
      (WitnessGeometry.producerStage witness chosenMethod).changeDisplay change over = bodyProducerStage witness := by
    subst change
    rfl
  exact congrArg (fun value => some (Stage.code value)) (same _ body_shown_from_origin)

theorem body_producer_stage_reads (depth : Nat)
    (root : reader.roots 5 = some (.code (baseProducerStage witness)))
    (code : (producerBodyReader reader).codes (.variable 7) = none)
    (member : (producerBodyReader reader).members (.variable 7) = none) :
    evaluate depth (producerBodyReader reader) (.variable 7) = some (.stage (.code (bodyProducerStage witness))) :=
  evaluate_variable_stage (producerBodyReader reader) depth 7 code member (body_producer_root witness reader root)

theorem body_producer_stage_reads_recovered (depth : Nat)
    (root : reader.roots 5 = some (.code (baseProducerStage witness)))
    (code : (producerBodyReader reader).codes (.variable 7) = none)
    (member : (producerBodyReader reader).members (.variable 7) = none) :
    evaluateRecovered depth (producerBodyReader reader) (.variable 7) = some (.stage (.code (bodyProducerStage witness))) :=
  evaluateRecovered_variable_stage (producerBodyReader reader) depth 7 code member (body_producer_root witness reader root)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
