import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeOuterMethod
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeBaseReader
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeActualProducerReplay
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Arguments Context)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked readJ read_j_replays)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader ComputedProduct ScopeReader readCode readMember evaluateRecovered readMember_memberJ_succ evaluateRecovered_memberJ_succ)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readMemberJ reflexive_predicate)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches tryLiftAt tryLiftAtCompatible tryLiftAt_accepts identityDomain)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (openedMemberProduct memberJ_productResidual)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureKaposiKovacsDisplayedProofMotive (erase_reflexivity)
open SignatureBasedJReplay (kernel_reflexivity)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open ProducerChange (changed_producer_output_predicate)

noncomputable section

private theorem actual_body_predicate :
    promoteWitness actualProducedCode.witness =
      actualOperandResidual.shown.thenMap (promoteWitness bodyOperandGeometry.operandProductOrigin.code.witness) :=
  (changed_producer_output_predicate chosenProducerWitness bodyOperandReading body_chosen_producer_predicate).trans
    actualOperandResidual.predicate_exact

abbrev checkedOuterMethod :=
  outerMethodReading actualProducedCode bodyOperandGeometry actualOperandResidual.shown actual_body_predicate

abbrev actualReader := baseReader checkedOuterMethod

abbrev checkedOuterMotive := actualCompiledMotive

abbrev outerMethodCheck : Checked outerDomain outerPoint checkedOuterMotive checkedOuterMethod :=
  outerMethodChecked actualProducedCode bodyOperandGeometry actualOperandResidual.shown actual_body_predicate

abbrev outerProofSource : RawTerm := .memberRefl (.variable 1) (.variable 2)

private theorem outer_path_lifts :
    (tryLiftAtCompatible (argumentCode outerDomain outerPoint outerPoint) outerReflexivityReading).isSome := by
  let annotation := argumentCode outerDomain outerPoint outerPoint
  let source : Source outerReflexivityReading annotation.code (Map.identityMap scope.total) := ⟨rfl⟩
  let site := memberInPrefix outerErase annotation.code source.member
  have projected : site.thenMap (identityDomain annotation).parameters = Map.identityMap base :=
    Map.equal_of_apply_eq (memberInPrefix_parameter outerErase annotation.code source.member)
  have matching : Matches (reading := outerReflexivityReading) (identityDomain annotation) site :=
    (congrArg (PredicateAt.ofWitness annotation.witness) projected).trans (reflexive_predicate outerDomain outerPoint).symm
  obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts (selected := source) matching)
  refine Option.isSome_iff_exists.mpr ⟨selected, ?_⟩
  change ((tryLiftAt annotation outerReflexivityReading).orElse fun _ => _) = some selected
  rw [found]
  rfl

private theorem outer_call_exists : (outerMethodCheck.readJCall outerPointReading outerReflexivityReading).isSome := by
  obtain ⟨path, accepted⟩ := Option.isSome_iff_exists.mp outer_path_lifts
  have selected := outerMethodCheck.read_j_accepts outerPointReading outerReflexivityReading outer_point_lifts_compatible accepted
  simpa only [Checked.readJ, Option.isSome_map] using selected

def actualOuterCall : Checked.JCall outerMethodCheck (.variable 2) outerProofSource :=
  Option.get _ outer_call_exists

theorem actual_outer_call_reads :
    outerMethodCheck.readJCall outerPointReading outerReflexivityReading = some actualOuterCall :=
  (Option.some_get outer_call_exists).symm

abbrev outerResult : Reading host outerErase functionSource := actualOuterCall.reading

private theorem outer_call_computes :
    readJ outerDomain outerPoint checkedOuterMotive checkedOuterMethod outerPointReading outerReflexivityReading = some outerResult := by
  rw [read_j_replays _ _ _ _ _ _ outerMethodCheck, Checked.readJ, actual_outer_call_reads]
  rfl

set_option maxHeartbeats 3000000 in
theorem actual_outer_native_substitution : actualOuterCall.result.arguments.identity = outerBinder.refl := by
  have endpoint := Option.some.inj (actualOuterCall.endpointRead.symm.trans outerJ.endpointAt)
  have proof := Option.some.inj (actualOuterCall.proofRead.symm.trans outerJ.proofAt)
  have checked := actualOuterCall.accepted
  rw [endpoint, proof] at checked
  exact congrArg (fun entry : Arguments outerBinder => entry.identity)
    (kernel_reflexivity host.identity outerJ.endpoint rfl outerPremises.data outerPremises.body outerPremises.converted rfl checked)

theorem actual_outer_displayed_substitution : actualOuterCall.argument = outerShownReflection :=
  outer_shown_erase_injective (actualOuterCall.reads.trans
    ((congrArg outerErase.thenMap actual_outer_native_substitution).trans (erase_reflexivity outerDomain outerPoint).symm))

private theorem builtin_declines :
    readMemberJ actualReader.codes outerDomain outerPointReading checkedOuterMethod motiveSource (.variable 2) outerProofSource
      (fun _ => some outerPointReading) (fun _ => some outerReflexivityReading) = none := rfl

private theorem actual_outer_motive_scoped (depth : Nat) :
    readCode (depth+1+1+1) (actualReader.openMember outerDomain outerPoint) motiveSource = some checkedOuterMotive :=
  actual_motive_scoped actualReader rfl rfl rfl (body_reader_producer_no_code checkedOuterMethod)
    (body_reader_producer_no_member checkedOuterMethod) depth

private theorem actual_outer_motive_recovered (depth : Nat) :
    (evaluateRecovered (depth+1+1+1) (actualReader.openMember outerDomain outerPoint) motiveSource).bind Readback.asCode =
      some checkedOuterMotive :=
  congrArg (fun result => result.bind Readback.asCode)
    (actual_motive_recovered actualReader rfl rfl rfl (body_reader_producer_no_code checkedOuterMethod)
      (body_reader_producer_no_member checkedOuterMethod) depth)

theorem actual_outer_read (depth : Nat) :
    readMember (depth+1+1+1+1) actualReader functionSource = some outerResult :=
  readMember_memberJ_succ actualReader (depth+1+1+1)
    (base_reader_unit _ _) (base_reader_point _ _) (base_reader_method _ _) (base_reader_point _ _)
    (base_reader_reflexivity _ _) outer_point_lifts_compatible (actual_outer_motive_scoped depth) builtin_declines outer_call_computes

theorem actual_outer_recovered (depth : Nat) :
    evaluateRecovered (depth+1+1+1+1) actualReader functionSource = some (.member outerResult) :=
  evaluateRecovered_memberJ_succ actualReader (depth+1+1+1)
    (base_reader_unit_recovered _ _) (base_reader_point_recovered _ _) (base_reader_method_recovered _ _) (base_reader_point_recovered _ _)
    (base_reader_reflexivity_recovered _ _) outer_point_lifts_compatible (actual_outer_motive_recovered depth)
    builtin_declines outer_call_computes

private theorem external_read : host.external.type outerShownScope.base 7 = some outerExternal := rfl

abbrev actualOuterOrigin := openedMemberProduct outerDomain outerPoint external_read actualProducedCode

def actualOuterProduct : ComputedProduct outerResult :=
  ⟨actualOuterOrigin, actualReader.openMember outerDomain outerPoint, outerResult, rfl,
    memberJ_productResidual outerDomain outerPoint checkedOuterMethod external_read actualProducedCode outerMethodCheck actualOuterCall⟩

theorem actual_outer_product_recovered (depth : Nat) :
    actualReader.readComputedProduct (fun opened source => evaluateRecovered (depth+1+1) opened source)
      functionSource outerResult = some actualOuterProduct :=
  actualReader.readComputedMemberProduct_replays (fun opened source => evaluateRecovered (depth+1+1) opened source)
    (base_reader_unit_recovered _ _) (base_reader_point_recovered _ _) outer_point_lifts_compatible
    (base_reader_method_recovered _ _) (base_reader_point_recovered _ _) (base_reader_reflexivity_recovered _ _)
    external_read (actual_producer_recovered actualReader rfl rfl rfl (body_reader_producer_no_code checkedOuterMethod)
      (body_reader_producer_no_member checkedOuterMethod) depth) outerMethodCheck actualOuterCall actual_outer_call_reads

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
