import CubicalSignatureKaposiKovacsDisplayedPathProductMotiveExample
import CubicalSignatureKaposiKovacsDisplayedPathProductMethod
import CubicalSignatureKaposiKovacsDisplayedPathProductProofComparison
import CubicalSignatureKaposiKovacsDisplayedPathProductLowerEndpoint
import CubicalSignatureKaposiKovacsDisplayedPathProductUpperEndpoint

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extended extendedErase extendedDomain extendedPoint)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedProofMotive (openedCodeReads openedMembers proofReading readOpened read_opened_two_cuts motiveSource)
open SignatureKaposiKovacsDisplayedPathProductMethod (startingPoint starting_point_reads OpenedCode withMethod methodSource signature_checks_with_method)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt)

noncomputable section

def priorEnvironment : Environment host extendedErase :=
  ⟨extended.compiled.locals, extended.accepted.codeExpression⟩

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

/-- The complete body read uses the original accepted declaration and
the actual two members bound by the motive. -/
theorem opened_body_accepts (same : StrictProofMatch point) :
    (readOpened extendedDomain point priorEnvironment extended.accepted.roots extended.accepted.members
      (proofReading extendedDomain point) (motiveSource 0)).isSome := by
  obtain ⟨stage, cut, complete⟩ := second_read point same
  obtain ⟨code, output⟩ := Option.isSome_iff_exists.mp complete
  exact Option.isSome_of_eq_some (read_opened_two_cuts extendedDomain point priorEnvironment
    extended.accepted.roots extended.accepted.members (proofReading extendedDomain point) (slot := 0)
    (function_opened point) rfl rfl (first_read point) cut output)

/-- The actual opened body can now supply the checked method type of
the next native declaration. -/
theorem checked_body_and_method (same : StrictProofMatch startingPoint) :
    ∃ (body : OpenedCode),
      readOpened extendedDomain startingPoint priorEnvironment extended.accepted.roots extended.accepted.members
        (proofReading extendedDomain startingPoint) (motiveSource 0) = some body ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial (extended.written ++ [methodSource]) =
        some (withMethod body).fields.finish := by
  obtain ⟨body, selected⟩ := Option.isSome_iff_exists.mp (opened_body_accepts startingPoint same)
  exact ⟨body, selected, signature_checks_with_method body⟩

theorem checked_endpoints (selected : tryLiftAt extendedDomain extendedPoint = some point) : EndpointsAgree point := by
  intro d entry side
  cases side
  · exact lower_endpoint_payload point selected (d := d) entry
  · exact upper_displayed_endpoint_payload point (d := d) entry

theorem actual_proof_match (selected : tryLiftAt extendedDomain extendedPoint = some point) : StrictProofMatch point :=
  strict_proof_match_of_endpoints point (checked_endpoints point selected)

/-- The ordinary opened read applies the actual declared function to
both the endpoint and the full proof, then checks its method. -/
theorem actual_body_and_method :
    ∃ (body : OpenedCode),
      readOpened extendedDomain startingPoint priorEnvironment extended.accepted.roots extended.accepted.members
        (proofReading extendedDomain startingPoint) (motiveSource 0) = some body ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial (extended.written ++ [methodSource]) =
        some (withMethod body).fields.finish :=
  checked_body_and_method (actual_proof_match startingPoint starting_point_reads)

def actualOpenedCode : OpenedCode := Classical.choose actual_body_and_method

theorem actual_opened_code_reads :
    readOpened extendedDomain startingPoint priorEnvironment extended.accepted.roots extended.accepted.members
      (proofReading extendedDomain startingPoint) (motiveSource 0) = some actualOpenedCode :=
  (Classical.choose_spec actual_body_and_method).1

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
