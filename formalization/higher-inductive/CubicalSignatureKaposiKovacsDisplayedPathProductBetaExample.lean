import CubicalSignatureKaposiKovacsDisplayedPathProductOpenedExample
import CubicalSignatureKaposiKovacsDisplayedPathProductMethodPredicate
import CubicalSignatureKaposiKovacsDisplayedProofMotiveDriver

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedProofMotive
  (readProofBetaWith readProofBetaWith_accepts MotiveBodyReads memberBetaReaderWith member_beta_body_replays motiveBodyAt motive_body_here motiveSource)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Members Roots tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas noMemberJs noCodeRules readCodeWith readMemberWith evaluate_member_beta_proof_hook Readback)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)

noncomputable section

variable (body : OpenedCode)

def betaDisplayed : Option (Reading host (afterErase body) laterBetaSource) :=
  readProofBetaWith (laterDomain body) (laterLift body) (slot := 1) (methodReading body) (recheckLaterMotive body)

/-- Every input here comes from the extended signature, including
the native and displayed method and the rechecked opened body. -/
theorem beta_displayed_of_method (accepted : (tryLiftAtCompatible (laterReflexiveChecked body) (methodReading body)).isSome) :
    (betaDisplayed body).isSome :=
  readProofBetaWith_accepts (laterDomain body) (laterLift body) (methodReading body)
    (later_head_reads body) rfl (later_opened_conversion body) (later_reflexive_conversion body)
    (later_opened_code_reads body) accepted

theorem beta_displayed_native {result : Reading host (afterErase body) laterBetaSource}
    (_read : betaDisplayed body = some result) :
    RawTerm.elaborate host (afterMethod body) laterBetaSource = some result.lexical := result.checked

/-- Register the actual rechecked body at its later opened scope. -/
def checkedMotiveBody : MotiveBodyReads host (afterErase body) :=
  motiveBodyAt (laterDomain body) (laterLift body) (slot := 1) (laterOpenedCode body)

def checkedBetaReader : MemberBetas host (afterErase body) := memberBetaReaderWith (checkedMotiveBody body)

theorem checked_beta_replay {result : Reading host (afterErase body) laterBetaSource}
    (found : betaDisplayed body = some result) :
    checkedBetaReader body (laterDomain body) (laterPoint body) (methodReading body) (motiveSource 1) = some result := by
  have reads : tryLiftAtCompatible (laterDomain body) (laterPoint body) = some (laterLift body) := by
    unfold tryLiftAtCompatible
    rw [later_lift_reads body]
    rfl
  apply member_beta_body_replays _ _ _ _ _ reads
  unfold betaDisplayed at found
  have bodyAt := motive_body_here (laterDomain body) (laterLift body) (slot := 1) (laterOpenedCode body)
  change readProofBetaWith (laterDomain body) (laterLift body) (methodReading body)
    (motiveBodyAt (laterDomain body) (laterLift body) (laterOpenedCode body) (laterDomain body) (laterLift body) 1) = _
  rw [bodyAt, ← later_opened_code_reads body]
  exact found

/-- The method and the rechecked point are the actual readbacks of
the two installed declarations. Other source members use the history. -/
def methodMemberReads : Members host (afterErase body)
  | .variable 0 => some (methodReading body)
  | .variable 2 => some (laterPoint body)
  | source => (withMethod body).accepted.members source

private def methodRoots : Roots host (afterErase body) := (withMethod body).accepted.roots
private def methodCodes : Codes host (afterErase body) := (withMethod body).accepted.atomCodes

def recursiveBetaDisplayed : Option (Reading host (afterErase body) laterBetaSource) :=
  @readMemberWith.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
    (methodRoots body) (methodCodes body)
    (methodMemberReads body) (checkedBetaReader body) laterBetaSource noMemberJs noCodeRules

set_option maxHeartbeats 1600000 in
/-- Replay the full written beta through the recursive evaluator
with the actual installed fields and the exact rechecked body. -/
theorem recursive_beta_replays {result : Reading host (afterErase body) laterBetaSource}
    (found : betaDisplayed body = some result) : recursiveBetaDisplayed body = some result := by
  let roots := methodRoots body
  let codes := methodCodes body
  let members := methodMemberReads body
  let beta : MemberBetas host (afterErase body) := checkedBetaReader body
  have typeRead : readCodeWith roots codes members beta (.variable 3) = some (laterDomain body) := rfl
  have pointRead : readMemberWith roots codes members beta (.variable 2) = some (laterPoint body) := rfl
  have methodRead : readMemberWith roots codes members beta (.variable 0) = some (methodReading body) := rfl
  have complete := evaluate_member_beta_proof_hook roots codes members beta
    (slot := 1) typeRead pointRead methodRead (checked_beta_replay body found)
  exact congrArg (fun result => result.bind Readback.asMember) complete

theorem beta_displayed_accepts : (betaDisplayed body).isSome :=
  beta_displayed_of_method body (later_method_accepts body)

/-- Complete checked regression. The body is read from the actual
function and proof, the method is then installed, and the written
beta is read recursively at its shifted lexical positions. -/
theorem actual_recursive_beta :
    ∃ result : Reading host (afterErase actualOpenedCode) laterBetaSource,
      recursiveBetaDisplayed actualOpenedCode = some result ∧
      RawTerm.elaborate host (afterMethod actualOpenedCode) laterBetaSource = some result.lexical := by
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp (beta_displayed_accepts actualOpenedCode)
  exact ⟨result, recursive_beta_replays actualOpenedCode found, beta_displayed_native actualOpenedCode found⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
