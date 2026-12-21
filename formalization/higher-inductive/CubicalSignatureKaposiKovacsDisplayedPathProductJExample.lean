import CubicalSignatureKaposiKovacsDisplayedPathProductHistoryExample
import CubicalSignatureKaposiKovacsDisplayedProofMotiveJ

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawTerm Scope)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedPathProductHistoryExample
  (history_domain history_point history_method history_motive_rechecks read_code_slot read_member_slot)
open SignatureKaposiKovacsDisplayedProofMotive
  (motiveSource readProofJWith withNativeMotive read_lifted_j_accepts)
open SignatureKaposiKovacsDisplayedProofMotiveNative (EndpointReflexivity)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Roots Members Source identityDomain tryLiftAt tryLiftAtCompatible tryLiftAt_accepts Matches)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas MemberJs CodeRules noMemberBetas noMemberJs noCodeRules readCodeWith readMemberWith readMember evaluate evaluateWith
   Readback reflexive reflexive_predicate evaluate_reflexive_with)

noncomputable section

private abbrev proofSource : RawTerm := .memberRefl (.variable 3) (.variable 2)

/-- The two dependent argument positions of the motive are retained.
The endpoint and proof are ordinary source operands of the full J call. -/
def laterJSource : RawTerm :=
  .memberJ (.variable 3) (.variable 2) (motiveSource 1) (.variable 0) (.variable 2) proofSource

variable (body : OpenedCode)

private abbrev history := (withMethod body).accepted

private abbrev proofOutput := reflexive (laterDomain body) (laterLift body)

private theorem domain_reads (betas : MemberBetas host (scope := afterMethod body) (afterErase body)) (calls : MemberJs host (scope := afterMethod body) (afterErase body))
    (rules : CodeRules host (scope := afterMethod body) (afterErase body)) :
    @readCodeWith.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
      (history body).roots (history body).atomCodes (history body).members betas (.variable 3) calls rules =
      some (laterDomain body) :=
  @read_code_slot (afterMethod body) (methodFamily body).total (afterErase body) _ _ _ betas calls rules 3 _ (history_domain body)

private theorem point_reads (betas : MemberBetas host (scope := afterMethod body) (afterErase body)) (calls : MemberJs host (scope := afterMethod body) (afterErase body))
    (rules : CodeRules host (scope := afterMethod body) (afterErase body)) :
    @readMemberWith.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
      (history body).roots (history body).atomCodes (history body).members betas (.variable 2) calls rules =
      some (laterPoint body) :=
  @read_member_slot (afterMethod body) (methodFamily body).total (afterErase body) _ _ _ betas calls rules 2 _ rfl (history_point body)

private theorem method_reads (betas : MemberBetas host (scope := afterMethod body) (afterErase body)) (calls : MemberJs host (scope := afterMethod body) (afterErase body))
    (rules : CodeRules host (scope := afterMethod body) (afterErase body)) :
    @readMemberWith.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
      (history body).roots (history body).atomCodes (history body).members betas (.variable 0) calls rules =
      some (methodReading body) :=
  @read_member_slot (afterMethod body) (methodFamily body).total (afterErase body) _ _ _ betas calls rules 0 _ rfl (history_method body)

private theorem proof_reads (betas : MemberBetas host (scope := afterMethod body) (afterErase body))
    (calls : MemberJs host (scope := afterMethod body) (afterErase body))
    (rules : CodeRules host (scope := afterMethod body) (afterErase body)) :
    @readMemberWith.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
      (history body).roots (history body).atomCodes (history body).members betas proofSource calls rules =
      some (proofOutput body) :=
  congrArg (fun result => result.bind Readback.asMember)
    (@evaluate_reflexive_with.{0} host (afterMethod body) (methodFamily body).total (afterErase body)
      (history body).roots (history body).atomCodes (history body).members betas calls rules
      (.variable 3) (.variable 2) (laterDomain body) (laterPoint body) (laterLift body)
      (domain_reads body betas calls rules) (point_reads body betas calls rules) (later_lift_reads body))

private theorem endpoint_lifts : tryLiftAtCompatible (laterDomain body) (laterPoint body) = some (laterLift body) := by
  unfold tryLiftAtCompatible
  rw [later_lift_reads body]
  rfl

private abbrev reflAnnotation := argumentCode (laterDomain body) (laterLift body) (laterLift body)

private theorem proof_lifts :
    ∃ path, tryLiftAtCompatible (reflAnnotation body) (proofOutput body) = some path := by
  let annotation := reflAnnotation body
  let value := proofOutput body
  let source : Source value annotation.code (Map.identityMap (afterMethod body).total) := ⟨rfl⟩
  let site := memberInPrefix (afterErase body) annotation.code source.member
  have base : site.thenMap (identityDomain annotation).parameters = Map.identityMap _ :=
    Map.equal_of_apply_eq (memberInPrefix_parameter (afterErase body) annotation.code source.member)
  have predicate := (congrArg (PredicateAt.ofWitness annotation.witness) base).trans
    (reflexive_predicate (laterDomain body) (laterLift body)).symm
  obtain ⟨found, accepted⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts source predicate)
  refine ⟨found, ?_⟩
  unfold tryLiftAtCompatible
  rw [accepted]
  rfl

private def displayedJ : Option (Reading host (afterErase body) laterJSource) :=
  readProofJWith (laterDomain body) (laterLift body) (slot := 1) (methodReading body)
    (recheckLaterMotive body) (laterPoint body) (proofOutput body)

private theorem displayed_j_accepts : (displayedJ body).isSome := by
  unfold displayedJ readProofJWith withNativeMotive
  have atEndpoint : EndpointReflexivity (laterDomain body) (laterLift body) := rfl
  simp only [Option.bind_eq_bind, later_head_reads body, Option.bind_some, dite_eq_left atEndpoint,
    dite_eq_left (later_opened_conversion body), dite_eq_left (later_reflexive_conversion body), later_opened_code_reads body]
  obtain ⟨method, methodFound⟩ := Option.isSome_iff_exists.mp (later_method_accepts body)
  show ((tryLiftAtCompatible (laterReflexiveChecked body) (methodReading body)).bind _).isSome
  rw (config := { transparency := .default }) [methodFound, Option.bind_some]
  obtain ⟨path, proofFound⟩ := proof_lifts body
  exact read_lifted_j_accepts _ _ _ _ _ _ _ _ _ _ _ _ (endpoint_lifts body) proofFound

private theorem plain_j_declines {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    (roots : Roots host over) (codes : Codes host over) (members : Members host over)
    {domain : CheckedCode host over (.variable 3)}
    {point : Reading host over (.variable 2)} {method : Reading host over (.variable 0)}
    (typeRead : readCodeWith roots codes members noMemberBetas (.variable 3) = some domain)
    (pointRead : readMemberWith roots codes members noMemberBetas (.variable 2) = some point)
    (methodRead : readMemberWith roots codes members noMemberBetas (.variable 0) = some method)
    (noCode : codes laterJSource = none) (noMember : members laterJSource = none) :
    readMember roots codes members laterJSource = none := by
  unfold readCodeWith at typeRead
  unfold readMemberWith at pointRead methodRead
  unfold readMember evaluate
  rw [laterJSource, evaluateWith]
  simp only [Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead]
  change (((codes laterJSource).map Readback.code).orElse fun _ => (members laterJSource).map Readback.member).bind _ = none
  rw [noCode, noMember]
  rfl

private theorem basic_j_declines :
    readMember (history body).roots (history body).atomCodes (history body).members laterJSource = none :=
  @plain_j_declines (afterMethod body) (methodFamily body).total (afterErase body) _ _ _ _ _ _
    (domain_reads body noMemberBetas noMemberJs noCodeRules) (point_reads body noMemberBetas noMemberJs noCodeRules)
    (method_reads body noMemberBetas noMemberJs noCodeRules) rfl rfl

set_option maxHeartbeats 1500000 in
theorem history_j_replays {selected : Reading host (afterErase body) laterJSource}
    (accepted : displayedJ body = some selected) :
    (history body).memberExpression laterJSource = some selected := by
  let betas : MemberBetas host (scope := afterMethod body) (afterErase body) := (history body).proofMotiveReads
  let calls : MemberJs host (scope := afterMethod body) (afterErase body) := (history body).proofMotiveCalls
  let rules : CodeRules host (scope := afterMethod body) (afterErase body) := (history body).codeMotiveRules
  have recorded : readProofJWith (laterDomain body) (laterLift body) (slot := 1) (methodReading body)
      ((history body).recheckedMotiveAt (laterDomain body) (laterLift body) 0 1) (laterPoint body) (proofOutput body) = some selected := by
    rw [history_motive_rechecks body]
    exact accepted
  exact (history body).memberExpression_ofProofJ (slot := 1) (basic_j_declines body)
    (domain_reads body betas calls rules) (point_reads body betas calls rules) (method_reads body betas calls rules)
    (point_reads body betas calls rules) (proof_reads body betas calls rules)
    ((history body).proofMotiveCalls_ofRecorded (laterDomain body) (laterPoint body) (methodReading body)
      (laterPoint body) (proofOutput body) (endpoint_lifts body) recorded)

/-- Read the dependent J call through the default evaluator after
the actual method declaration. Its returned core is checked by the
original native elaborator at those same operand positions. -/
theorem actual_history_j :
    ∃ result : Reading host (afterErase actualOpenedCode) laterJSource,
      (withMethod actualOpenedCode).accepted.memberExpression laterJSource = some result ∧
        RawTerm.elaborate host (afterMethod actualOpenedCode) laterJSource = some result.lexical := by
  obtain ⟨result, selected⟩ := Option.isSome_iff_exists.mp (displayed_j_accepts actualOpenedCode)
  exact ⟨result, history_j_replays actualOpenedCode selected, result.checked⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
