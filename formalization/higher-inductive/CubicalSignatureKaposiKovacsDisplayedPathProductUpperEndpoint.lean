import CubicalSignatureKaposiKovacsDisplayedPathProductAmbientExample
import CubicalSignatureKaposiKovacsDisplayedMemberPayload

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedPathProduct (opened openErase codeAtBinder newRead)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeEnds)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (tryLiftAt try_lift_payload matched_lift_payload codePositiveSite code_positive_site_read)

universe u

noncomputable section

/-- Reading the variable introduced by the decoded binder keeps
the displayed coordinate of the actual extended parameter. -/
private theorem chosen_variable_payload {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}}
    {over : Map P scope.total} {slot : Nat}
    (annotation : CheckedCode host over (.variable slot))
    (argument : ValueOver (.decoded annotation.code) over Q)
    (chosen : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
      (codeAtBinder annotation argument).witness host (.variable 0))
    (accepted : tryLiftAt (codeAtBinder annotation argument) (newRead annotation argument) = some chosen)
    {d : Nat} (entry : (opened argument annotation.witness).At d) :
    HEq.{u+1} (chosen.lift.apply entry).2 entry.2 :=
  @try_lift_payload.{u} host (scope.decoded annotation.code) (opened argument annotation.witness)
    (openErase argument annotation.witness) (.variable 0) (newRead annotation argument)
    (.variable (slot+1)) (codeAtBinder annotation argument) chosen accepted d entry

section FirstApplication

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches lift)

variable {host : Host.{u}} {scope current : Scope.{u}} {P Q R : Context.{u}} {over : Map P scope.total}
  {erase : Map R current.total} {slot : Nat}
  (annotation : CheckedCode host over (.variable slot))
  (argument : ValueOver (.decoded annotation.code) over Q)
  (chosen : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
    (codeAtBinder annotation argument).witness host (.variable 0))
  (accepted : tryLiftAt (codeAtBinder annotation argument) (newRead annotation argument) = some chosen)
  {written : RawTerm} (observed : Reading host erase written) {change : Map current.total scope.total}
  (operand : Source observed annotation.code change)
  (site : Map R Q)
  (ordinary : site.thenMap argument.value = erase.thenMap operand.argument.name)
  (retained : Matches (reading := observed) (Domain.ofValue argument annotation.witness) site)

private abbrev selectedArgument :=
  lift (Domain.ofValue argument annotation.witness) operand site ordinary retained

include accepted in
private theorem endpoint_after_first
    {d : Nat} (entry : R.At d) :
    HEq.{u+1} (chosen.lift.apply ((selectedArgument annotation argument observed operand site ordinary retained).name.apply entry)).2
      (observed.displayed.apply entry).2 := by
  let atBound := (selectedArgument annotation argument observed operand site ordinary retained).name.apply entry
  have source := chosen_variable_payload annotation argument chosen accepted atBound
  have first := matched_lift_payload observed (Domain.ofValue argument annotation.witness) site operand ordinary retained entry
  exact source.trans first

end FirstApplication

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain)
open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening displayedLine endpointReading)

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

private abbrev Opening := displayedOpening extendedDomain point
set_option linter.defProp false in
private def inferredPayload {d : Nat} (entry : (Opening point).At d) :=
  endpoint_after_first.{0} domain oldParameters newerLift newerLift_selected
    (endpointReading extendedDomain point) (endpointSource point)
    (codePositiveSite (openedCursor point) (endpointSource point))
    (code_positive_site_read (openedCursor point) (endpointSource point)) (endpoint_predicate point) entry

private abbrev recoveredCut :=
  selectedArgument domain oldParameters (endpointReading extendedDomain point) (endpointSource point)
    (codePositiveSite (openedCursor point) (endpointSource point))
    (code_positive_site_read (openedCursor point) (endpointSource point)) (endpoint_predicate point)

private theorem selected_name_exact : (firstLift point).name = (recoveredCut point).name := by
  unfold firstLift recoveredCut selectedArgument
  rfl

private theorem declared_endpoint_map : (relativeEnds declaredCode olderLift newerLift).lift true = newerLift.lift :=
  rfl

private theorem opened_endpoint_map :
    (displayedLine extendedDomain point).endpoint true = (endpointReading extendedDomain point).displayed :=
  rfl

section
attribute [local irreducible] newerLift endpointReading endpointSource openedCursor firstLift

/-- The first displayed application retains the upper endpoint
read by the compiled binder and the opened motive. -/
theorem upper_endpoint_payload {d : Nat} (entry : (Opening point).At d) :
    HEq.{1} (newerLift.lift.apply ((firstLift point).name.apply entry)).2
      ((endpointReading extendedDomain point).displayed.apply entry).2 := by
  rw [selected_name_exact point]
  exact inferredPayload point entry

end

/-- The positive signed endpoint of the compiled identity and the
opened proof is the same displayed fibre. -/
theorem upper_displayed_endpoint_payload {d : Nat} (entry : (Opening point).At d) :
    HEq.{1} (((relativeEnds declaredCode olderLift newerLift).lift true).apply ((toDeclared point).apply entry)).2
      (((displayedLine extendedDomain point).endpoint true).apply entry).2 := by
  rw [declared_endpoint_map, opened_endpoint_map point]
  exact upper_endpoint_payload point entry


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
