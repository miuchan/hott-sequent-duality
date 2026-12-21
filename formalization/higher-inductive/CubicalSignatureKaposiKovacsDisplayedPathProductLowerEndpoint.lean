import CubicalSignatureKaposiKovacsDisplayedPathProductAmbientExample
import CubicalSignatureKaposiKovacsDisplayedMemberPayload

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous domain erase observedPoint)
open SignatureKaposiKovacsDisplayedPathProduct (prior binder_square)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain extendedPoint field fieldType)
open SignatureKaposiKovacsDisplayedTelescope (fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening displayedLine)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeEnds)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt try_lift_payload)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)

noncomputable section

private theorem inherited_payload {H : Host.{0}} {old next : Scope.{0}} {P Q : Context.{0}}
    {original : Map P old.total} {shifted : Map Q next.total} {slot : Nat} {type : RawTerm}
    (reading : Reading H original (.variable slot)) (weakening : ScopeWeakening old next)
    (base : Map Q P) (square : base.thenMap original = shifted.thenMap weakening.map)
    (annotation : CheckedCode H shifted type)
    (selected : LiftedMember shifted annotation.code annotation.witness H (.variable (slot + weakening.offset)))
    (accepts : tryLiftAt annotation (reading.weakenVariable weakening base square) = some selected)
    {d : Nat} (entry : Q.At d) :
    HEq (selected.lift.apply entry).2 (reading.displayed.apply (base.apply entry)).2 :=
  (try_lift_payload (reading.weakenVariable weakening base square) annotation accepts (d := d) entry).trans
    (reading.weakened_displayed_payload weakening base square (d := d) entry)

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

private abbrev Declared := SignatureKaposiKovacsDisplayedPathProduct.opened declaredArguments domain.witness

private def declaredSelection : Map (displayedOpening extendedDomain point) Declared := toDeclared point
private def openedParent := (toOpened point).thenMap (fieldPrefix field.family)

private theorem common_parent :
    (declaredSelection point).thenMap (prior declaredArguments domain.witness) = openedParent point :=
  declared_prefix point

private def declaredOccurrence := observedPoint.weakenVariable (ScopeWeakening.decoded previous domain.code)
  (prior declaredArguments domain.witness) (binder_square declaredArguments domain.witness)

private theorem declared_occurrence_selected : tryLiftAt declaredCode declaredOccurrence = some olderLift :=
  olderLift_selected

private theorem declared_lift_payload {d : Nat} (entry : Declared.At d) :
    HEq (olderLift.lift.apply entry).2 (declaredOccurrence.displayed.apply entry).2 :=
  try_lift_payload declaredOccurrence declaredCode declared_occurrence_selected (d := d) entry

private theorem declared_occurrence_payload {d : Nat} (entry : Declared.At d) :
    HEq (declaredOccurrence.displayed.apply entry).2
      (observedPoint.displayed.apply ((prior declaredArguments domain.witness).apply entry)).2 :=
  observedPoint.weakened_displayed_payload (ScopeWeakening.decoded previous domain.code)
    (prior declaredArguments domain.witness) (binder_square declaredArguments domain.witness) (d := d) entry

private theorem declared_read_payload {d : Nat} (entry : Declared.At d) :
    HEq (olderLift.lift.apply entry).2
      (observedPoint.displayed.apply ((prior declaredArguments domain.witness).apply entry)).2 :=
  (declared_lift_payload (d := d) entry).trans (declared_occurrence_payload (d := d) entry)

private theorem inherited_at_map {H : Host.{0}} {scope : Scope.{0}} {P Q X : Context.{0}}
    {B : Context.{0}} {over : Map P scope.total} {raw : RawTerm} {F : Fibrant.{1,0} B}
    (member : Reading H over raw) (site : Map X Q) (base : Map Q P) (endpoint : Map Q F.family.total)
    (payload : ∀ {d : Nat} (entry : Q.At d), HEq (endpoint.apply entry).2
      (member.displayed.apply (base.apply entry)).2) {d : Nat} (entry : X.At d) :
    HEq (endpoint.apply (site.apply entry)).2 (member.displayed.apply ((site.thenMap base).apply entry)).2 :=
  payload (site.apply entry)

section
attribute [local irreducible] observedPoint olderLift declaredSelection

private theorem declared_lower_payload {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    HEq (olderLift.lift.apply ((declaredSelection point).apply entry)).2
      (observedPoint.displayed.apply (((declaredSelection point).thenMap (prior declaredArguments domain.witness)).apply entry)).2 :=
  inherited_at_map observedPoint (declaredSelection point) (prior declaredArguments domain.witness)
    olderLift.lift @declared_read_payload (d := d) entry
end

private theorem opened_lower_payload (pointAccepted : tryLiftAt extendedDomain extendedPoint = some point)
    {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    HEq (point.lift.apply ((toOpened point).apply entry)).2
      (observedPoint.displayed.apply ((openedParent point).apply entry)).2 :=
  inherited_payload observedPoint (ScopeWeakening.bind previous fieldType)
    (fieldPrefix field.family) (field_commutes field.family) extendedDomain point pointAccepted
    (d := d) ((toOpened point).apply entry)

private theorem equal_parent_payload {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    HEq (observedPoint.displayed.apply (((declaredSelection point).thenMap (prior declaredArguments domain.witness)).apply entry)).2
      (observedPoint.displayed.apply ((openedParent point).apply entry)).2 := by
  rw [common_parent point]

/-- The start of the declared dependent proof and the start of the
opened motive have the same displayed fibre, both read from the
original point in the accepted prefix. -/
theorem lower_endpoint_payload (pointAccepted : tryLiftAt extendedDomain extendedPoint = some point)
    {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    HEq (((relativeEnds declaredCode olderLift newerLift).lift false).apply ((toDeclared point).apply entry)).2
      (((displayedLine extendedDomain point).endpoint false).apply entry).2 := by
  refine (declared_lower_payload point (d := d) entry).trans ?_
  refine (equal_parent_payload point (d := d) entry).trans ?_
  exact (opened_lower_payload point pointAccepted (d := d) entry).symm

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
