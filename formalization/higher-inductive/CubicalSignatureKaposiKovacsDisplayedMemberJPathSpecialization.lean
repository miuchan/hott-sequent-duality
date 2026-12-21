import CubicalSignatureKaposiKovacsDisplayedMemberJPathKernel

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJPathSpecialization

open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening parameter)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint domainInMotive)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (domain call)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (innerStart nestedCall nested_call_argument)
open SignatureKaposiKovacsDisplayedMemberJDisplaySpecialization (memberDisplayedChange displayed_member_at_reflexivity)

noncomputable section

private abbrev E := displayedOpening domain chosenPoint

set_option maxHeartbeats 950000 in
/-- The displayed change preserves the actual bound proof at every
opened valuation. -/
theorem member_argument_change :
    nestedCall.argument.thenMap memberDisplayedChange.basedMap = Map.identityMap E := by
  obtain ⟨path, kept, selected⟩ := nested_call_argument
  have specific : nestedCall.argument = canonicalArgument path := selected
  have projected := based_transport_to_identity
    (first := displayedPointed domainInMotive innerStart) (last := displayedPointed domain chosenPoint)
    (change := parameter domain chosenPoint) memberDisplayedChange
    (canonicalArgument path) (fun _ => rfl) (@canonical_lifted_path_at path kept)
  exact (congrArg (fun original => original.thenMap memberDisplayedChange.basedMap) specific).trans projected

theorem member_argument_specialization :
    ((displayedPointed domain chosenPoint).reflexivity.thenMap nestedCall.argument).thenMap memberDisplayedChange.basedMap =
      (call chosenPoint).argument :=
  congrArg (displayedPointed domain chosenPoint).reflexivity.thenMap member_argument_change

/-- The displayed value of the actual inner J specializes to the
displayed value of the written original reflexive J. -/
theorem displayed_member_specialization :
    (displayedPointed domain chosenPoint).reflexivity.thenMap nestedCall.reading.displayedValue =
      (call chosenPoint).reading.displayedValue :=
  displayed_member_at_reflexivity member_argument_specialization

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJPathSpecialization
