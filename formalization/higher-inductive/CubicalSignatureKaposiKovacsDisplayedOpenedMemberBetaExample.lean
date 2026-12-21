import CubicalSignatureKaposiKovacsDisplayedOpenedMemberBeta
import CubicalSignatureKaposiKovacsDisplayedMemberJPathSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaExample

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous state)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization (outerBetaSource)
open SignatureKaposiKovacsDisplayedOpenedMemberBeta
  (checkedOuterBeta opened_member_beta_reads opened_member_beta_native opened_member_beta_faces)
open SignatureKaposiKovacsDisplayedOpenedMemberBetaReplay (scoped_outer_beta)
open SignatureKaposiKovacsDisplayedMemberJPathSpecialization (displayed_member_specialization)

noncomputable section

abbrev selected := checkedOuterBeta displayed_member_specialization

/-- The written outer member beta returns the whole computation
using the actual nested motive and actual selected inner method. -/
theorem default_outer_beta_reads :
    state.accepted.memberExpression outerBetaSource = some selected.beta :=
  opened_member_beta_reads displayed_member_specialization

theorem scoped_outer_beta_reads (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (depth+1+1) state.accepted.scopedReader
      outerBetaSource = some selected.beta :=
  scoped_outer_beta depth selected

theorem outer_beta_native :
    RawTerm.elaborate host previous outerBetaSource = some selected.beta.lexical :=
  opened_member_beta_native displayed_member_specialization

/-- The selected computation recovers both signed faces. -/
abbrev outer_beta_faces {d : Nat} :=
  @opened_member_beta_faces displayed_member_specialization d

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedMemberBetaExample
