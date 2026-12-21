import CubicalSignatureKaposiKovacsDisplayedPathProductSelectedSite
import CubicalSignatureKaposiKovacsDisplayedPathProductAmbientExample
import CubicalSignatureKaposiKovacsDisplayedPathOverPayload
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host domain)
open SignatureKaposiKovacsDisplayedPathProduct (opened)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain)
open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening displayedLine selectedProofLine proofFrame
  proof_selected_parameter proof_selected_endpoint)
open SignatureKaposiKovacsDisplayedRules (overLine)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember relativeEnds relativeProof relativeAmbient predicate selected_relative_site selected_relative_endpoint)
open SignatureKaposiKovacsDisplayedDerivedJ (pointPredicate)
open SignatureKaposiKovacsDisplayedPathOverChange (equal_with_endpoint_payload classify_relative)
open BoundSides (CubeSub)

noncomputable section

set_option maxHeartbeats 2300000

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

abbrev MotiveDisplay := displayedOpening extendedDomain point

private abbrev declaredOrdinary := relativeAmbient declaredErase declaredCode.code
private abbrev openedOrdinary := relativeAmbient extendedErase extendedDomain.code

private theorem declared_ambient_change : declaredOrdinary.reindex (toDeclared point) = sharedAmbient point :=
  SignatureKaposiKovacsDisplayedSmallIdentity.relative_ambient_names declaredErase (sharedErase point)
    declaredCode.code extendedDomain.code (toDeclared point) (declared_ambient_name point)

private theorem opened_ambient_change : openedOrdinary.reindex (toOpened point) = sharedAmbient point :=
  SignatureKaposiKovacsDisplayedSmallIdentity.relative_ambient_names extendedErase (sharedErase point)
    extendedDomain.code extendedDomain.code (toOpened point) rfl

private abbrev OldArgumentContext := opened oldParameters domain.witness

theorem declared_selected_endpoint (side : Bool) : (leftLine point).endpoint side =
    (toDeclared point).thenMap ((relativeEnds binderCode olderLift newerLift).lift side) := by
  unfold leftLine
  exact @selected_relative_endpoint.{0} host oldScope OldArgumentContext oldErase (.variable 2) (.variable 1) (.variable 0)
    binderCode olderLift newerLift (MotiveDisplay point) (proofAtField point) (toDeclared point)
    (proof_at_field_parameter point) side

private theorem declared_selected_parameter {d : Nat} (entry : (MotiveDisplay point).At d) :
    ((leftLine point).line entry).1 = (toDeclared point).apply ((MotiveDisplay point).restrict entry CubeSub.weaken) :=
  declared_selected_site point (d := d) entry

private theorem opened_selected_parameter {d : Nat} (entry : (MotiveDisplay point).At d) :
    ((selectedProofLine extendedDomain point).line entry).1 = (toOpened point).apply ((MotiveDisplay point).restrict entry CubeSub.weaken) :=
  (proof_selected_parameter extendedDomain point entry).trans ((toOpened point).natural entry CubeSub.weaken)

abbrev EndpointsAgree := ∀ {d : Nat} (entry : (MotiveDisplay point).At d) (side : Bool),
  HEq (((relativeEnds binderCode olderLift newerLift).lift side).apply ((toDeclared point).apply entry)).2
    (((displayedLine extendedDomain point).endpoint side).apply entry).2

attribute [local irreducible] leftLine proofAtField

/-- The common ambient pullback identifies the chosen path predicate
using the original whole cube and the two actual endpoint reads. -/
theorem displayed_proof_comparison (endpoints : EndpointsAgree point)
    (whole : ∀ {d : Nat} (entry : (MotiveDisplay point).At d),
      (Russell.classifyTotal openedOrdinary).value.apply ((selectedProofLine extendedDomain point).line entry) =
      (Russell.classifyTotal declaredOrdinary).value.apply ((leftLine point).line entry)) :
    SmallDisplayedPaths.fibrant (predicate binderCode) (leftLine point) =
      SmallDisplayedPaths.fibrant (pointPredicate extendedDomain) (selectedProofLine extendedDomain point) := by
  let left := leftLine point
  let right := selectedProofLine extendedDomain point
  let site {d : Nat} (entry : (MotiveDisplay point).At d) := (MotiveDisplay point).restrict entry CubeSub.weaken
  refine equal_with_endpoint_payload declaredOrdinary openedOrdinary (sharedAmbient point) (toDeclared point) (toOpened point)
    (declared_ambient_change point) (opened_ambient_change point)
    (predicate binderCode) (pointPredicate extendedDomain) (sharedPredicate point)
    (shared_declared_predicate point) (shared_opened_predicate point) left right site
    (restrict_weaken_lift (MotiveDisplay point)) (declared_selected_parameter point)
    (opened_selected_parameter point) whole ?_
  intro d entry side
  change HEq (((leftLine point).endpoint side).apply entry).2 (((selectedProofLine extendedDomain point).endpoint side).apply entry).2
  rw (config := { transparency := .default }) [declared_selected_endpoint point side,
    proof_selected_endpoint extendedDomain point side]
  exact endpoints entry side

theorem strict_proof_match_of_cube (endpoints : EndpointsAgree point)
    (whole : ∀ {d : Nat} (entry : (MotiveDisplay point).At d),
      (Russell.classifyTotal openedOrdinary).value.apply ((selectedProofLine extendedDomain point).line entry) =
      (Russell.classifyTotal declaredOrdinary).value.apply ((leftLine point).line entry)) :
    StrictProofMatch point := by
  have compact := (selected_path_family point).trans
    ((displayed_proof_comparison point endpoints whole).trans ((proofFrame extendedDomain point).selected_family).symm)
  exact (Russell.classify_decodeFibrant _).symm.trans
    ((congrArg Fibrant.classify compact).trans (Russell.classify_decodeFibrant _))

theorem complete_cube_comparison {d : Nat} (entry : (MotiveDisplay point).At d) :
    (Russell.classifyTotal openedOrdinary).value.apply ((selectedProofLine extendedDomain point).line entry) =
      (Russell.classifyTotal declaredOrdinary).value.apply ((leftLine point).line entry) := by
  let old := (leftLine point).line entry
  let next := (selectedProofLine extendedDomain point).line entry
  have right := congrArg (fun f : Map openedOrdinary.family.total Russell.decoded.{0}.total => f.apply next)
    (classify_relative extendedDomain.code.name extendedErase)
  have left := congrArg (fun f : Map declaredOrdinary.family.total Russell.decoded.{0}.total => f.apply old)
    (classify_relative declaredCode.code.name declaredErase)
  refine right.trans ?_
  refine (same_native_whole point entry).symm.trans ?_
  exact left.symm

theorem strict_proof_match_of_endpoints (endpoints : EndpointsAgree point) : StrictProofMatch point :=
  strict_proof_match_of_cube point endpoints (complete_cube_comparison point)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
