import CubicalSignatureKaposiKovacsDisplayedPathProductMethod
import CubicalSignatureKaposiKovacsDisplayedNativeOpeningChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain extendedPoint)
open SignatureKaposiKovacsDisplayedTelescope (fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity (weakened_predicate_at)
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed)
open SignatureKaposiKovacsDisplayedProofMotive (nativePointedChange displayedOpeningChange opened_change_commutes
  pulled_point_read eraseOpening originalRead)
open SignatureKaposiKovacsDisplayedRecursiveArgument (try_lift_payload)

noncomputable section

set_option maxHeartbeats 2000000

variable (body : OpenedCode)

abbrev methodPrefix := fieldPrefix (methodFamily body)
abbrev methodProjection := baseProjection (formation body)

theorem method_opening_type : (methodProjection body).thenMap extendedDomain.code.name = (laterDomain body).code.name :=
  (later_domain_name body).symm

theorem method_opening_ambient : (methodPrefix body).thenMap (extendedErase.thenMap extendedDomain.code.name) =
    (afterErase body).thenMap (laterDomain body).code.name :=
  (congrArg (fun map => map.thenMap extendedDomain.code.name) (field_commutes (methodFamily body))).trans
    (congrArg (afterErase body).thenMap (method_opening_type body))

theorem method_opening_predicate : PredicateAt.ofWitness extendedDomain.witness (methodPrefix body) =
    PredicateAt.ofWitness (laterDomain body).witness (Map.identityMap _) :=
  (weakened_predicate_at extendedDomain (scopeWeakening body) (methodPrefix body)
    (field_commutes (methodFamily body)) (Map.identityMap _)).symm

theorem method_opening_point : (laterLift body).member.term.name.thenMap (originalRead (laterDomain body).code.name) =
    ((methodProjection body).thenMap startingPoint.member.term.name).thenMap (originalRead extendedDomain.code.name) :=
  later_point_native body

theorem method_opening_payload {d : Nat} (entry : (methodFamily body).total.At d) :
    HEq ((laterLift body).lift.apply entry).2 (startingPoint.lift.apply ((methodPrefix body).apply entry)).2 := by
  let earlier := (methodPrefix body).apply entry
  have source := try_lift_payload extendedPoint extendedDomain starting_point_reads earlier
  have target := try_lift_payload (laterPoint body) (laterDomain body) (later_lift_reads body) entry
  have kept := extendedPoint.weakened_displayed_payload (scopeWeakening body) (methodPrefix body)
    (field_commutes (methodFamily body)) entry
  exact target.trans (kept.trans source.symm)

def methodNativeOpening :=
  (nativePointedChange extendedDomain (laterDomain body) startingPoint (laterLift body) (methodProjection body)
    (method_opening_type body) (method_opening_point body)).basedMap

def methodDisplayedOpening :=
  displayedOpeningChange extendedDomain (laterDomain body) startingPoint (laterLift body) (methodPrefix body)
    (method_opening_ambient body) (method_opening_predicate body)
    (pulled_point_read extendedDomain (laterDomain body) startingPoint (laterLift body) (methodProjection body)
      (method_opening_point body) (methodPrefix body) (field_commutes (methodFamily body))) (method_opening_payload body)

/-- The actual method declaration preserves both opened contexts and
their erasure square. Its projection keeps the complete bound proof. -/
theorem method_opening_commutes : (methodDisplayedOpening body).thenMap (eraseOpening extendedDomain startingPoint) =
    (eraseOpening (laterDomain body) (laterLift body)).thenMap (methodNativeOpening body) :=
  opened_change_commutes extendedDomain (laterDomain body) startingPoint (laterLift body) (methodProjection body)
    (method_opening_type body) (method_opening_point body) (methodPrefix body) (field_commutes (methodFamily body))
    (method_opening_ambient body) (method_opening_predicate body) (method_opening_payload body)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
