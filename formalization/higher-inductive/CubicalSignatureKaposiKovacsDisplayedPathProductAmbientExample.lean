import CubicalSignatureKaposiKovacsDisplayedPathProductMotiveExample
import CubicalSignatureKaposiKovacsDisplayedIdentityChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous domain)
open SignatureKaposiKovacsDisplayedPathProduct (entered coordinates prior codeAtBinder binder_square)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain extendedScope field pathCode fieldType)
open SignatureKaposiKovacsDisplayedProofMotive (parameter displayedOpening)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedDerivedJ (pointPredicate)

noncomputable section

set_option maxHeartbeats 2200000

abbrev declaredArguments := coordinates domain pathCode
abbrev declaredErase := entered domain pathCode
abbrev declaredCode := codeAtBinder domain declaredArguments

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

abbrev toDeclared := (firstLift point).name
abbrev toOpened := parameter extendedDomain point

theorem declared_prefix : (toDeclared point).thenMap (prior declaredArguments domain.witness) =
    (toOpened point).thenMap (fieldPrefix field.family) :=
  left_parameter point

abbrev sharedErase : Map (displayedOpening extendedDomain point) extendedScope.total :=
  (toOpened point).thenMap extendedErase

abbrev sharedWitness : CodeWitness ((sharedErase point).thenMap extendedDomain.code.name) :=
  extendedDomain.witness.reindex (toOpened point)

theorem declared_predicate_name :
    PredicateAt.ofWitness declaredCode.witness (toDeclared point) =
      PredicateAt.ofWitness (sharedWitness point) (Map.identityMap _) := by
  let native := ScopeWeakening.decoded previous domain.code
  let display := prior declaredArguments domain.witness
  have left : PredicateAt.ofWitness declaredCode.witness (toDeclared point) =
      PredicateAt.ofWitness domain.witness ((toDeclared point).thenMap display) :=
    weakened_predicate_at domain native display (binder_square declaredArguments domain.witness) (toDeclared point)
  have right : PredicateAt.ofWitness (sharedWitness point) (Map.identityMap _) =
      PredicateAt.ofWitness domain.witness ((toOpened point).thenMap (fieldPrefix field.family)) :=
    weakened_predicate_at domain (ScopeWeakening.bind previous fieldType) (fieldPrefix field.family)
      (field_commutes field.family) (toOpened point)
  exact left.trans ((congrArg (PredicateAt.ofWitness domain.witness) (declared_prefix point)).trans right.symm)

theorem declared_ambient_name :
    (toDeclared point).thenMap (declaredErase.thenMap declaredCode.code.name) =
      (sharedErase point).thenMap extendedDomain.code.name :=
  (predicate_native_name declaredCode.witness (toDeclared point)).symm.trans
    ((congrArg predicateNativeName (declared_predicate_name point)).trans
      (predicate_native_name (sharedWitness point) (Map.identityMap _)))

abbrev sharedAmbient := relativeAmbient (sharedErase point) extendedDomain.code
abbrev sharedPredicate := relativePredicate (sharedErase point) extendedDomain.code (sharedWitness point)

def sharedToDeclared : Map (sharedAmbient point).family.total (relativeAmbient declaredErase declaredCode.code).family.total :=
  (relative_ambient_map declaredErase (sharedErase point) declaredCode.code extendedDomain.code
    (toDeclared point) (declared_ambient_name point)).value

def sharedToOpened : Map (sharedAmbient point).family.total (relativeAmbient extendedErase extendedDomain.code).family.total :=
  (relative_ambient_map extendedErase (sharedErase point) extendedDomain.code extendedDomain.code (toOpened point) rfl).value

theorem shared_declared_predicate :
    (relativePredicate declaredErase declaredCode.code declaredCode.witness).reindex (sharedToDeclared point) =
      sharedPredicate point :=
  relative_named_predicate declaredErase (sharedErase point) declaredCode.code extendedDomain.code
    (toDeclared point) (declared_ambient_name point) declaredCode.witness (sharedWitness point) (declared_predicate_name point)

theorem shared_opened_predicate : (pointPredicate extendedDomain).reindex (sharedToOpened point) = sharedPredicate point :=
  relative_named_predicate extendedErase (sharedErase point) extendedDomain.code extendedDomain.code
    (toOpened point) rfl extendedDomain.witness (sharedWitness point) rfl

theorem shared_declared_reads : (sharedToDeclared point).thenMap (readRelativeMember declaredErase declaredCode.code) =
    readRelativeMember (sharedErase point) extendedDomain.code :=
  ambient_member_exact declaredErase (sharedErase point) declaredCode.code extendedDomain.code
    (toDeclared point) (declared_ambient_name point)

theorem shared_opened_reads : (sharedToOpened point).thenMap (readRelativeMember extendedErase extendedDomain.code) =
    readRelativeMember (sharedErase point) extendedDomain.code :=
  ambient_member_exact extendedErase (sharedErase point) extendedDomain.code extendedDomain.code (toOpened point) rfl


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
