import CubicalSignatureKaposiKovacsDisplayedPathProductMethodMotive
import CubicalSignatureKaposiKovacsDisplayedUniversalWitness

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedProofMotive
  (ApplicationDisplay reflexiveChecked reflexivePredicate reflexive_predicate_at displayedPointedChange pulled_point_read eraseOpening opened)
open SignatureKaposiKovacsDisplayedProofMotiveNative (reflexiveBranch reflexive_operands)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedDomain extendedErase head opened_conversion reflexive_conversion extendedScope)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates promoteWitness universalBody apply_universal_body evaluate_universal_agrees promoted_recheck)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedTelescope (field_commutes)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source identityDomain expectedDisplayedCode identity_site_reads predicate_agreement code_matches
   liftAtByCode tryLiftAt tryLiftAtByCode tryLiftAtCompatible try_lift_at_by_code_exact)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open BasedIdentity (PointedFamily PointedMap)

universe u

noncomputable section

private theorem based_reflexivity_change {P Q : Context.{u}}
    {old : PointedFamily.{u+1,u+1} P} {next : PointedFamily.{u+1,u+1} Q}
    {change : Map Q P} (pointed : PointedMap next old change) :
    next.reflexivity.thenMap pointed.basedMap = change.thenMap old.reflexivity :=
  Map.equal_of_apply_eq fun entry => pointed.refl entry

private theorem recheck_evaluated {H : Host.{u}} {X Y : Scope.{u}} {P Q E : Context.{u}}
    {before : Map P X.total} {after : Map Q Y.total} (native : Map Y.total X.total)
    (shown : Map Q P) (square : shown.thenMap before = after.thenMap native) {first next : RawTerm}
    (previous : CheckedCode H before first) (checked : CheckedCode H after next)
    (reads : recheck native shown square previous next = some checked)
    (parameter : Map E Q) (member : Map E Russell.decoded.{u}.total)
    (oldFits : member.thenMap Russell.decoded.projection = (parameter.thenMap shown).thenMap (before.thenMap previous.code.name))
    (newFits : member.thenMap Russell.decoded.projection = parameter.thenMap (after.thenMap checked.code.name)) :
    checked.witness.apply parameter member newFits =
      previous.witness.apply (parameter.thenMap shown) member oldFits := by
  classical
  unfold recheck at reads
  split at reads
  · cases reads
  · split at reads
    · cases Option.some.inj reads
      rfl
    · cases reads

private theorem abstract_evaluated_change {P Q E : Context.{u}} (change : Map Q P)
    (oldName : Map P russellUniverse.{u}) (nextName : Map Q russellUniverse.{u})
    (oldPredicate : Map P (universalPredicates.{u}).family.total)
    (nextPredicate : Map Q (universalPredicates.{u}).family.total)
    (oldNames : oldPredicate.thenMap (universalPredicates.{u}).family.projection = oldName)
    (nextNames : nextPredicate.thenMap (universalPredicates.{u}).family.projection = nextName)
    (same : nextPredicate = change.thenMap oldPredicate)
    (parameter : Map E Q) (member : Map E Russell.decoded.{u}.total)
    (oldFits : member.thenMap Russell.decoded.projection = (parameter.thenMap change).thenMap oldName)
    (nextFits : member.thenMap Russell.decoded.projection = parameter.thenMap nextName) :
    (abstractWitness nextName (universalBody nextName nextPredicate nextNames)).apply parameter member nextFits =
      (abstractWitness oldName (universalBody oldName oldPredicate oldNames)).apply
        (parameter.thenMap change) member oldFits := by
  have left := apply_universal_body nextName nextPredicate nextNames parameter member nextFits
  have right := apply_universal_body oldName oldPredicate oldNames (parameter.thenMap change) member oldFits
  exact left.trans ((evaluate_universal_agrees (congrArg parameter.thenMap same) rfl _ _).trans right.symm)

variable (body : OpenedCode)

private abbrev earlierShown :=
  ApplicationDisplay.ofCode extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint) body

abbrev laterApplication :=
  ApplicationDisplay.ofCode (laterDomain body) (laterLift body) (laterMotiveBranch body)
    (later_opened_conversion body) (laterOpenedCode body)

private abbrev laterCompanion := reflexiveBranch (laterDomain body) (laterLift body) (laterHead body)

abbrev laterAlignment :=
  reflexive_operands (laterDomain body) (laterLift body) (laterHead body) rfl (later_opened_conversion body)
    (later_reflexive_conversion body)
    (SignatureKaposiKovacsDisplayedProofMotive.native_reflexive_proof (laterDomain body) (laterLift body))

/-- The method annotation obtained by specializing the actually
reopened displayed motive at the new reflexivity proof. -/
def laterReflexiveChecked : CheckedCode host (afterErase body) laterSourceCode :=
  reflexiveChecked (laterDomain body) (laterLift body) (laterMotiveBranch body)
    (later_opened_conversion body) (laterCompanion body) (later_reflexive_conversion body)
    (laterApplication body) (laterAlignment body)

private def methodPointedChange :=
  displayedPointedChange extendedDomain (laterDomain body) startingPoint (laterLift body) (methodPrefix body)
    (method_opening_ambient body) (method_opening_predicate body)
    (pulled_point_read extendedDomain (laterDomain body) startingPoint (laterLift body) (methodProjection body)
      (method_opening_point body) (methodPrefix body) (field_commutes (methodFamily body))) (method_opening_payload body)

theorem method_reflexivity_commutes :
    (displayedPointed (laterDomain body) (laterLift body)).reflexivity.thenMap (methodDisplayedOpening body) =
      (methodPrefix body).thenMap (displayedPointed extendedDomain startingPoint).reflexivity :=
  based_reflexivity_change (methodPointedChange body)

private theorem method_application_change :
    (laterApplication body).application = (methodDisplayedOpening body).thenMap (earlierShown body).application :=
  promoted_recheck (scope := opened extendedDomain startingPoint)
    (next := opened (laterDomain body) (laterLift body))
    (before := eraseOpening extendedDomain startingPoint) (after := eraseOpening (laterDomain body) (laterLift body))
    (methodNativeOpening body) (methodDisplayedOpening body) (method_opening_commutes body)
    body (laterOpenedCode body) (later_opened_code_reads body)

private abbrev earlierPredicate :=
  reflexivePredicate extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint) (earlierShown body)

private abbrev laterPredicate :=
  reflexivePredicate (laterDomain body) (laterLift body) (laterMotiveBranch body)
    (later_opened_conversion body) (laterApplication body)

theorem method_reflexive_predicate_change :
    laterPredicate body = (methodPrefix body).thenMap (earlierPredicate body) :=
  (congrArg (displayedPointed (laterDomain body) (laterLift body)).reflexivity.thenMap
    (method_application_change body)).trans
    (congrArg (fun map => map.thenMap (earlierShown body).application) (method_reflexivity_commutes body))

private abbrev earlierName := extendedErase.thenMap (methodCode body).code.name
private abbrev laterName := (afterErase body).thenMap (laterReflexiveChecked body).code.name
private abbrev revivedName := (afterErase body).thenMap (revivedMethod body).code.name

private theorem earlier_names : (earlierPredicate body).thenMap (universalPredicates.{0}).family.projection = earlierName body :=
  reflexive_predicate_at extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint)
    (reflexiveBranch extendedDomain startingPoint head) (reflexive_conversion startingPoint)
    (earlierShown body)
    (reflexive_operands extendedDomain startingPoint head rfl (opened_conversion startingPoint)
      (reflexive_conversion startingPoint) (SignatureKaposiKovacsDisplayedProofMotive.native_reflexive_proof extendedDomain startingPoint))

private theorem later_names : (laterPredicate body).thenMap (universalPredicates.{0}).family.projection = laterName body :=
  reflexive_predicate_at (laterDomain body) (laterLift body) (laterMotiveBranch body) (later_opened_conversion body)
    (laterCompanion body) (later_reflexive_conversion body) (laterApplication body) (laterAlignment body)

private theorem revived_name : (revivedMethod body).code.name =
    (methodProjection body).thenMap (methodCode body).code.name :=
  recheck_name (old := extendedScope) (new := afterMethod body)
    (over := extendedErase) (newOver := afterErase body)
    (methodProjection body) (methodPrefix body) (field_commutes (methodFamily body))
    (methodCode body) laterSourceCode (revived_method_reads body)

private theorem revived_name_projects : revivedName body = (methodPrefix body).thenMap (earlierName body) :=
  (congrArg (afterErase body).thenMap (revived_name body)).trans
    (congrArg (fun map => map.thenMap (methodCode body).code.name) (field_commutes (methodFamily body)).symm)

private theorem prior_fit {E : Context.{0}} (parameter : Map E (methodFamily body).total)
    (member : Map E Russell.decoded.{0}.total)
    (fits : member.thenMap Russell.decoded.projection = parameter.thenMap (revivedName body)) :
    member.thenMap Russell.decoded.projection = (parameter.thenMap (methodPrefix body)).thenMap (earlierName body) :=
  fits.trans (congrArg parameter.thenMap (revived_name_projects body))

/-- At any parameter and actual underlying method member, the later
reflexive annotation and the transported declaration choose exactly
the same displayed Russell code. -/
theorem later_method_predicate_agrees {E : Context.{0}} (parameter : Map E (methodFamily body).total)
    (member : Map E Russell.decoded.{0}.total)
    (laterFits : member.thenMap Russell.decoded.projection = parameter.thenMap (laterName body))
    (revivedFits : member.thenMap Russell.decoded.projection = parameter.thenMap (revivedName body)) :
    (laterReflexiveChecked body).witness.apply parameter member laterFits =
      (revivedMethod body).witness.apply parameter member revivedFits := by
  have specializes : (laterReflexiveChecked body).witness.apply parameter member laterFits =
      (methodCode body).witness.apply (parameter.thenMap (methodPrefix body)) member (prior_fit body parameter member revivedFits) :=
    abstract_evaluated_change (methodPrefix body) (earlierName body) (laterName body)
      (earlierPredicate body) (laterPredicate body) (earlier_names body) (later_names body)
      (method_reflexive_predicate_change body) parameter member (prior_fit body parameter member revivedFits) laterFits
  have revived := recheck_evaluated (X := extendedScope) (Y := afterMethod body)
    (before := extendedErase) (after := afterErase body)
    (methodProjection body) (methodPrefix body) (field_commutes (methodFamily body))
    (methodCode body) (revivedMethod body) (revived_method_reads body)
    parameter member (prior_fit body parameter member revivedFits) revivedFits
  exact specializes.trans revived.symm

section SelectedMember

variable {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {erase : Map P scope.total}
  {type raw : RawTerm} {annotation : CheckedCode H erase type} {reading : Reading H erase raw}
  (source : Source reading annotation.code (Map.identityMap scope.total))

private abbrev expectedSite := memberInPrefix erase annotation.code source.member

private theorem expected_parameter :
    (expectedSite source).thenMap (identityDomain annotation).parameters = Map.identityMap P :=
  Map.equal_of_apply_eq (memberInPrefix_parameter erase annotation.code source.member)

private theorem expected_member :
    (expectedSite source).thenMap (identityDomain annotation).universal = reading.universal :=
  (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap annotation.code.name).value)
    (identity_site_reads source)).trans source.universal_read

include source in
private theorem expected_fits :
    reading.universal.thenMap Russell.decoded.projection = (Map.identityMap P).thenMap (erase.thenMap annotation.code.name) :=
  (congrArg (fun map => map.thenMap Russell.decoded.projection) (expected_member source).symm).trans
    ((congrArg (expectedSite source).thenMap (identityDomain annotation).universal_over).trans
      (congrArg (fun map => map.thenMap (erase.thenMap annotation.code.name)) (expected_parameter source)))

private theorem expected_evaluated :
    expectedDisplayedCode source = annotation.witness.apply (Map.identityMap P) reading.universal (expected_fits source) :=
  ((identityDomain annotation).witness.apply_substitute (expectedSite source)
    (identityDomain annotation).parameters (identityDomain annotation).universal (identityDomain annotation).universal_over).symm.trans
    (predicate_agreement annotation.witness annotation.witness
      ((expectedSite source).thenMap (identityDomain annotation).parameters) (Map.identityMap P)
      ((expectedSite source).thenMap (identityDomain annotation).universal) reading.universal
      (congrArg (PredicateAt.ofWitness annotation.witness) (expected_parameter source))
      (expected_member source) (congrArg (expectedSite source).thenMap (identityDomain annotation).universal_over) (expected_fits source))

end SelectedMember

private def priorMethodSource : Source (methodReading body) (revivedMethod body).code (Map.identityMap (afterMethod body).total) :=
  ⟨(revived_name body).symm⟩

private theorem later_method_code_name : (revivedMethod body).code = (laterReflexiveChecked body).code :=
  Option.some.inj ((revivedMethod body).checked.symm.trans (laterReflexiveChecked body).checked)

private def laterMethodSource : Source (methodReading body) (laterReflexiveChecked body).code (Map.identityMap (afterMethod body).total) :=
  ⟨(priorMethodSource body).conversion.trans (congrArg Term.name (later_method_code_name body))⟩

private theorem prior_reading_code : expectedDisplayedCode (priorMethodSource body) = (methodReading body).displayedCode :=
  code_matches (identityDomain (revivedMethod body)) (priorMethodSource body) (expectedSite (priorMethodSource body))
    (identity_site_reads (priorMethodSource body))
    ((congrArg (PredicateAt.ofWitness (revivedMethod body).witness) (expected_parameter (priorMethodSource body))).trans
      ((revived_predicate body).trans (method_coordinates body).symm))

theorem later_method_displayed_code :
    (methodReading body).displayedCode = expectedDisplayedCode (laterMethodSource body) := by
  have specializes := later_method_predicate_agrees body (Map.identityMap (methodFamily body).total)
    (methodReading body).universal (expected_fits (laterMethodSource body)) (expected_fits (priorMethodSource body))
  exact (prior_reading_code body).symm.trans ((expected_evaluated (priorMethodSource body)).trans
    (specializes.symm.trans (expected_evaluated (laterMethodSource body)).symm))

/-- The displayed method comes from the actual last installed field.
Comparison uses exact evaluation of its type at that member. -/
def laterMethodLift : LiftedMember (afterErase body) (laterReflexiveChecked body).code
    (laterReflexiveChecked body).witness host (.variable 0) :=
  liftAtByCode (laterMethodSource body) (later_method_displayed_code body)

theorem later_method_lift_reads :
    tryLiftAtByCode (laterReflexiveChecked body) (methodReading body) = some (laterMethodLift body) :=
  try_lift_at_by_code_exact (laterMethodSource body) (later_method_displayed_code body)

theorem later_method_accepts :
    (tryLiftAtCompatible (laterReflexiveChecked body) (methodReading body)).isSome := by
  unfold tryLiftAtCompatible
  cases found : tryLiftAt (laterReflexiveChecked body) (methodReading body) with
  | none => rw [Option.orElse_none, later_method_lift_reads]; rfl
  | some result => rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
