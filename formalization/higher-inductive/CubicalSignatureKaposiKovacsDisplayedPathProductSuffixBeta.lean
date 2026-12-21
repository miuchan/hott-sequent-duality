import CubicalSignatureKaposiKovacsDisplayedPathProductSuffixExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedDomain head opened_conversion reflexive_conversion)
open SignatureKaposiKovacsDisplayedPathProductMethod
open SignatureKaposiKovacsDisplayedProofMotive
  (ApplicationDisplay motiveSource reflexiveSource native_reflexive_code native_reflexive_proof
    nativePointedChange reflexiveChecked reflexivePredicate reflexive_predicate_at
    motive_reads motive_at_reflexivity originalRead readProofBetaWith readProofBetaWith_accepts)
open SignatureKaposiKovacsDisplayedProofMotiveNative (reflexiveBranch reflexive_operands proof_domain_specialization)
open SignatureKaposiKovacsDisplayedSmallIdentity (identity)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)

noncomputable section

variable (body : OpenedCode)

abbrev suffixCompanion := reflexiveBranch (suffixDomain body) (suffixLift body) (suffixHead body)

theorem suffix_reflexive_conversion :
    host.identity.converts (identity (suffixDomain body) (suffixLift body) (suffixLift body)).code (suffixCompanion body).target :=
  (native_reflexive_code (suffixDomain body) (suffixLift body)).symm.trans
    ((congrArg (binder (suffixDomain body) (suffixLift body)).refl.thenMap (suffix_opened_conversion body)).trans
      (proof_domain_specialization (suffixDomain body) (suffixLift body) (suffixHead body) rfl))

abbrev suffixApplication := ApplicationDisplay.ofCode (suffixDomain body) (suffixLift body) (suffixMotiveBranch body)
  (suffix_opened_conversion body) (suffixOpenedCode body)

abbrev suffixAlignment := reflexive_operands (suffixDomain body) (suffixLift body) (suffixHead body) rfl
  (suffix_opened_conversion body) (suffix_reflexive_conversion body)
  (native_reflexive_proof (suffixDomain body) (suffixLift body))

abbrev suffixReflexiveSource : RawTerm := reflexiveSource 2 (.variable 4) (.variable 3)

def suffixReflexiveChecked : CheckedCode host (suffixErase body) suffixReflexiveSource :=
  reflexiveChecked (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body)
    (suffixCompanion body) (suffix_reflexive_conversion body) (suffixApplication body) (suffixAlignment body)

private abbrev earlierBinder := binder extendedDomain startingPoint
private abbrev newBinder := binder (suffixDomain body) (suffixLift body)
private abbrev earlierBranch := priorMotiveBranch
private abbrev earlierCompanion := reflexiveBranch extendedDomain startingPoint head
private abbrev earlierAlignment := reflexive_operands extendedDomain startingPoint head rfl (opened_conversion startingPoint)
  (reflexive_conversion startingPoint) (native_reflexive_proof extendedDomain startingPoint)

private theorem original_specializes :
    earlierBinder.refl.thenMap body.code.name = (methodCode body).code.name :=
  (congrArg earlierBinder.refl.thenMap
    (congrArg Term.name (Option.some.inj (body.checked.symm.trans
      (motive_reads extendedDomain startingPoint earlierBranch (opened_conversion startingPoint)))))).trans
    (motive_at_reflexivity extendedDomain startingPoint earlierBranch (opened_conversion startingPoint)
      earlierCompanion (reflexive_conversion startingPoint) earlierAlignment)

private theorem opened_reflexivity :
    (newBinder body).refl.thenMap (suffixNativeOpening body) =
      (suffixFromOriginal body).thenMap earlierBinder.refl := by
  let change := nativePointedChange extendedDomain (suffixDomain body) startingPoint (suffixLift body)
    (suffixFromOriginal body) (suffix_record_compatible body).code (suffix_record_compatible body).nativePoint
  exact Map.equal_of_apply_eq fun entry => change.refl entry

/-- The method code after the extra universe declaration is the
actual shifted reflexive application, with its original native name
pulled along the two declaration projections. -/
theorem suffix_result_name :
    (suffixReflexiveChecked body).code.name = (suffixFromOriginal body).thenMap (methodCode body).code.name :=
  (motive_at_reflexivity (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body)
    (suffixCompanion body) (suffix_reflexive_conversion body) (suffixAlignment body)).symm.trans
      ((congrArg (newBinder body).refl.thenMap (suffix_motive_name body)).trans
        ((congrArg (fun map => map.thenMap body.code.name) (opened_reflexivity body)).trans
          (congrArg (suffixFromOriginal body).thenMap (original_specializes body))))

open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates apply_universal_body evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source identityDomain identity_site_reads expectedDisplayedCode predicate_agreement)

private abbrev afterMethodPredicate :=
  reflexivePredicate (laterDomain body) (laterLift body) (laterMotiveBranch body)
    (later_opened_conversion body) (laterApplication body)

abbrev suffixPredicate :=
  reflexivePredicate (suffixDomain body) (suffixLift body) (suffixMotiveBranch body)
    (suffix_opened_conversion body) (suffixApplication body)

theorem suffix_reflexive_predicate :
    suffixPredicate body = (suffixPrefix body).thenMap (afterMethodPredicate body) :=
  ((methodMotive body).recheckOpened_at_reflexivity (suffixDomain body) (suffixLift body)
    (suffixFromOriginal body) (suffixShownFromOriginal body) (suffix_prefix_square body) (suffix_record_compatible body)
    (suffix_code_rechecked body)).trans
    (congrArg (suffixPrefix body).thenMap (method_reflexive_predicate_change body).symm)

private abbrev suffixResultName := (suffixErase body).thenMap (suffixReflexiveChecked body).code.name
private abbrev afterMethodName := (afterErase body).thenMap (laterReflexiveChecked body).code.name
private abbrev revivedName := (afterErase body).thenMap (revivedMethod body).code.name

private theorem suffix_names :
    (suffixPredicate body).thenMap (universalPredicates.{0}).family.projection = suffixResultName body :=
  reflexive_predicate_at (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body)
    (suffixCompanion body) (suffix_reflexive_conversion body) (suffixApplication body) (suffixAlignment body)

private theorem after_method_names :
    (afterMethodPredicate body).thenMap (universalPredicates.{0}).family.projection = afterMethodName body :=
  reflexive_predicate_at (laterDomain body) (laterLift body) (laterMotiveBranch body) (later_opened_conversion body)
    (reflexiveBranch (laterDomain body) (laterLift body) (laterHead body)) (later_reflexive_conversion body) (laterApplication body) (laterAlignment body)

private theorem revived_name :
    afterMethodName body = revivedName body :=
  congrArg (afterErase body).thenMap (congrArg Term.name
    (Option.some.inj ((laterReflexiveChecked body).checked.symm.trans (revivedMethod body).checked)))

theorem suffix_method_type_lifts :
    suffixResultName body = (suffixPrefix body).thenMap (afterMethodName body) :=
  (suffix_names body).symm.trans
    ((congrArg (fun map => map.thenMap (universalPredicates.{0}).family.projection) (suffix_reflexive_predicate body)).trans
      (congrArg (suffixPrefix body).thenMap (after_method_names body)))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private def suffixMethodSource :
    Source (suffixMethod body) (suffixReflexiveChecked body).code (Map.identityMap (suffixScope body).total) :=
  ⟨(suffix_result_name body).symm⟩

private theorem expected_evaluation {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {codeSource methodSource : RawTerm} {annotation : CheckedCode host over codeSource}
    {reading : Reading host over methodSource}
    (source : Source reading annotation.code (Map.identityMap scope.total)) :
    ∃ fits : reading.universal.thenMap Russell.decoded.projection = (Map.identityMap P).thenMap (over.thenMap annotation.code.name),
      expectedDisplayedCode source = annotation.witness.apply (Map.identityMap P) reading.universal fits := by
  let domain := identityDomain annotation
  let site := memberInPrefix over annotation.code source.member
  have parameter : site.thenMap domain.parameters = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over annotation.code source.member)
  have member : site.thenMap domain.universal = reading.universal :=
    (congrArg (fun map => map.thenMap (originalRead annotation.code.name)) (identity_site_reads source)).trans source.universal_read
  have currentFits := congrArg site.thenMap domain.universal_over
  have fits := (congrArg (fun map => map.thenMap Russell.decoded.projection) member).symm.trans
    (currentFits.trans (congrArg (fun map => map.thenMap (over.thenMap annotation.code.name)) parameter))
  refine ⟨fits, (domain.witness.apply_substitute site domain.parameters domain.universal domain.universal_over).symm.trans ?_⟩
  exact predicate_agreement domain.witness annotation.witness (site.thenMap domain.parameters) (Map.identityMap P)
    (site.thenMap domain.universal) reading.universal (congrArg (PredicateAt.ofWitness annotation.witness) parameter)
    member currentFits fits

private def pullReadingPredicate {P Q : Context.{0}} (change : Map Q P) (predicate : PredicateAt P) :
    PredicateAt Q :=
  ⟨predicate.context, predicate.code, change.thenMap predicate.name⟩

private theorem suffix_method_witness :
    PredicateAt.ofWitness (revivedMethod body).witness (suffixPrefix body) = (suffixMethod body).predicateAt :=
  congrArg (pullReadingPredicate (suffixPrefix body)) ((revived_predicate body).trans (method_coordinates body).symm)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem suffix_method_displayed_code :
    (suffixMethod body).displayedCode = expectedDisplayedCode (suffixMethodSource body) := by
  let reading := suffixMethod body
  let available := laterReflexiveChecked body
  let selected := suffixReflexiveChecked body
  let member := reading.universal
  let next := reading.parameter.thenMap reading.domain.parameters
  let earlierSite := suffixPrefix body
  obtain ⟨fits, expected⟩ := expected_evaluation (suffixMethodSource body)
  have oldFits : member.thenMap Russell.decoded.projection = earlierSite.thenMap (afterMethodName body) :=
    fits.trans (suffix_method_type_lifts body)
  have revivedFits : member.thenMap Russell.decoded.projection = earlierSite.thenMap (revivedName body) :=
    oldFits.trans (congrArg earlierSite.thenMap (revived_name body))
  have later :
      selected.witness.apply (Map.identityMap _) member fits = available.witness.apply earlierSite member oldFits :=
    (apply_universal_body (suffixResultName body) (suffixPredicate body) (suffix_names body)
      (Map.identityMap _) member fits).trans
      ((evaluate_universal_agrees (suffix_reflexive_predicate body) rfl _ _).trans
        (apply_universal_body (afterMethodName body) (afterMethodPredicate body)
          (after_method_names body) earlierSite member oldFits).symm)
  have sameCode := later_method_predicate_agrees body earlierSite member oldFits revivedFits
  have actual := predicate_agreement (revivedMethod body).witness reading.domain.witness earlierSite next member member
    (suffix_method_witness body) rfl revivedFits (congrArg reading.parameter.thenMap reading.domain.universal_over)
  exact ((later.trans (sameCode.trans (actual.trans (reading.domain.witness.apply_substitute reading.parameter
    reading.domain.parameters reading.domain.universal reading.domain.universal_over))))).symm.trans expected.symm

open SignatureKaposiKovacsDisplayedRecursiveArgument
  (tryLiftAtCompatible tryLiftAt try_lift_at_by_code_exact)

theorem suffix_method_accepts :
    (tryLiftAtCompatible (suffixReflexiveChecked body) (suffixMethod body)).isSome := by
  have fits := try_lift_at_by_code_exact (suffixMethodSource body) (suffix_method_displayed_code body)
  unfold tryLiftAtCompatible
  cases checked : tryLiftAt (suffixReflexiveChecked body) (suffixMethod body) with
  | none => rw [Option.orElse_none, fits]; rfl
  | some _ => rfl

abbrev suffixBetaSource : RawTerm := .memberBeta (.variable 4) (.variable 3) (motiveSource 2) (.variable 1)

/-- Evaluate the written computation after the actual universe suffix.
The source method, native conversions and rechecked body are the
values retained by the earlier declarations. -/
def suffixBetaDisplayed : Option (Reading host (suffixErase body) suffixBetaSource) :=
  readProofBetaWith (suffixDomain body) (suffixLift body) (slot := 2) (suffixMethod body) (suffixRecheck body)

theorem suffix_beta_accepts : (suffixBetaDisplayed body).isSome :=
  readProofBetaWith_accepts (suffixDomain body) (suffixLift body) (suffixMethod body)
    (suffix_head_reads body) rfl (suffix_opened_conversion body) (suffix_reflexive_conversion body)
    (suffix_code_rechecked body) (suffix_method_accepts body)

theorem suffix_beta_native {result : Reading host (suffixErase body) suffixBetaSource}
    (_accepted : suffixBetaDisplayed body = some result) :
    RawTerm.elaborate host (suffixScope body) suffixBetaSource = some result.lexical :=
  result.checked

/-- The computation reads with the actual generated method and the
actual universe suffix, at their shifted source positions. -/
theorem actual_suffix_beta :
    ∃ result : Reading host (suffixErase actualOpenedCode) suffixBetaSource,
      suffixBetaDisplayed actualOpenedCode = some result ∧
      RawTerm.elaborate host (suffixScope actualOpenedCode) suffixBetaSource = some result.lexical := by
  obtain ⟨result, selected⟩ := Option.isSome_iff_exists.mp (suffix_beta_accepts actualOpenedCode)
  exact ⟨result, selected, suffix_beta_native actualOpenedCode selected⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample
