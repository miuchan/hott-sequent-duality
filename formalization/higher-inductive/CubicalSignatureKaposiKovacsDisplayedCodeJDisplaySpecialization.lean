import CubicalSignatureKaposiKovacsDisplayedCodeJPathSpecialization
import CubicalSignatureKaposiKovacsDisplayedMotiveChange
import CubicalRussellCompositionPull

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJDisplaySpecialization

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (boundInput)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening_square boundEndpointCode)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (Checked openedErase openedDisplay relativeMotive Joint atReflexivity atArgument originalValue originalMember shownCode endpointPredicate
   predicateCode evaluation_fits displayedMethod displayed_method_at displayed_method_value readJ)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization
  (codePointedMap innerBody innerMethod reflexiveInput native_codes native_methods motiveMap values_read
   universeRead displayedValue inner_method_displayed readingValue read_j_call actual_reflexive_specialization)
open SignatureKaposiKovacsDisplayedCodeJPathSpecialization
  (outerParameter inherited_native_name inherited_promoted inheritedPointedMap promoted_name actual_path_specializes)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed relativePointed relativePointedMap displayedPointedMap pointPredicate liftedPoint
   liftedPoint_projects evaluateUniversal evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedMotiveChange (pullMotiveChange jointMap eliminate_along)
open BasedIdentity (PointedFamily)

noncomputable section

private abbrev kernelBase :=
  codePointedMap (binder domain).forget domain.code.name inheritedBody.code.name inherited_native_name.symm

private abbrev relativeBase :=
  codePointedMap outerParameter (erase.thenMap domain.code.name)
    ((openedErase domain).thenMap inheritedBody.code.name)
    (promoted_name domain inheritedBody outerParameter inherited_promoted).symm

private theorem relative_square :
    (relativePointedMap inheritedBody).basedMap.thenMap kernelBase.basedMap =
      relativeBase.basedMap.thenMap (relativePointedMap domain).basedMap := by
  apply Map.equal_of_apply_eq
  intro d argument
  have square := (opening_square domain).symm
  exact PointedFamily.Based.equal
    (congrArg (fun map => map.apply argument.parameter) square)
    (Sigma.ext (congrArg (fun map => map.apply argument.path.1) square) (heq_of_eq rfl))

private theorem lifted_square :
    (displayedPointedMap inheritedBody).basedMap.thenMap relativeBase.basedMap =
      inheritedPointedMap.basedMap.thenMap (displayedPointedMap domain).basedMap :=
  Map.equal_of_apply_eq fun _ => rfl

variable (old : Checked domain inheritedBody observedPoint) (next : Checked inheritedBody innerBody innerMethod)

private abbrev ordinary :=
  motiveMap (binder domain).forget inherited_native_name.symm old.native.data next.native.data
    (native_codes old next) (native_methods old next)

private abbrev relative :=
  pullMotiveChange (ordinary old next) (relativePointedMap domain) (relativePointedMap inheritedBody) relativeBase
    (opening_square domain).symm relative_square

private abbrev joint := jointMap.{0} (oldPointed := relativePointed domain) (newPointed := relativePointed inheritedBody)
  (oldPredicate := pointPredicate domain) (newPredicate := pointPredicate inheritedBody)
  (oldLift := liftedPoint domain) (newLift := liftedPoint inheritedBody)
  (oldStarts := liftedPoint_projects domain) (newStarts := liftedPoint_projects inheritedBody)
  (change := outerParameter) (base := relativeBase)
  (old := relativeMotive domain old.native) (next := relativeMotive inheritedBody next.native)
  (relative old next) inheritedPointedMap lifted_square

private theorem promoted_body :
    inheritedPointedMap.basedMap.thenMap (shownCode domain inheritedBody) =
      shownCode inheritedBody innerBody :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem endpoint_predicates :
    (joint old next).value.thenMap (endpointPredicate domain inheritedBody old.native) =
      endpointPredicate inheritedBody innerBody next.native := by
  exact congrArg (atArgument inheritedBody next.native).thenMap promoted_body

private theorem ordinary_members :
    (joint old next).value.thenMap (originalMember domain old.native) = originalMember inheritedBody next.native := by
  exact congrArg (originalValue inheritedBody next.native).thenMap
    (values_read (binder domain).forget inherited_native_name.symm old.native.data next.native.data (native_codes old next))

/-- The compared joint contexts select the same exact displayed
Russell code at the same lifted argument and ordinary value. -/
theorem predicate_codes :
    (joint old next).value.thenMap (predicateCode domain inheritedBody old.native) =
      predicateCode inheritedBody innerBody next.native := by
  let path := (joint old next).value
  have evaluates :
      path.thenMap (predicateCode domain inheritedBody old.native) =
        evaluateUniversal (path.thenMap (endpointPredicate domain inheritedBody old.native))
          (path.thenMap (originalMember domain old.native))
          (congrArg path.thenMap (evaluation_fits domain inheritedBody old.native)) :=
    Map.equal_of_apply_eq fun _ => rfl
  exact evaluates.trans (evaluate_universal_agrees (endpoint_predicates old next) (ordinary_members old next) _ _)

private abbrev oldCode := predicateCode domain inheritedBody old.native
private abbrev nextCode := predicateCode inheritedBody innerBody next.native

private theorem reindexed_family : (Russell.decodeFibrant (oldCode old)).reindex (joint old next).value =
    Russell.decodeFibrant (nextCode next) :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} russellUniverse.{0}).reindex_compose
    (oldCode old) (joint old next).value).trans (congrArg Russell.decodeFibrant (predicate_codes old next))

private abbrev displayedMap := (Russell.decodeFibrant (oldCode old)).family.realizedMap (joint old next).value
  (congrArg Fibrant.family (reindexed_family old next))

private theorem realized_value {X Y : Context.{0}} (before : Map X russellUniverse.{0}) (after : Map Y russellUniverse.{0})
    (change : Map Y X) (names : change.thenMap before = after)
    (families : (Russell.decodeFibrant before).reindex change = Russell.decodeFibrant after) :
    ((Russell.decodeFibrant before).family.realizedMap change (congrArg Fibrant.family families)).value.thenMap
      (universeRead before) = universeRead after := by
  apply Map.equal_of_apply_eq
  intro d entry
  let comparison := (Russell.decodeFibrant before).family.realizedMap change (congrArg Fibrant.family families)
  exact Sigma.ext ((congrArg before.apply (comparison.over entry)).trans
      (congrArg (fun name => name.apply entry.1) names))
    ((Russell.decodeFibrant before).family.realizedMap_value change (congrArg Fibrant.family families) entry)

private theorem display_value : (displayedMap old next).value.thenMap (universeRead (oldCode old)) =
    universeRead (nextCode next) :=
  realized_value (oldCode old) (nextCode next) (joint old next).value (predicate_codes old next) (reindexed_family old next)

private theorem joint_reflexivity {d : Nat} (entry : (openedDisplay domain).At d) :
    (joint old next).value.apply ((atReflexivity inheritedBody next.native).apply entry) =
      (atReflexivity domain old.native).apply (outerParameter.apply entry) :=
  Subtype.ext (Prod.ext (inheritedPointedMap.refl entry) ((relative old next).method entry))

private abbrev oldMethod :=
  displayedMethod domain inheritedBody observedPoint old.native old.compatible

private abbrev nextMethod :=
  displayedMethod inheritedBody innerBody innerMethod next.native next.compatible

private theorem reassociate {W X Y Z : Context.{0}} (a : Map W X) (b : Map X Y) (c : Map Y Z) :
    (a.thenMap b).thenMap c = a.thenMap (b.thenMap c) := rfl

private theorem method_values :
    ((nextMethod next).thenMap (displayedMap old next).value).thenMap (universeRead (oldCode old)) =
      (outerParameter.thenMap (oldMethod old)).thenMap (universeRead (oldCode old)) := by
  calc
    _ = (nextMethod next).thenMap ((displayedMap old next).value.thenMap (universeRead (oldCode old))) :=
      reassociate (nextMethod next) (displayedMap old next).value (universeRead (oldCode old))
    _ = (nextMethod next).thenMap (universeRead (nextCode next)) :=
      congrArg (nextMethod next).thenMap (display_value old next)
    _ = innerMethod.displayedValue :=
      displayed_method_value inheritedBody innerBody innerMethod next.native next.compatible
    _ = outerParameter.thenMap observedPoint.displayedValue := inner_method_displayed
    _ = outerParameter.thenMap ((oldMethod old).thenMap (universeRead (oldCode old))) :=
      congrArg outerParameter.thenMap
        (displayed_method_value domain inheritedBody observedPoint old.native old.compatible).symm
    _ = _ := (reassociate outerParameter (oldMethod old) (universeRead (oldCode old))).symm

private theorem same_displayed_values {X Y : Context.{0}} (code : Map Y russellUniverse.{0})
    (value next : Map X (Russell.decodeFibrant code).family.total)
    (parameters : value.thenMap (Russell.decodeFibrant code).family.projection =
      next.thenMap (Russell.decodeFibrant code).family.projection)
    (members : value.thenMap (universeRead code) = next.thenMap (universeRead code)) :
    value = next := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (Russell.decoded.reindexLift code).ext (congrArg (fun image => image.apply entry) parameters)
    (congrArg (fun image => image.apply entry) members)

private abbrev transportedMethod : Map (openedDisplay domain) (Russell.decodeFibrant (oldCode old)).family.total :=
  (nextMethod next).thenMap (displayedMap old next).value

private abbrev pulledMethod : Map (openedDisplay domain) (Russell.decodeFibrant (oldCode old)).family.total :=
  outerParameter.thenMap (oldMethod old)

private theorem displayed_map_projects :
    (displayedMap old next).value.thenMap (Russell.decodeFibrant (oldCode old)).family.projection =
      (Russell.decodeFibrant (nextCode next)).family.projection.thenMap (joint old next).value :=
  Map.equal_of_apply_eq ((displayedMap old next).over)

private theorem reflexive_map :
    (atReflexivity inheritedBody next.native).thenMap (joint old next).value =
      outerParameter.thenMap (atReflexivity domain old.native) :=
  Map.equal_of_apply_eq (joint_reflexivity old next)

private theorem align_parameters {A B C D X Y : Context.{0}}
    (newMethod : Map A X) (oldMethod : Map B Y) (fields : Map X Y)
    (newProjection : Map X C) (oldProjection : Map Y D) (joint : Map C D)
    (newReflexive : Map A C) (oldReflexive : Map B D) (parameters : Map A B)
    (projects : fields.thenMap oldProjection = newProjection.thenMap joint)
    (newAt : newMethod.thenMap newProjection = newReflexive)
    (oldAt : oldMethod.thenMap oldProjection = oldReflexive)
    (reflexive : newReflexive.thenMap joint = parameters.thenMap oldReflexive) :
    (newMethod.thenMap fields).thenMap oldProjection = (parameters.thenMap oldMethod).thenMap oldProjection := by
  calc
    _ = newMethod.thenMap (fields.thenMap oldProjection) := reassociate _ _ _
    _ = newMethod.thenMap (newProjection.thenMap joint) := congrArg newMethod.thenMap projects
    _ = (newMethod.thenMap newProjection).thenMap joint := (reassociate _ _ _).symm
    _ = newReflexive.thenMap joint := congrArg (fun point => point.thenMap joint) newAt
    _ = parameters.thenMap oldReflexive := reflexive
    _ = parameters.thenMap (oldMethod.thenMap oldProjection) := congrArg parameters.thenMap oldAt.symm
    _ = _ := (reassociate _ _ _).symm

private theorem method_parameters :
    (transportedMethod old next).thenMap (Russell.decodeFibrant (oldCode old)).family.projection =
      (pulledMethod old).thenMap (Russell.decodeFibrant (oldCode old)).family.projection :=
  align_parameters (nextMethod next) (oldMethod old) (displayedMap old next).value
    (Russell.decodeFibrant (nextCode next)).family.projection (Russell.decodeFibrant (oldCode old)).family.projection
    (joint old next).value (atReflexivity inheritedBody next.native) (atReflexivity domain old.native) outerParameter
    (displayed_map_projects old next)
    (displayed_method_at inheritedBody innerBody innerMethod next.native next.compatible)
    (displayed_method_at domain inheritedBody observedPoint old.native old.compatible)
    (reflexive_map old next)

private theorem methods : transportedMethod old next = pulledMethod old :=
  @same_displayed_values (openedDisplay domain) (Joint domain old.native) (oldCode old)
    (transportedMethod old next) (pulledMethod old)
    (method_parameters old next) (method_values old next)

private abbrev atOuterReflexivity := (displayedPointed domain).reflexivity

variable (original : Checked.JCall old domain reflexiveInput) (opened : Checked.JCall next (boundEndpointCode domain) boundInput)

set_option maxHeartbeats 600000 in
private theorem compared_outputs :
    (atOuterReflexivity.thenMap opened.output).thenMap (displayedMap old next).value = original.output := by
  have chosen : (displayedMap old next).Preserves next.displayed.family.kan old.displayed.family.kan :=
    (Russell.decodeFibrant (oldCode old)).realized_preserves (joint old next).value (reindexed_family old next).symm
  have preserves := eliminate_along (oldPointed := relativePointed domain) (newPointed := relativePointed inheritedBody)
    (oldPredicate := pointPredicate domain) (newPredicate := pointPredicate inheritedBody)
    (oldLift := liftedPoint domain) (newLift := liftedPoint inheritedBody)
    (oldStarts := liftedPoint_projects domain) (newStarts := liftedPoint_projects inheritedBody)
    (relative old next) inheritedPointedMap lifted_square old.displayed next.displayed (displayedMap old next)
    chosen (methods old next) (atOuterReflexivity.thenMap opened.argument)
  exact preserves.trans (congrArg (fun actual => actual.thenMap old.displayed.totalMotive.eliminateMap)
    actual_path_specializes)

/-- The selected displayed member at outer reflexivity agrees with
the displayed result of executing the actual specialized inner J. -/
theorem displayed_reflexive_value :
    atOuterReflexivity.thenMap opened.reading.displayedValue = original.reading.displayedValue :=
  (congrArg atOuterReflexivity.thenMap opened.reading_displayed_value).trans
    ((congrArg (atOuterReflexivity.thenMap opened.output).thenMap (display_value old next).symm).trans
      ((congrArg (fun value => value.thenMap (universeRead (oldCode old))) (compared_outputs old next original opened)).trans
        original.reading_displayed_value.symm))

/-- Both actual source calls agree at outer reflexivity, on the complete
ordinary and displayed member values. -/
theorem actual_displayed_specialization :
    ∃ (nested : Reading host (openedErase domain) SignatureKaposiKovacsDisplayedOpenedCodeJExample.written)
      (reflexive : Reading host erase SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written),
      readJ inheritedBody innerBody innerMethod (boundEndpointCode domain) boundInput = some nested ∧
      readJ domain inheritedBody observedPoint domain reflexiveInput = some reflexive ∧
      (binder domain).refl.thenMap (readingValue nested) = readingValue reflexive ∧
      atOuterReflexivity.thenMap nested.displayedValue = reflexive.displayedValue ∧
      RawTerm.elaborate host (SignatureKaposiKovacsDisplayedGeneralCodeMotive.openedScope domain)
        SignatureKaposiKovacsDisplayedOpenedCodeJExample.written = some nested.lexical ∧
      RawTerm.elaborate host previous SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written =
        some reflexive.lexical := by
  obtain ⟨nested, reflexive, nestedRead, baseRead, nativeValues, nestedAt, reflexiveAt⟩ :=
    actual_reflexive_specialization
  obtain ⟨next, openedCall, _, nestedValue⟩ :=
    read_j_call inheritedBody innerBody innerMethod (boundEndpointCode domain) boundInput nestedRead
  obtain ⟨old, oldCall, _, baseValue⟩ := read_j_call domain inheritedBody observedPoint domain reflexiveInput baseRead
  refine ⟨nested, reflexive, nestedRead, baseRead, nativeValues, ?_, nestedAt, reflexiveAt⟩
  rw [nestedValue, baseValue]
  exact displayed_reflexive_value old next oldCall openedCall

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJDisplaySpecialization
