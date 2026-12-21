import CubicalSignatureKaposiKovacsDisplayedMemberJNativeSpecialization
import CubicalSignatureKaposiKovacsDisplayedMotiveChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJDisplaySpecialization

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDerivedJ
  (binder displayedPointed displayedPointedMap relativePointed relativePointedMap pointPredicate)
open SignatureKaposiKovacsDisplayedProofMotive
  (ordinaryChange displayedPointedChange nativePointedChange nativeValues native_values_read
    originalRead pulled_point_read displayedAmbientChange opening_square opened eraseOpening parameter)
open BasedIdentity (PointedMap PointedFamily)

universe u

noncomputable section

section PointedFrames

variable {H : Host.{u}} {oldScope newScope : Scope.{u}} {P Q : Context.{u}}
  {before : Map P oldScope.total} {after : Map Q newScope.total}
  {A B first fresh : RawTerm}
  (old : CheckedCode H before A) (next : CheckedCode H after B)
  (oldPoint : LiftedMember before old.code old.witness H first)
  (newPoint : LiftedMember after next.code next.witness H fresh)
  (change : Map Q P)
  (name : change.thenMap (before.thenMap old.code.name) = after.thenMap next.code.name)
  (ordinaryPoint : (memberInPrefix after next.code newPoint.member).thenMap (readRelativeMember after next.code) =
    (change.thenMap (memberInPrefix before old.code oldPoint.member)).thenMap (readRelativeMember before old.code))

/-- The pulled native point uses the actual checked member in the
new displayed prefix. -/
def relativeChange : PointedMap (relativePointed next newPoint) (relativePointed old oldPoint) change where
  values := ordinaryChange old next change name
  point entry := congrArg (fun map => map.apply entry)
    (member_in_prefix_change before after old.code next.code change name oldPoint.member newPoint.member ordinaryPoint)

variable (native : Map newScope.total oldScope.total)
  (kind : native.thenMap old.code.name = next.code.name)
  (nativePoint : newPoint.member.term.name.thenMap (originalRead next.code.name) =
    (native.thenMap oldPoint.member.term.name).thenMap (originalRead old.code.name))
  (square : change.thenMap before = after.thenMap native)

include square in
theorem relative_square :
    (relativePointedMap next newPoint).basedMap.thenMap
        (nativePointedChange old next oldPoint newPoint native kind nativePoint).basedMap =
      (relativeChange old next oldPoint newPoint change name ordinaryPoint).basedMap.thenMap
        (relativePointedMap old oldPoint).basedMap := by
  let original := (ambient old.code).family.reindexFamilyMap before
  let fresh := (ambient next.code).family.reindexFamilyMap after
  let moved := (relativeChange old next oldPoint newPoint change name ordinaryPoint).values
  let mapped := (nativePointedChange old next oldPoint newPoint native kind nativePoint).values
  have values : moved.value.thenMap original.value = fresh.value.thenMap mapped.value := by
    apply Map.equal_of_apply_eq
    intro d entry
    apply (Russell.decoded.reindexLift old.code.name).ext
    · have onOld := (original.over (moved.value.apply entry)).trans (congrArg before.apply (moved.over entry))
      have onNew := (mapped.over (fresh.value.apply entry)).trans (congrArg native.apply (fresh.over entry))
      exact onOld.trans ((congrArg (fun map => map.apply entry.1) square).trans onNew.symm)
    · have onOld := congrArg (fun map => map.apply entry)
        (ambient_member_exact before after old.code next.code change name)
      have onNew := congrArg (fun map => map.apply (fresh.value.apply entry))
        (native_values_read old next native kind)
      exact onOld.trans onNew.symm
  apply Map.equal_of_apply_eq
  intro d entry
  exact PointedFamily.Based.equal (congrArg (fun map => map.apply entry.parameter) square.symm)
    (congrArg (fun map => map.apply entry.path) values.symm)

variable (predicates : PredicateAt.ofWitness old.witness change =
    PredicateAt.ofWitness next.witness (Map.identityMap Q))
  (payload : ∀ {d : Nat} (entry : Q.At d),
    HEq (newPoint.lift.apply entry).2 (oldPoint.lift.apply (change.apply entry)).2)

theorem displayed_square :
    (displayedPointedMap next newPoint).basedMap.thenMap
        (relativeChange old next oldPoint newPoint change name ordinaryPoint).basedMap =
      (displayedPointedChange old next oldPoint newPoint change name predicates ordinaryPoint payload).basedMap.thenMap
        (displayedPointedMap old oldPoint).basedMap := by
  apply Map.equal_of_apply_eq
  intro d entry
  refine PointedFamily.Based.equal ?_ ?_
  · rfl
  · exact ((displayedAmbientChange old next change name predicates).over entry.path).symm

end PointedFrames

section CompactCubes

variable {O N E : Context.{u}} (old : Fibrant.{u+1,u} O) (next : Fibrant.{u+1,u} N)
  (ambient : Map N O) (family : old.reindex ambient = next)
  (oldLine : PathLine E old.family.projection) (newLine : PathLine E next.family.projection)
  (cubes : ∀ {d} (entry : E.At d), ambient.apply (newLine.line entry) = oldLine.line entry)
  (faces : ∀ {d} (entry : E.At d) (side : Bool),
    (old.family.realizedMap ambient (congrArg Fibrant.family family)).value.apply ((newLine.endpoint side).apply entry) =
      (oldLine.endpoint side).apply entry)

include cubes faces in
/-- A retained compact member determines the transported entire cube
once its actual line and its signed faces have been identified. -/
theorem transport_compact_cube {d : Nat} (entry : E.At d)
    (first : SmallDisplayedPaths.Member old oldLine entry)
    (second : SmallDisplayedPaths.Member next newLine entry)
    (member : HEq first second) :
    (old.family.realizedMap ambient (congrArg Fibrant.family family)).value.apply
        ⟨newLine.line entry, second.val⟩ =
      ⟨oldLine.line entry, first.val⟩ := by
  subst next
  have compared : StrictSmallDisplayedPaths.Comparison old.family oldLine (old.family.reindex ambient) newLine
      (Map.identityMap E) :=
    StrictSmallDisplayedPaths.Comparison.ofReindex
      (oldFamily := old.family) (oldLine := oldLine) (change := Map.identityMap E) ambient newLine cubes faces
  exact Sigma.ext (cubes entry) (compared.values entry member).symm

end CompactCubes

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint call)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample
  (chosenPoint chosen_point_reads domainInMotive opened_domain_name)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (innerStart startReading inner_start_reads nestedCall)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization (inherited_point memberFrame member_codes member_methods memberMotiveMap)
open SignatureKaposiKovacsDisplayedRecursiveArgument (try_lift_payload)

private abbrev contextMap := parameter domain chosenPoint
private abbrev nextErase := eraseOpening domain chosenPoint
private abbrev nativeForget := (binder domain chosenPoint).forget
private abbrev weakening := ScopeWeakening.motive previous (binder domain chosenPoint)

private theorem inherited_name :
    contextMap.thenMap (erase.thenMap domain.code.name) = nextErase.thenMap domainInMotive.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) (opening_square domain chosenPoint)).trans
    (congrArg nextErase.thenMap opened_domain_name.symm)

private theorem inherited_predicate :
    PredicateAt.ofWitness domain.witness contextMap =
      PredicateAt.ofWitness domainInMotive.witness (Map.identityMap _) :=
  (weakened_predicate_at domain weakening contextMap (opening_square domain chosenPoint) (Map.identityMap _)).symm

private theorem inherited_ordinary :
    (memberInPrefix nextErase domainInMotive.code innerStart.member).thenMap (readRelativeMember nextErase domainInMotive.code) =
      (contextMap.thenMap (memberInPrefix erase domain.code chosenPoint.member)).thenMap (readRelativeMember erase domain.code) :=
  pulled_point_read domain domainInMotive chosenPoint innerStart nativeForget (inherited_point innerStart)
    contextMap (opening_square domain chosenPoint)

private theorem inherited_payload {d : Nat} (entry : (displayedPointed domain chosenPoint).based.At d) :
    HEq (innerStart.lift.apply entry).2 (chosenPoint.lift.apply (contextMap.apply entry)).2 :=
  (try_lift_payload startReading domainInMotive inner_start_reads entry).trans
    ((observedPoint.weakened_displayed_payload weakening contextMap (opening_square domain chosenPoint) entry).trans
      (try_lift_payload observedPoint domain chosen_point_reads (contextMap.apply entry)).symm)

abbrev memberRelativeChange :=
  relativeChange domain domainInMotive chosenPoint innerStart contextMap inherited_name inherited_ordinary

/-- The inherited member frame transports both chosen point values
and the entire displayed proof along the original opening. -/
abbrev memberDisplayedChange :=
  displayedPointedChange domain domainInMotive chosenPoint innerStart contextMap inherited_name inherited_predicate
    inherited_ordinary inherited_payload

theorem member_relative_square :
    (relativePointedMap domainInMotive innerStart).basedMap.thenMap (memberFrame innerStart).basedMap =
      memberRelativeChange.basedMap.thenMap (relativePointedMap domain chosenPoint).basedMap :=
  relative_square domain domainInMotive chosenPoint innerStart contextMap inherited_name inherited_ordinary
    nativeForget opened_domain_name.symm (inherited_point innerStart) (opening_square domain chosenPoint)

theorem member_displayed_square :
    (displayedPointedMap domainInMotive innerStart).basedMap.thenMap memberRelativeChange.basedMap =
      memberDisplayedChange.basedMap.thenMap (displayedPointedMap domain chosenPoint).basedMap :=
  displayed_square domain domainInMotive chosenPoint innerStart contextMap inherited_name inherited_ordinary
    inherited_predicate inherited_payload


open SignatureKaposiKovacsDisplayedDerivedJ
  (native relativeMotive jointParameter jointNativeValue jointNativeMember jointNativeMember_over
    motivePredicateCode methodWitness methodWitness_projects methodWitness_payload atReflexivity displayedMotive)
open SignatureKaposiKovacsDisplayedMotiveChange (pullMotiveChange jointMap eliminate_along)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (universeRead displayedValue)

private abbrev firstReading := native domain chosenPoint domain chosenPoint
private abbrev secondReading := native domainInMotive innerStart domainInMotive innerStart

private abbrev nativeMotiveComparison :=
  memberMotiveMap (memberFrame innerStart) firstReading.reading.data secondReading.reading.data
    (member_codes innerStart) (member_methods innerStart)

private abbrev relativeMotiveComparison :=
  pullMotiveChange nativeMotiveComparison (relativePointedMap domain chosenPoint)
    (relativePointedMap domainInMotive innerStart) memberRelativeChange
    (opening_square domain chosenPoint).symm member_relative_square

private abbrev firstMotive := displayedMotive domain chosenPoint domain chosenPoint firstReading
private abbrev secondMotive := displayedMotive domainInMotive innerStart domainInMotive innerStart secondReading

private abbrev memberJoint := jointMap.{0}
  (oldPointed := relativePointed domain chosenPoint) (newPointed := relativePointed domainInMotive innerStart)
  (oldPredicate := pointPredicate domain) (newPredicate := pointPredicate domainInMotive)
  (oldLift := chosenPoint.lift) (newLift := innerStart.lift)
  (oldStarts := fun point => congrArg (fun map => map.apply point) chosenPoint.projects)
  (newStarts := fun point => congrArg (fun map => map.apply point) innerStart.projects)
  relativeMotiveComparison memberDisplayedChange member_displayed_square

private abbrev firstParameter := jointParameter domain chosenPoint domain chosenPoint firstReading
private abbrev secondParameter := jointParameter domainInMotive innerStart domainInMotive innerStart secondReading
private abbrev firstMember := jointNativeMember domain chosenPoint domain chosenPoint firstReading
private abbrev secondMember := jointNativeMember domainInMotive innerStart domainInMotive innerStart secondReading
private abbrev firstCode := motivePredicateCode domain chosenPoint domain chosenPoint firstReading
private abbrev secondCode := motivePredicateCode domainInMotive innerStart domainInMotive innerStart secondReading

private theorem selected_members : memberJoint.value.thenMap firstMember = secondMember :=
  congrArg (jointNativeValue domainInMotive innerStart domainInMotive innerStart secondReading).thenMap
    (SignatureKaposiKovacsDisplayedMemberJNativeSpecialization.native_values_read (memberFrame innerStart)
      firstReading.reading.data secondReading.reading.data (member_codes innerStart))

/-- At the joint context the exact Russell predicate is preserved,
including its dependence on the actual native member. -/
theorem selected_predicates : memberJoint.value.thenMap firstCode = secondCode := by
  have preserved :
      PredicateAt.ofWitness domain.witness (memberJoint.value.thenMap firstParameter) =
        PredicateAt.ofWitness domainInMotive.witness secondParameter :=
    (weakened_predicate_at domain weakening contextMap (opening_square domain chosenPoint) secondParameter).symm
  have read := domain.witness.apply_substitute memberJoint.value firstParameter firstMember
    (jointNativeMember_over domain chosenPoint domain chosenPoint firstReading)
  exact read.symm.trans (predicate_agreement domain.witness domainInMotive.witness _ _ _ _
    preserved selected_members
    (congrArg memberJoint.value.thenMap (jointNativeMember_over domain chosenPoint domain chosenPoint firstReading))
    (jointNativeMember_over domainInMotive innerStart domainInMotive innerStart secondReading))

private theorem member_family : firstMotive.family.reindex memberJoint.value = secondMotive.family :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} russellUniverse.{0}).reindex_compose
    firstCode memberJoint.value).trans (congrArg Russell.decodeFibrant selected_predicates)

private abbrev memberDisplay :=
  firstMotive.family.family.realizedMap memberJoint.value (congrArg Fibrant.family member_family)

private theorem reflexive_sites {d : Nat} (entry : (displayedPointed domain chosenPoint).based.At d) :
    memberJoint.value.apply ((atReflexivity domainInMotive innerStart domainInMotive innerStart secondReading).apply entry) =
      (atReflexivity domain chosenPoint domain chosenPoint firstReading).apply (contextMap.apply entry) :=
  Subtype.ext (Prod.ext (memberDisplayedChange.refl entry) (relativeMotiveComparison.method entry))

private theorem member_methods_displayed :
    secondMotive.method.thenMap memberDisplay.value = contextMap.thenMap firstMotive.method := by
  apply Map.equal_of_apply_eq
  intro d entry
  have nextAt := congrArg (fun map => map.apply entry)
    (methodWitness_projects domainInMotive innerStart domainInMotive innerStart secondReading)
  have firstAt := congrArg (fun map => map.apply (contextMap.apply entry))
    (methodWitness_projects domain chosenPoint domain chosenPoint firstReading)
  have parameters := (memberDisplay.over (secondMotive.method.apply entry)).trans
    ((congrArg memberJoint.value.apply nextAt).trans ((reflexive_sites entry).trans firstAt.symm))
  have realized := firstMotive.family.family.realizedMap_value memberJoint.value
    (congrArg Fibrant.family member_family) (secondMotive.method.apply entry)
  have nextMember := methodWitness_payload domainInMotive innerStart domainInMotive innerStart secondReading entry
  have oldMember := methodWitness_payload domain chosenPoint domain chosenPoint firstReading (contextMap.apply entry)
  exact Sigma.ext parameters (realized.trans (nextMember.trans ((inherited_payload entry).trans oldMember.symm)))

/-- Both chosen Kan operations and the displayed method are preserved.
The comparison acts on complete displayed arguments. -/
theorem member_eliminate_along {E : Context.{0}}
    (arguments : Map E (displayedPointed domainInMotive innerStart).based) :
    (arguments.thenMap secondMotive.totalMotive.eliminateMap).thenMap memberDisplay.value =
      (arguments.thenMap memberDisplayedChange.basedMap).thenMap firstMotive.totalMotive.eliminateMap := by
  have preserves : memberDisplay.Preserves secondMotive.family.kan firstMotive.family.kan :=
    firstMotive.family.realized_preserves memberJoint.value member_family.symm
  exact eliminate_along relativeMotiveComparison memberDisplayedChange member_displayed_square
    firstMotive secondMotive memberDisplay preserves member_methods_displayed arguments

private theorem member_chart : memberDisplay.value.thenMap (universeRead firstCode) = universeRead secondCode := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact Sigma.ext
    ((congrArg firstCode.apply (memberDisplay.over entry)).trans
      (congrArg (fun map => map.apply entry.1) selected_predicates))
    (firstMotive.family.family.realizedMap_value memberJoint.value (congrArg Fibrant.family member_family) entry)

private abbrev reflected := (displayedPointed domain chosenPoint).reflexivity

/-- Comparing the actual displayed arguments at outer reflexivity
also compares the whole universal readback of the inner result. -/
theorem displayed_member_at_reflexivity
    (arguments : (reflected.thenMap nestedCall.argument).thenMap memberDisplayedChange.basedMap =
      (call chosenPoint).argument) :
    reflected.thenMap nestedCall.reading.displayedValue = (call chosenPoint).reading.displayedValue := by
  let selected := reflected.thenMap nestedCall.argument
  have equation : (selected.thenMap secondMotive.totalMotive.eliminateMap).thenMap memberDisplay.value =
      (call chosenPoint).output :=
    (member_eliminate_along selected).trans
      (congrArg (fun map => map.thenMap firstMotive.totalMotive.eliminateMap) arguments)
  calc
    _ = (reflected.thenMap nestedCall.output).thenMap (universeRead secondCode) :=
      congrArg reflected.thenMap nestedCall.reading_displayed_value
    _ = ((reflected.thenMap nestedCall.output).thenMap memberDisplay.value).thenMap (universeRead firstCode) :=
      (congrArg (reflected.thenMap nestedCall.output).thenMap member_chart).symm
    _ = (call chosenPoint).output.thenMap (universeRead firstCode) :=
      congrArg (fun map => map.thenMap (universeRead firstCode)) equation
    _ = _ := (call chosenPoint).reading_displayed_value.symm

end Actual
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJDisplaySpecialization
