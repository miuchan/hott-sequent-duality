import CubicalSignatureNativeRawLocalizedCodeJPreparation

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJMethodGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened prior binder chart refl)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over lifted_name)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixResolvedCodeJ (Method motiveTotal readMotive chosen_family)
open SignatureNativePrefixRawCodeElimination (methodOfRead)
open SignatureNativeRawLocalizedCodeJPreparation
  (preparedMap MethodLaws fromPrepared checkMethod checkMethod_exact opening readWith SupportedMotive methodMotion)
open SignatureNativeRawMemberSlotJ (MemberReader atGeometry)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixCodeMeaningSubstitution (shiftVariable_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {U : Universe P}

section Uniqueness

variable {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)
  (body : Meaning host (opened center) motive) (motion : Motions body.endpoint)
  (source : Method found center body motion)

/-- A strict interpreted method with the checked payload is the
specific candidate examined by the native method checker. -/
theorem preparedMap_eq (X : P.models.Obj) : preparedMap found center body X = source.value.map X := by
  let prepared := found.fixed.premises.data
  let chosen := prepared.family.family.realizedLift (chart center X)
    (congrArg Fibrant.family (chosen_family found center body X))
  apply Map.equal_of_apply_eq
  intro d point
  apply chosen.ext
  · exact (chosen.lift_parameter _ _ _).trans
      (congrArg (fun map => (map.map X).apply point) source.over).symm
  · exact (chosen.lift_value _ _ _).trans (congrArg (fun map => map.apply point) (source.reads X)).symm

include source in
theorem laws : MethodLaws found center body motion where
  natural {_ _} f := by
    rw [preparedMap_eq found center body motion source, preparedMap_eq found center body motion source]
    exact source.value.natural f
  preserves {_ _} f := by
    rw [preparedMap_eq found center body motion source, preparedMap_eq found center body motion source]
    exact source.value.preserves f

include source in
theorem checkMethod_available : (checkMethod found center body motion).isSome :=
  (checkMethod_exact found center body motion).mpr (laws found center body motion source)

theorem sameMethod (next : Method found center body motion) : source = next := by
  have same : source.value = next.value := Morphism.ext (funext fun X =>
    (preparedMap_eq found center body motion source X).symm.trans (preparedMap_eq found center body motion next X))
  cases source
  cases next
  cases same
  rfl

/-- The canonical method checker recovers the represented method with
its actual motion and original kernel-selected payload. -/
theorem checkMethod_replays : checkMethod found center body motion = some source := by
  classical
  let valid := laws found center body motion source
  unfold checkMethod
  rw [dite_eq_left valid]
  exact congrArg some (sameMethod found center body motion (fromPrepared found center body motion valid) source)

end Uniqueness

section Preparation

variable {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof) (center : Center host site U start found.first)
  (path : CallPath found center) (members : MemberReader host site) (body : SupportedMotive found center)
  (source : Method found center body.read.tree.evaluate (body.read.tree.motions body.read.leaves))

include source in
/-- With an exact represented method, preparation succeeds through its
canonical payload check even if the earlier geometry lookup is absent. -/
theorem readWith_available : (readWith found center path members body).isSome := by
  obtain ⟨_, available⟩ := Option.isSome_iff_exists.mp (checkMethod_available _ _ _ _ source)
  cases reachedMethod : members method with
  | none => simp only [readWith, reachedMethod, Option.bind_none, Option.orElse_none, available, Option.isSome_some]
  | some prior =>
    cases aligned : atGeometry (methodMotion found center body.read.tree.evaluate (body.read.tree.motions body.read.leaves)) prior with
    | none => simp only [readWith, reachedMethod, Option.bind_some, aligned, Option.map_none, Option.orElse_none,
        available, Option.isSome_some]
    | some _ => simp only [readWith, reachedMethod, Option.bind_some, aligned, Option.map_some, Option.orElse_some,
        Option.isSome_some]

end Preparation

section Retained

variable {start method reached proof : RawTerm} {slot : Nat}
  (found : Elimination host scope start (.variable (slot + 2)) method reached proof)
  (center : Center host site U start found.first) (old : Read host site (.variable slot))
  (sectionRead : SectionRead old.tree.evaluate (old.tree.motions old.leaves) method)

abbrev retained : Read host (opened center) (.variable (slot + 2)) :=
  Read.retain slot (opening found center) (ScopeWeakening.motive scope (binder (code := found.first))) rfl old

private abbrev oldEndpoint := old.tree.evaluate.endpoint
private abbrev oldMotion := old.tree.motions old.leaves

private theorem fits : sectionRead.value.native.thenMap (SignatureNativePrefixEndpointTotals.projection
    (oldEndpoint old) (oldMotion old)) = (refl center).thenMap (prior center) :=
  sectionRead.sectionAt.trans (SignatureNativePrefixBasedContext.reflexivity_argument _ _ _ _).symm

private def lifted : ValueRead (reindexMotions (oldEndpoint old) (prior center) (oldMotion old)) host site method where
  lexical := sectionRead.value.lexical
  checked := sectionRead.value.checked
  code := sectionRead.value.code
  member := sectionRead.value.member
  erased := sectionRead.value.erased
  native := liftValue (oldEndpoint old) (oldMotion old) (prior center) (refl center) sectionRead.value.native
    (fits found center old sectionRead)
  observes X := (sectionRead.value.observes X).trans
    (lifted_name (oldEndpoint old) (oldMotion old) (prior center) (refl center) sectionRead.value.native
      (fits found center old sectionRead) X).symm

private theorem lifted_over : (lifted found center old sectionRead).index = refl center :=
  liftValue_over _ _ _ _ _ _

private def retag {first next : Endpoint (opened center).input} (same : first = next) {motion : Motions first}
    (value : ValueRead motion host site method) (over : value.index = refl center) :
    {carried : ValueRead (same ▸ motion) host site method // carried.index = refl center} := by
  cases same
  exact ⟨value, over⟩

/-- A method represented in the original variable's family lifts along
the actual opened binder at reflexivity. This preserves its entire
native section without comparing two different base-change expressions. -/
def retainedMethod : Method found center (retained found center old).tree.evaluate
    ((retained found center old).tree.motions (retained found center old).leaves) :=
  let moved := retag found center (shiftVariable_endpoint (opening found center) slot old.tree.evaluate
      (ScopeWeakening.motive scope (binder (code := found.first))) rfl).symm
    (lifted found center old sectionRead) (lifted_over found center old sectionRead)
  methodOfRead found center _ _ moved.val moved.property

include sectionRead in
theorem checkRetainedMethod_available :
    (checkMethod found center (retained found center old).tree.evaluate
      ((retained found center old).tree.motions (retained found center old).leaves)).isSome :=
  checkMethod_available _ _ _ _ (retainedMethod found center old sectionRead)

end Retained

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJMethodGeometry
