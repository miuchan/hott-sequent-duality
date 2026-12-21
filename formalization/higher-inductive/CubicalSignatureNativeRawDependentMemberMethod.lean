import CubicalSignatureNativePrefixResolvedMemberJ
import CubicalSignatureNativePrefixCheckedEndpointBoundaries
import CubicalSignatureNativePrefixDecodedMemberSites

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberMethod

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (binder opened chart refl)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixResolvedMemberJ
  (MethodMotion motiveTotal methodAt methodAt_index methodAt_read readMotive same_family)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureLexicalChartReindex (observeMember)
open SignatureBasedSourceReindex (universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 1400000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive source : RawTerm} (type : CodeRead host site domain) (start : Endpoint type first)
  (chosen : BasedRead host scope (binder type start) motive source)
  (body : Meaning host (opened type start) motive) (motion : Motions body.endpoint)

abbrev methodEndpoint := reindex body.endpoint (refl type start)

abbrev methodPaths := reindexMotions body.endpoint (refl type start) motion

variable (value : ValueRead (methodPaths type start body motion) host site source)
  (atSite : value.index = Morphism.id site.input)

/-- Interpret the checked method in the full opened motive through its
    actual reflexivity pullback. -/
def interpreted := value.native.thenMap (includeTotal body.endpoint motion (refl type start))

include atSite in
theorem interpreted_index : (interpreted type start body motion value).thenMap (projection body.endpoint motion) = refl type start := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d sample
  have square := congrArg (fun move => (move.map X).apply ((value.native.map X).apply sample))
    (includeTotal_over body.endpoint motion (refl type start))
  exact square.trans (congrArg ((refl type start).map X).apply
    (congrArg (fun move => (move.map X).apply sample) atSite))

theorem prepared_reads {D : SignatureNativePrefixExpressions.Shape P.paths}
    {entry : SignatureNativePrefixCodeLineModels.Endpoint D} {moves : Motions entry}
    (value : ValueRead moves host site source) (X : P.models.Obj) :
    (methodAt type start chosen body X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (site.chart X).thenMap (observeMember value.member) := by
  have original := chosen.methodAt
  rw [value.checked, Option.bind_some, value.erased] at original
  have chartMethod := SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart chosen (Option.some.inj original).symm
  have names : (readMotive type start chosen body X).value.thenMap (Russell.classifyTotal chosen.data.family).value =
      (Russell.classifyTotal (body.endpoint.family X)).value :=
    ambient_universal chosen.data.family (body.endpoint.family X) (chart type start X) (same_family type start chosen body X)
  exact (congrArg (methodAt type start chosen body X).thenMap names.symm).trans
    ((congrArg (fun map => map.thenMap (Russell.classifyTotal chosen.data.family).value)
      (methodAt_read type start chosen body X)).trans
      ((congrArg ((site.chart X).thenMap chosen.data.method).thenMap (classify_decoded chosen.data.code)).trans
        (congrArg (site.chart X).thenMap chartMethod.symm)))

include atSite in
/-- The represented method is exactly the method forced by the
    original kernel, including its entire value at each probe. -/
theorem interpreted_exact (X : P.models.Obj) :
    (interpreted type start body motion value).map X = methodAt type start chosen body X := by
  let owned := (interpreted type start body motion value).map X
  have names : owned.thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (methodAt type start chosen body X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value :=
    (congrArg (value.native.map X).thenMap
      (ambient_universal (body.endpoint.family X) ((methodEndpoint type start body).family X) ((refl type start).map X) rfl)).trans
      ((value.observes X).symm.trans (prepared_reads type start chosen body value X).symm)
  apply Map.equal_of_apply_eq
  intro d sample
  apply (Russell.classifyLift (body.endpoint.family X)).ext
  · exact (congrArg (fun map => (map.map X).apply sample) (interpreted_index type start body motion value atSite)).trans
      (congrArg (fun map => map.apply sample) (methodAt_index type start chosen body X)).symm
  · exact congrArg (fun map => map.apply sample) names

include value atSite in
/-- A stored native section over reflexivity supplies both required
    method motion laws for any interpreted dependent motive. -/
theorem methodMotion : MethodMotion type start chosen body motion where
  natural {X Y} f := by
    let run := interpreted type start body motion value
    let equal := interpreted_exact type start chosen body motion value atSite
    exact (congrArg (fun map => map.thenMap ((motiveTotal type start body motion).change f)) (equal X).symm).trans
      ((run.natural f).trans (congrArg (site.input.change f).thenMap (equal Y)))
  whole {_ Y} f := by
    let run := interpreted type start body motion value
    let equal := interpreted_exact type start chosen body motion value atSite
    exact (congrArg (fun map => map.thenMap ((motiveTotal type start body motion).motion f)) (equal (P.paths f).apex).symm).trans
      ((run.preserves f).trans
        (congrArg (fun map => (site.input.motion f).thenMap (applyPaths map)) (equal Y)))

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberMethod
