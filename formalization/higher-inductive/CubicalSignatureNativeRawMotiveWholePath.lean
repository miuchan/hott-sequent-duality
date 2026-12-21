import CubicalSignatureNativeRawMotiveSlots

namespace NatCubical.Glue.Sections.SignatureNativeRawMotiveWholePath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (opened prior value start_index)
open SignatureNativePrefixBasedContext (whole whole_index whole_lower reached_index)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixEndpointTotals (projection total)
open SignatureNativePrefixArityLimits (pathShape pathMorphism constantMorphism endpointMorphism)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian lift lift_parameter lift_payload unique)
open SignatureNativeRawMotiveRetention (shift)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u x y

noncomputable section
set_option maxHeartbeats 1800000

section CartesianPaths

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {R T U A : Shape P} {base : Morphism R T} {original : Morphism U A} {change : Morphism T A}
  {read : Morphism R U} (cartesian : Cartesian base original change read)

/-- The path arity preserves the Cartesian display square. The unique
    lift at each probe is the original lift in the next cubical degree. -/
def pathCartesian : Cartesian (pathMorphism base) (pathMorphism original) (pathMorphism change) (pathMorphism read) where
  square := Morphism.ext (funext fun X =>
    congrArg applyPaths (congrArg (fun map : Morphism R A => map.map X) cartesian.square))
  lifts X :=
    { lift := fun parameter payload fits => (cartesian.lifts X).lift parameter payload fits
      lift_parameter := fun parameter payload fits => (cartesian.lifts X).lift_parameter parameter payload fits
      lift_value := fun parameter payload fits => (cartesian.lifts X).lift_value parameter payload fits
      ext := fun base payload => (cartesian.lifts X).ext base payload }

end CartesianPaths

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first : RawTerm} (type : CodeRead host site domain) (start : Endpoint type first)
  (domainRead : CodeRead host (opened type start) (shift domain))
  (index : domainRead.index = (prior type start).thenMap type.index)

private abbrev over := SignatureNativePrefixExpressions.projection P.paths
private abbrev domainMeaning := meaning (opened type start) domainRead.code domainRead.checked domainRead.index domainRead.agrees
private abbrev display := meaningPullback (opened type start) domainRead.code domainRead.checked domainRead.index domainRead.agrees
private abbrev input := (opened type start).input
private abbrev localTotal := total (domainMeaning type start domainRead).endpoint (display type start domainRead).motion
private abbrev localProjection := projection (domainMeaning type start domainRead).endpoint (display type start domainRead).motion
private abbrev rawProof := whole over type.index start.value (start_index type start)

include index in
private theorem fits : (rawProof type start).thenMap (pathMorphism (over (P := P))) =
    (constantMorphism (input type start)).thenMap (pathMorphism domainRead.index) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d probe
  have observation := congrArg (fun map => (map.map X).apply probe)
    (whole_index (over (P := P)) type.index start.value (start_index type start))
  have indexRead := congrArg (fun map : Morphism (input type start) (indices P.paths) => (map.map X).apply probe) index.symm
  exact observation.trans ((congrArg (fun point => ((indices P.paths).space X).restrict point BoundSides.CubeSub.weaken)
    indexRead).trans ((domainRead.index.map X).natural probe BoundSides.CubeSub.weaken))

/-- The entire newly bound proof is an evaluated path in the opened
    domain. Its native image is the original already represented path. -/
def boundPath : Morphism (input type start) (pathShape (localTotal type start domainRead)) :=
  lift (pathCartesian (display type start domainRead).cartesian) (constantMorphism (input type start)) (rawProof type start)
    (fits type start domainRead index)

theorem boundPath_base : (boundPath type start domainRead index).thenMap (pathMorphism (localProjection type start domainRead)) =
    constantMorphism (input type start) :=
  lift_parameter _ _ _ _

theorem boundPath_native : (boundPath type start domainRead index).thenMap (pathMorphism (display type start domainRead).read) =
    rawProof type start :=
  lift_payload _ _ _ _

private abbrev originalEnd (side : Bool) :=
  (rawProof type start).thenMap (endpointMorphism (SignatureNativePrefixExpressions.totals P.paths) side)

variable (side : Bool)

theorem boundPath_end_base :
    ((boundPath type start domainRead index).thenMap (endpointMorphism (localTotal type start domainRead) side)).thenMap
      (localProjection type start domainRead) = Morphism.id (input type start) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d probe
  let map := (localProjection type start domainRead).map X
  let path := ((boundPath type start domainRead index).map X).apply probe
  exact (map.natural path (BoundSides.CubeSub.close side)).symm.trans
    ((congrArg (fun point => ((input type start).space X).restrict point (BoundSides.CubeSub.close side))
      (congrArg (fun move => (move.map X).apply probe) (boundPath_base type start domainRead index))).trans
      (restrict_weaken_close ((input type start).space X) probe side))

theorem boundPath_end_native :
    ((boundPath type start domainRead index).thenMap (endpointMorphism (localTotal type start domainRead) side)).thenMap
      (display type start domainRead).read = originalEnd type start side := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d probe
  let map := (display type start domainRead).read.map X
  let path := ((boundPath type start domainRead index).map X).apply probe
  exact (map.natural path (BoundSides.CubeSub.close side)).symm.trans
    (congrArg (fun point => ((SignatureNativePrefixExpressions.totals P.paths).space X).restrict point (BoundSides.CubeSub.close side))
      (congrArg (fun move => (move.map X).apply probe) (boundPath_native type start domainRead index)))

theorem boundPath_lower :
    ((boundPath type start domainRead index).thenMap (endpointMorphism (localTotal type start domainRead) false)).thenMap
      (display type start domainRead).read = (prior type start).thenMap start.value :=
  (boundPath_end_native type start domainRead index false).trans
    (whole_lower (over (P := P)) type.index start.value (start_index type start))

theorem boundPath_upper :
    ((boundPath type start domainRead index).thenMap (endpointMorphism (localTotal type start domainRead) true)).thenMap
      (display type start domainRead).read = value type start :=
  boundPath_end_native type start domainRead index true

end
end NatCubical.Glue.Sections.SignatureNativeRawMotiveWholePath
