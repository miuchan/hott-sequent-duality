import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativePrefixEvaluatedFibreLifts
import CubicalSignatureNativePrefixEndpointMotionSubstitution
import CubicalSignatureNativePrefixTermExpressions
import CubicalSignatureNativePrefixInfinitaryCodeSemantics

namespace NatCubical.Glue.Sections.SignatureNativePrefixNativePullbackDisplays

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open SignatureNativeDependentSortDisplays (fibrant classify pack unpack pack_projection unpack_pack pack_unpack)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open SignatureNativeCodeLineGeometry (classify_reindex)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  (index : Morphism S (indices P.paths))

/-- A small evaluated display that is actually a Cartesian reading of the
    native carrier. The universal output observation retains the payload. -/
structure NativePullback (entry : Endpoint S) where
  motion : Motions entry
  read : Morphism (total entry motion) (totals P.paths)
  cartesian : Cartesian (projection entry motion) (SignatureNativePrefixExpressions.projection P.paths) index read
  payload : ∀ X, (read.map X).thenMap (nativeObservation X) = (Russell.classifyTotal (entry.family X)).value

def NativePullback.retag {entry next : Endpoint S} (same : entry = next) :
    NativePullback index entry → NativePullback index next := by
  cases same
  exact id

private abbrev display := native P.paths

/-- Select the actual carrier family at the evaluated index expression. -/
abbrev endpoint : Endpoint S := reindex (display (P := P)).endpoint index

abbrev motion := reindexMotions (display (P := P)).endpoint index (display (P := P)).motions

private def includeTotal : Morphism (total (endpoint index) (motion index)) (display (P := P)).packed where
  map X := (includeFamily (display (P := P)).endpoint index X).value
  natural f := (change_reads (display (P := P)).endpoint index f).symm
  preserves f := (reindexMotions_reads (display (P := P)).endpoint index (display (P := P)).motions f).symm

abbrev read := (includeTotal index).thenMap (display (P := P)).unpack

private theorem square : (read index).thenMap (SignatureNativePrefixExpressions.projection P.paths) =
    (projection (endpoint index) (motion index)).thenMap index := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let outside := (includeFamily (display (P := P)).endpoint index X).value.apply point
  exact (congrArg (fun map => map.apply outside) ((display (P := P)).over X)).trans
    ((includeFamily (display (P := P)).endpoint index X).over point)

private theorem lift_fits (X : P.models.Obj) {d : Nat} (parameter : (S.space X).At d)
    (value : ((totals P.paths).space X).At d)
    (fits : (P.carrier.obj X).projection.value.apply value = (index.map X).apply parameter) :
    (fibrant (P.carrier.obj X)).family.projection.apply ((pack (P.carrier.obj X)).apply value) =
      (index.map X).apply parameter :=
  (congrArg (fun map => map.apply value) (pack_projection (P.carrier.obj X))).trans fits

private def lifts (X : P.models.Obj) : (⟨(read index).map X, fun point =>
    congrArg (fun move => (move.map X).apply point) (square index)⟩ :
      FamilyMap ((projection (endpoint index) (motion index)).map X)
        ((SignatureNativePrefixExpressions.projection P.paths).map X) (index.map X)).Lift := by
  let native := P.carrier.obj X
  let lift := (fibrant native).family.reindexLift (index.map X)
  exact {
    lift := fun parameter value fits => lift.lift parameter ((pack native).apply value) (lift_fits index X parameter value fits)
    lift_parameter := fun parameter value fits => lift.lift_parameter _ _ (lift_fits index X parameter value fits)
    lift_value := fun parameter value fits =>
      (congrArg (unpack native).apply (lift.lift_value _ _ (lift_fits index X parameter value fits))).trans
        (unpack_pack native value)
    ext := fun {d} {first next} indexEq payloadEq => lift.ext indexEq
      ((pack_unpack native ((includeFamily (display (P := P)).endpoint index X).value.apply first)).symm.trans
        ((congrArg (pack native).apply payloadEq).trans
          (pack_unpack native ((includeFamily (display (P := P)).endpoint index X).value.apply next)))) }

def actual : NativePullback index (endpoint index) where
  motion := motion index
  read := read index
  cartesian := ⟨square index, lifts index⟩
  payload X := by
    let model := P.carrier.obj X
    let lifted := includeFamily (display (P := P)).endpoint index X
    have reads : ((read index).map X).thenMap (nativeObservation X) =
        lifted.value.thenMap (Russell.classifyTotal (fibrant model)).value := by
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (Russell.classifyTotal (fibrant model)).value.apply (pack_unpack model (lifted.value.apply point))
    exact reads.trans (ambient_universal (fibrant model) ((endpoint index).family X) (index.map X) rfl)

variable {host : Host.{u}} {scope : Scope.{u}} (site : Site P.paths scope) {written : RawTerm}
  (code : Term scope.total russellUniverse.{u}) (checked : RawTerm.code host scope written = some code)

private theorem selected_name (index : Morphism site.input (indices P.paths))
    (names : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (P.carrier.obj X))) (X : P.models.Obj) :
    ((endpoint index).family X).classify = (site.chart X).thenMap code.name :=
  (classify_reindex (fibrant (P.carrier.obj X)) (index.map X)).trans (names X).symm

/-- Interpret the actual checked lexical code by its represented native
    index. Strict fibre arrows are inherited from the native carrier. -/
def meaning (index : Morphism site.input (indices P.paths))
    (names : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (P.carrier.obj X))) :
    Meaning host site written :=
  ⟨code, checked, Action.ofEndpoint site (endpoint index) (selected_name site code index names)⟩

def meaningPullback (index : Morphism site.input (indices P.paths))
    (names : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (P.carrier.obj X))) :
    NativePullback index (meaning site code checked index names).endpoint :=
  NativePullback.retag index (Action.ofEndpoint_exact site (endpoint index) (selected_name site code index names)).symm
    (actual index)

end
end NatCubical.Glue.Sections.SignatureNativePrefixNativePullbackDisplays
