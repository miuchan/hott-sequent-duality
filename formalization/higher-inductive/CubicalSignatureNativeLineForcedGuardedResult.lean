import CubicalSignatureNativeInhabitedGuardedUnitTape
import CubicalSignatureNativeCheckedEndpointGeometry
import CubicalSignatureNativeNamedRoofResolution
import CubicalSignatureNativeNonIsomorphicSpanGlueExample
import CubicalSignatureNativePrefixCodeLineSingletonRoofs
import CubicalSignatureNativePrefixCodeLineContractedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeLineForcedGuardedResult

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths declared_matching)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixEndpointTotals (Motions total ofExact)
open SignatureNativePrefixEndpointPathNames (Naming ofExactPaths)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport cones)
open SignatureNativePrefixCodeLineSingletonTerminal (choice)
open SignatureNativePrefixCodeLineKanRealignment (repairs)
open SignatureNativeMixedCodeLineNamedExtension (withNamed)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePrefixExternalPiTerminal (unit)
open SignatureNativePrefixCodeLineSingletonRoofs (wholeUniform)
open SignatureNativePrefixCodeLineContractedRoofs (reindexUniform)
open SignatureNativePrefixCylinders (signed)
open SignatureNativeRoofResolutionGeometry (Geometry universeStep)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeGuardedResultSynthesis (Result)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

noncomputable section

abbrev base : Context.{0} := SignatureNativeInhabitedGuardedUnitTape.point
abbrev native := Prefix.native base
abbrev arity := external native.paths base
private def generated : Generated native.paths arity := .fixed base
abbrev prior := native.adjoinUniverse arity
abbrev site := weaken arity arity
private def siteGenerated : Generated prior.paths site := .fixed base
private abbrev unitValue := unitFamily base

/-- The actual line connects the original unit to a freely selected
    universe family. Its upper result need not be strictly singleton. -/
def ends : Bool → Endpoint site
  | false => fixed (P := prior.paths) unitValue
  | true => declared native arity

def motions : ∀ side, Motions (ends side)
  | false => SignatureNativeInhabitedGuardedUnitTape.rawMotions prior
  | true => ofExact _ (declared_paths native arity)

def names : ∀ side, Naming (ends side) (motions side)
  | false => SignatureNativeInhabitedGuardedUnitTape.rawNames prior
  | true => ofExactPaths _ (declared_paths native arity)

private def support : ∀ side, EndpointSupport prior (ends side)
  | false => (SignatureNativeInhabitedGuardedUnitTape.rawCertificate prior).support
  | true => declared_matching native arity (native.generated_supported generated)

private abbrev terminal := choice prior ends fun side =>
  match side with
  | false => unit _ rfl
  | true => unit _ rfl

private abbrev selectedCones := cones prior ends (prior.generated_supported siteGenerated) support
  (repairs prior ends (prior.generated_supported siteGenerated) support)

/-- The actual installed named line prefix, with all original
    native/declared matching tests and both prescribed endpoints. -/
abbrev linePrefix := withNamed prior ends terminal motions names selectedCones

private abbrev before := universeStep (SignatureNativeRoofResolutionGeometry.native base) generated

private theorem oldSource : ∀ side, Source before (ends side) (motions side)
  | false => SignatureNativeCheckedEndpointGeometry.fixedSource before unitValue
  | true => ⟨SignatureNativePrefixUniversePathSquareAction.declared_motion
      (SignatureNativeRoofResolutionGeometry.native base).square generated,
      SignatureNativePrefixIdentityReversal.declared_reverses (SignatureNativeRoofResolutionGeometry.native base).reversal generated,
      fun _ mark => mark.2⟩

/-- All four geometric operations are the ones of the actual named
    line prefix, with no fibrewise uniqueness assumption on its upper
    endpoint. -/
def geometry : Geometry linePrefix where
  square := SignatureNativeNamedCodeLinePathSquareAction.installGenerated (old := prior) (S := site) (ends := ends) motions names before.square
    terminal selectedCones (fun square side => (oldSource side).square square) siteGenerated
  cancellation := SignatureNativeCodeLineMarkCancellation.named before.cancellation terminal motions names selectedCones
  reversal := SignatureNativeNamedCodeLineIdentityReversal.reversals (old := prior) (S := site) (ends := ends) before.reversal siteGenerated motions names
    (fun X side => (oldSource side).reverse X) terminal selectedCones
  joint X := SignatureNativeNamedCodeLineJointIdentityPathKan.withPrevious
    (old := prior) (ends := ends) terminal motions names selectedCones X (before.joint X.old)

/-- Read the selected upper declared family at the unchanged base of
    a whole line, using the exact old comparison on strict maps. -/
def result : Endpoint (external linePrefix.paths base) where
  family X := X.old.family
  change f := f.native.old.value
  map_id _ := rfl
  map_comp _ _ := rfl

def resultMotions : Motions result where
  value f := (motions true).value f.native.old
  projects f := (motions true).projects f.native.old
  lower f := (motions true).lower f.native.old
  upper f := (motions true).upper f.native.old
  graph f := (motions true).graph f.native.old

def resultNames : Naming result resultMotions where
  value {_ _} f {_} req := (names true).value f.native.old
    ⟨req.base, req.cap, req.full, req.cap_over, req.full_over, req.starts⟩
  atBase {_ _} f {_} req := (names true).atBase f.native.old
    ⟨req.base, req.cap, req.full, req.cap_over, req.full_over, req.starts⟩
  atCap {_ _} f {_} req := (names true).atCap f.native.old
    ⟨req.base, req.cap, req.full, req.cap_over, req.full_over, req.starts⟩
  atFull {_ _} f {_} req := (names true).atFull f.native.old
    ⟨req.base, req.cap, req.full, req.cap_over, req.full_over, req.starts⟩
  ext {_ _} f {_ _ _} := (names true).ext f.native.old

def resultSupport : EndpointSupport linePrefix result :=
  fun a b fib => support true a.native.old b.native.old fib.1

theorem resultTerminal : result.family linePrefix.terminal.obj = unitValue := rfl

/-- A singleton lower endpoint supplies the full projection lifts
    on the actual line, so restricting to its upper endpoint gives
    original uniformity of the declared result at *all* models. -/
def resultUniform (X : Model ends) :
    UniformFillers (over := (result.family X).family.projection) Cofibrations.original :=
  X.atEnd true ▸ reindexUniform X.family ((signed site true).map X.old) (wholeUniform (old := prior) (S := site) (ends := ends) X (unit unitValue rfl))

theorem resultEvidence : Result (P := linePrefix) result :=
  ⟨fun _ mark => mark.1.2, fun X => ⟨resultUniform X⟩⟩

/-- The exact earlier selected squares and reversal read the entire
    upper field under the strict code-line action. -/
theorem resultSource : Source geometry result resultMotions where
  square square := (oldSource true).square ⟨square.source.native.old, square.target.native.old,
    congrArg (fun map => map.native.old) square.commutes⟩
  reverse X := (oldSource true).reverse X.old
  marked := resultEvidence.relative

/-- The prior selected universe really can be nonthin on a whole
    unit-to-declared line. This is the actual Glue family of the
    original marked label collapse. -/
def nonthinModel : Model ends where
  native := ⟨⟨(SignatureNativeMixedTelescopeInitiality.native base).object, SignatureNativeNonSingletonEndpointUniformExample.labels base⟩,
    (SignatureNativeNonIsomorphicSpanGlueExample.line base).whole⟩
  atEnd side := by
    cases side
    · exact (SignatureNativeNonIsomorphicSpanGlueExample.line base).atEnd false
    · exact (SignatureNativeNonIsomorphicSpanGlueExample.line base).atEnd true

theorem result_nonthin : ∃ first next : (result.family nonthinModel).family.total.At 0,
    (result.family nonthinModel).family.projection.apply first =
      (result.family nonthinModel).family.projection.apply next ∧ first ≠ next :=
  ⟨⟨PUnit.unit, fun _ => false⟩, ⟨PUnit.unit, fun _ => true⟩, rfl,
    SignatureNativeNonSingletonEndpointUniformExample.different_labels (A := base) PUnit.unit⟩

end
end NatCubical.Glue.Sections.SignatureNativeLineForcedGuardedResult
