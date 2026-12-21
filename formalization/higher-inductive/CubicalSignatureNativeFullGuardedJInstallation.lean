import CubicalSignatureNativeFullGuardedJReflexivity
import CubicalSignatureNativePrefixMemberIdentityTerminal
import CubicalSignatureNativePrescribedResolutionPullbacks
import CubicalSignatureNativeGuardResolutionSites

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJInstallation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixPaths (Name Total)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeFullGuardedJReflexivity (rule point point_index index resolution presentation prescribe)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixMemberIdentityPathNames (Probe PointNaming naming)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixMemberIdentityTerminal (WeakenedThinAlong pathSingleton toTerminalFibres)
open SignatureNativePrefixGuardedEndpoints (TerminalFibres adjoin)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

private def cubeName {S : Context.{u}} {d : Nat} (point : S.At d) : Map (cubeParameters.{u+1} d) S where
  apply cube := (nameMap point).apply cube.down
  natural cube sub := (nameMap point).natural cube.down sub

private theorem cubeName_then {S T : Context.{u}} {d : Nat} (point : S.At d) (map : Map S T) :
    (cubeName point).thenMap map = cubeName (map.apply point) := by
  apply Map.equal_of_apply_eq
  intro e cube
  rcases cube with ⟨cube⟩
  induction cube using Quot.ind with
  | mk sub => exact (map.natural point sub).symm

private theorem cubeName_generic {S : Context.{u}} {d : Nat} (point : S.At d) :
    (cubeName point).apply ⟨genericCube d⟩ = point :=
  nameMap_generic point

private def namedProbe {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat} (probe : Probe (projection P.paths) f d) :
    Name (P.carrier.map f) (P.carrier.map (P.paths f).left) (P.paths f).indexLine (cubeParameters.{u+1} d) where
  index := cubeName probe.base
  value := cubeName probe.cap
  line := cubeName probe.full
  over := (cubeName_then probe.cap (P.carrier.obj X).projection.value).trans
    ((congrArg cubeName probe.cap_over).trans (cubeName_then probe.base (P.carrier.map (P.paths f).left).index.value).symm)
  starts := (cubeName_then (S := paths (Total (P.carrier.obj Y))) (d := d) probe.full (endpoint _ false)).trans
    ((congrArg (cubeName (d := d)) probe.starts).trans (cubeName_then probe.cap (P.carrier.map f).total.value).symm)
  projects := (cubeName_then (d := d) probe.full (applyPaths (P.carrier.obj Y).projection.value)).trans
    ((congrArg (cubeName (d := d)) probe.full_over).trans (cubeName_then probe.base (P.paths f).indexLine).symm)

/-- The original prefix's native mapping path supplies operand naming in
    every cube degree, including all three original coordinates. -/
def nativeNames : PointNaming (projection P.paths) where
  value {_ _} f {_} probe := ((P.paths f).read (namedProbe f probe)).apply ⟨genericCube _⟩
  atBase {_ _} f {_} probe :=
    (congrArg (fun map => map.apply ⟨genericCube _⟩) ((P.paths f).read_index (namedProbe f probe))).trans
      (cubeName_generic probe.base)
  atCap {_ _} f {_} probe :=
    (congrArg (fun map => map.apply ⟨genericCube _⟩) ((P.paths f).read_left (namedProbe f probe))).trans
      (cubeName_generic probe.cap)
  atFull {_ _} f {_} probe :=
    (congrArg (fun map => map.apply ⟨genericCube _⟩) ((P.paths f).read_line (namedProbe f probe))).trans
      (cubeName_generic (S := paths (Total (P.carrier.obj _))) probe.full)
  ext {_ _} f {d first next} base cap full := by
    have names := (P.paths f).ext (a := cubeName first) (b := cubeName next)
      ((cubeName_then first _).trans ((congrArg cubeName base).trans (cubeName_then next _).symm))
      ((cubeName_then first _).trans ((congrArg cubeName cap).trans (cubeName_then next _).symm))
      ((cubeName_then first _).trans ((congrArg cubeName full).trans (cubeName_then next _).symm))
    exact (cubeName_generic first).symm.trans
      ((congrArg (fun map => map.apply ⟨genericCube d⟩) names).trans (cubeName_generic next))

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base)

private abbrev ends : Bool → Morphism (resolution earlier face).arity (totals P.paths) := fun _ => point earlier face

private theorem typed (side : Bool) : (ends earlier face side).thenMap (projection P.paths) = index earlier face :=
  point_index earlier face

def names :=
  naming (native P.paths) (index earlier face) (ends earlier face) (typed earlier face) (nativeNames (P := P))

private theorem terminalInjective (d : Nat) :
    Function.Injective (@((projection P.paths).map P.terminal.obj).apply d) := by
  intro first next same
  exact (congrArg (fun map => map.apply first) P.terminal.retract).symm.trans
    ((congrArg P.terminal.sectionMap.apply same).trans (congrArg (fun map => map.apply next) P.terminal.retract))

/-- The inherited terminal carrier has exactly one payload at every
    demanded index, so the actual compact identity fibres are terminal. -/
def terminalFibres : TerminalFibres (rule earlier face) P.terminal.obj :=
  toTerminalFibres (rule earlier face) P.terminal.obj
    (pathSingleton (native P.paths) (index earlier face) (ends earlier face) (typed earlier face) P.terminal.obj
      ((rule earlier face).result.map P.terminal.obj)
      (by
        intro d parameter first next left right
        exact terminalInjective _ (left.trans right.symm)))

open SignatureNativePrefixMemberIdentityPullbacks (endpointPullback)

/-- Exact support of the identity output follows from the support of
    the actual fully resolved arguments and the two native carriers. -/
def endpointSupport (supported : P.Supported (resolution earlier face).arity) :
    EndpointSupport P (presentation earlier face).endpoint :=
  fun a b fib =>
    endpointPullback (native P.paths) (index earlier face) (ends earlier face) (typed earlier face)
      (P.pullback a b fib).1.cone (supported a b fib)
      (P.generated_supported .total a b fib) (P.generated_supported .index a b fib)

/-- The concrete compact guarded rule is a genuine next native prefix
    once its full input is supported at the old matching pullbacks. -/
def installOfSupport (supported : P.Supported (resolution earlier face).arity) : Prefix B :=
  adjoin (rule earlier face) (names earlier face) (terminalFibres earlier face) supported
    (endpointSupport earlier face supported)

open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixShapePullbacks (compatibility_pullback path_pullback)
open SignatureNativePrefixArityLimits (pullback left right square lift_left lift_right pathShape endpointMorphism)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open SignatureNativePrefixMemberIdentityPullbacks (transport)
open SignatureNativePrefixFillerArities (fillers request lower lowerRequests)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixNativeResolvedCall (chosen display meaning motion)
open SignatureNativePrefixResolvedMemberJCall (name)
open SignatureNativeRawMemberJCoherence (carrierArgument)

private def supportedPullback {L R D : Shape P.paths} (left : Morphism L D) (right : Morphism R D)
    (first : P.Supported L) (next : P.Supported R) (base : P.Supported D) : P.Supported (pullback left right) :=
  fun a b fib => compatibility_pullback (P.pullback a b fib).1.cone left right
    (first a b fib) (next a b fib) (base a b fib)

private def supportedPath {S : Shape P.paths} (support : P.Supported S) : P.Supported (pathShape S) :=
  fun a b fib => path_pullback (P.pullback a b fib).1.cone (support a b fib)

/-- Pullback support follows from an actual Cartesian comparison to the
    native carriers, with no requirement on the choice of fibre filler. -/
def supportedCartesian {V S E I : Shape P.paths}
    {base : Morphism V S} {over : Morphism E I} {index : Morphism S I} {read : Morphism V E}
    (cartesian : Cartesian base over index read) (source : P.Supported S) (target : P.Supported E) (indices : P.Supported I) :
    P.Supported V := by
  let agreement := fun X : P.models.Obj => congrArg (fun move => move.map X) cartesian.square.symm
  let named := SignatureNativePrefixArityLimits.lift index over base read agreement
  let fits : (right index over).thenMap over = (left index over).thenMap index :=
    Morphism.ext (funext (square index over)).symm
  let restore := SignatureNativePrefixEvaluatedFibreLifts.lift cartesian (left index over) (right index over) fits
  have toLeft : named.thenMap (left index over) = base :=
    Morphism.ext (funext (lift_left index over base read agreement))
  have toRight : named.thenMap (right index over) = read :=
    Morphism.ext (funext (lift_right index over base read agreement))
  have restores : named.thenMap restore = Morphism.id V :=
    SignatureNativePrefixEvaluatedFibreLifts.unique cartesian
      ((congrArg named.thenMap (SignatureNativePrefixEvaluatedFibreLifts.lift_parameter cartesian
        (left index over) (right index over) fits)).trans toLeft)
      ((congrArg named.thenMap (SignatureNativePrefixEvaluatedFibreLifts.lift_payload cartesian
        (left index over) (right index over) fits)).trans toRight)
  exact fun {_ _ _} a b fib => transport named restore restores (P.pullback a b fib).1.cone
    (supportedPullback index over source target indices a b fib)

private def fillerSupported {S V Q : Shape P.paths} (over : Morphism V Q) (cap : Morphism S V)
    (trace : Morphism S (pathShape Q)) (boundary : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
    (source : P.Supported S) (values : P.Supported V) (base : P.Supported Q) :
    P.Supported (fillers over cap trace boundary) :=
  supportedPullback (request over cap trace boundary) (lower over)
    source (supportedPath values)
    (supportedPullback over (endpointMorphism Q false) values (supportedPath base) base)

private abbrev selectedMotive := chosen type earlier.start earlier.call
private abbrev motiveNames := earlier.prepared.names (selectedMotive earlier)
private abbrev motiveDisplay := display type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier)

private def basedSupported : P.Supported (opened type earlier.start).input :=
  P.generated_supported (opened type earlier.start).generated

private def motiveSupported :
    P.Supported (SignatureNativePrefixResolvedMemberJ.motiveTotal type earlier.start
      (meaning type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier))
      (motion type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier))) :=
  supportedCartesian (motiveDisplay earlier).cartesian (basedSupported earlier)
    (P.generated_supported .total) (P.generated_supported .index)

/-- The two literal pullbacks forming the checked J roof preserve the
    original matching cone, including the evaluated motive total. -/
def jSupported : P.Supported earlier.evaluate.resolution.arity :=
  supportedPullback (name type earlier.start earlier.call earlier.represented)
    (carrierArgument type earlier.start earlier.call earlier.prepared.code.index
      (motiveNames earlier) earlier.prepared.method earlier.prepared.typed)
    (P.generated_supported site.generated)
    (fillerSupported _ _ _ _ (basedSupported earlier) (motiveSupported earlier) (basedSupported earlier))
    (basedSupported earlier)

private abbrev guardRoof := SignatureNativeGuardedLocalizedJReflexivity.roof earlier face

def localSupported : P.Supported (guardRoof earlier face).resolution.arity :=
  supportedPullback (guardInclusion site.input site.parameter face) earlier.evaluate.resolution.toArgument
    (P.generated_supported (.guard site.parameter face site.generated)) (jSupported earlier)
    (P.generated_supported site.generated)

private abbrev tableResolution := SignatureNativeGuardResolutionExtension.extend site.parameter face (guardRoof earlier face).resolution

def tableSupported : P.Supported (tableResolution earlier face).arity :=
  fun a b fib => SignatureNativeGuardResolutionSites.preserves site.parameter face (guardRoof earlier face).resolution
    (P.pullback a b fib).1.cone (P.generated_supported site.generated a b fib) (localSupported earlier face a b fib)

/-- The full pinned argument keeps the actual earlier matching pullback.
    Its guard prescription is tested at the two original cone legs. -/
def inputSupported : P.Supported (resolution earlier face).arity :=
  fun a b fib => SignatureNativePrescribedResolutionPullbacks.preserves (prescribe earlier face) (P.pullback a b fib).1.cone
    (supportedPullback (tableResolution earlier face).toArgument earlier.evaluate.resolution.toArgument
      (tableSupported earlier face) (jSupported earlier) (P.generated_supported site.generated) a b fib)

def install : Prefix B := installOfSupport earlier face (inputSupported earlier face)

open SignatureNativeGuardedLocalizedJReflexivity (GuardRead)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureBasedSourceReindex (universeRead)

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

/-- Each actually installed constructor has the compiled guarded value
    at the original named cube and reads the same whole lexical proof. -/
theorem installed_guard_proof (X : (install earlier face).models.Obj) {d : Nat}
    (cube : ((onFace site face).input.space X.old).At d) :
    (nativeObservation (P := P) X.old).apply
      (((SignatureNativeFullGuardedJReflexivity.decode earlier face).map X.old).apply
        (X.value.apply (((rule earlier face).includeGuard.map X.old).apply
          (((SignatureNativeFullGuardedJReflexivity.nameGuard earlier face).map X.old).apply
            ((SignatureNativeFullGuardedJReflexivity.chosenGuard earlier face X.old).apply cube))))) =
      (universeRead written.code.name).apply
        (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
          ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply
            (((onFace site face).chart X.old).apply cube))).2.value) := by
  let named := ((SignatureNativeFullGuardedJReflexivity.nameGuard earlier face).map X.old).apply
    ((SignatureNativeFullGuardedJReflexivity.chosenGuard earlier face X.old).apply cube)
  have exactRead := congrArg (fun map => map.apply named) X.onBoundary
  exact (congrArg (fun result => (nativeObservation (P := P) X.old).apply
    (((SignatureNativeFullGuardedJReflexivity.decode earlier face).map X.old).apply result)) exactRead).trans
    (SignatureNativeFullGuardedJReflexivity.original_proof_reads earlier face written X.old cube)

/-- The original checked guard entry installs the actual relative
    identity constructor with all native matching data assembled. -/
def compile (annotation : RawTerm) : Option (GuardRead earlier annotation face × Prefix B) :=
  (SignatureNativeFullGuardedJReflexivity.compile earlier face annotation).map fun result =>
    (result.1, install earlier face)

theorem compile_replays :
    compile earlier face annotation =
      some (SignatureNativeGuardedLocalizedJReflexivity.ofChecked earlier written face, install earlier face) := by
  rw [compile, SignatureNativeFullGuardedJReflexivity.compile_replays earlier face written]
  rfl

theorem compile_exact :
    (compile earlier face annotation).isSome ↔ (SignatureNativeLocalizedJReflexivity.read earlier annotation).isSome := by
  rw [compile, Option.isSome_map]
  exact SignatureNativeFullGuardedJReflexivity.compile_exact earlier face

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJInstallation
