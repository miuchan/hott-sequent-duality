import CubicalSignatureNativeAnchoredJReturnRoof
import CubicalSignatureNativeUniformArityDescent

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJCoverDescent

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof includeMaps localized Uniform shapes)
open SignatureNativeUniformArityDescent (ConstantOnFibres descend descends descend_reads cancel)
open SignatureNativeAnchoredJReturnRoof (fixedRoof native nativeSection_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)
open GuardedCarrierReflection

universe u

noncomputable section

variable {G : Context.{u}} (code : Map G russellUniverse.{u})

def capUpper : Map (Binder.codes code).scope russellUniverse.{u} :=
  ⟨fun value => ((Binder.codes code).endpoint.apply value).2,
    fun value sub => congrArg Sigma.snd ((Binder.codes code).endpoint.natural value sub)⟩

/-- The exact request consists of a complete original based proof and a path from its upper endpoint. -/
abbrev Requests := (endpoint russellUniverse.{u} false).pullback (capUpper code)

def cap : Map (Requests code) (Binder.codes code).scope :=
  (endpoint russellUniverse.{u} false).pullbackProjection (capUpper code)

def trace : Map (Requests code) (paths russellUniverse.{u}) :=
  (endpoint russellUniverse.{u} false).pullbackForget (capUpper code)

def upper : NamedLine (Requests code) russellUniverse.{u} :=
  ⟨(trace code).apply, (trace code).natural, fun side => (trace code).thenMap (endpoint russellUniverse.{u} side), fun _ _ => rfl⟩

abbrev old := (cap code).thenMap (Binder.codes code).forget

theorem cap_reads {d : Nat} (p : (Requests code).At d) :
    ((Binder.codes code).endpoint.apply ((cap code).apply p)).2 = ((upper code).endpoint false).apply p := p.property.symm

section Native

variable {B : Context.{u}} {P : Prefix B} {S D : Shape P.paths}

/-- Pair independently represented native input components with their actual endpoint check. -/
def pair (wholeCap : Morphism S (external P.paths (Binder.codes code).scope))
    (upperTrack : Morphism S (external P.paths (paths russellUniverse.{u})))
    (starts : upperTrack.thenMap (externalMap (endpoint russellUniverse.{u} false)) = wholeCap.thenMap (externalMap (capUpper code))) :
    Morphism S (external P.paths (Requests code)) where
  map X := ⟨fun p => ⟨((wholeCap.map X).apply p, (upperTrack.map X).apply p), congrArg (fun m => (m.map X).apply p) starts⟩,
    fun p sub => Subtype.ext (Prod.ext ((wholeCap.map X).natural p sub) ((upperTrack.map X).natural p sub))⟩
  natural f := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply p) (wholeCap.natural f)) (congrArg (fun m => m.apply p) (upperTrack.natural f)))
  preserves f := Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply p) (wholeCap.preserves f)) (congrArg (fun m => m.apply p) (upperTrack.preserves f)))

theorem pair_cap (wholeCap : Morphism S (external P.paths (Binder.codes code).scope))
    (upperTrack : Morphism S (external P.paths (paths russellUniverse.{u})))
    (starts : upperTrack.thenMap (externalMap (endpoint russellUniverse.{u} false)) = wholeCap.thenMap (externalMap (capUpper code))) :
    (pair code wholeCap upperTrack starts).thenMap (externalMap (cap code)) = wholeCap := rfl

theorem pair_track (wholeCap : Morphism S (external P.paths (Binder.codes code).scope))
    (upperTrack : Morphism S (external P.paths (paths russellUniverse.{u})))
    (starts : upperTrack.thenMap (externalMap (endpoint russellUniverse.{u} false)) = wholeCap.thenMap (externalMap (capUpper code))) :
    (pair code wholeCap upperTrack starts).thenMap (externalMap (trace code)) = upperTrack := rfl

variable (cover : Resolution S)

/-- Agreement is tested on the actual double overlap, including all cubical probes of all models. -/
def Overlap (read : Morphism cover.arity D) : Prop :=
  (left cover.toArgument cover.toArgument).thenMap read = (right cover.toArgument cover.toArgument).thenMap read

theorem overlap_iff (read : Morphism cover.arity D) : Overlap cover read ↔ ConstantOnFibres cover.toArgument read := by
  constructor
  · intro compatible X d a b equal
    let corner : ((pullback cover.toArgument cover.toArgument).space X).At d := ⟨(a, b), equal.symm⟩
    exact congrArg (fun map => (map.map X).apply corner) compatible
  · intro constant
    exact Morphism.ext (funext fun X => Map.equal_of_apply_eq fun corner => constant X corner.property.symm)

variable (localCap : Morphism cover.arity (external P.paths (Binder.codes code).scope))
  (localTrace : Morphism cover.arity (external P.paths (paths russellUniverse.{u})))
  (localStarts : localTrace.thenMap (externalMap (endpoint russellUniverse.{u} false)) = localCap.thenMap (externalMap (capUpper code)))

private def localRequest := pair code localCap localTrace localStarts

variable (capOverlap : Overlap cover localCap) (traceOverlap : Overlap cover localTrace)

include capOverlap traceOverlap in
private theorem pairedOverlap : Overlap cover (localRequest code cover localCap localTrace localStarts) := by
  apply (overlap_iff cover _).mpr
  intro X d a b equal
  exact Subtype.ext (Prod.ext ((overlap_iff cover localCap).mp capOverlap X equal)
    ((overlap_iff cover localTrace).mp traceOverlap X equal))

/-- The actual checked cap and upper trace descend together from separate overlap checks. -/
def request : Morphism S (external P.paths (Requests code)) :=
  descend cover (localRequest code cover localCap localTrace localStarts)
    ((overlap_iff cover _).mp (pairedOverlap code cover localCap localTrace localStarts capOverlap traceOverlap))

theorem request_replays : cover.toArgument.thenMap (request code cover localCap localTrace localStarts capOverlap traceOverlap) =
    localRequest code cover localCap localTrace localStarts :=
  descends cover _ _

theorem request_unique (other : Morphism S (external P.paths (Requests code)))
    (replays : cover.toArgument.thenMap other = localRequest code cover localCap localTrace localStarts) :
    other = request code cover localCap localTrace localStarts capOverlap traceOverlap :=
  cancel cover (replays.trans (request_replays code cover localCap localTrace localStarts capOverlap traceOverlap).symm)

variable (motive : MotiveJudgement (Binder.codes code))

/-- A cover-local request computes via its literal supported roof, even before testing strict descent. -/
def coveredReturn : Roof S (external P.paths motive.family.family.total) :=
  (⟨cover, localRequest code cover localCap localTrace localStarts⟩ : Roof S (external P.paths (Requests code))).compose
    (fixedRoof P.paths (old code) (cap code) rfl (upper code) (cap_reads code) motive)

def strictReturn : Roof S (external P.paths motive.family.family.total) :=
  native P.paths (old code) (cap code) rfl (upper code) (cap_reads code) motive
    (request code cover localCap localTrace localStarts capOverlap traceOverlap)

/-- Reading the entire local request, or the descended native request, yields the same localized J result. -/
theorem coveredReturn_descends : (coveredReturn code cover localCap localTrace localStarts motive).localizedMap =
    (strictReturn code cover localCap localTrace localStarts capOverlap traceOverlap motive).localizedMap := by
  let onCover : Roof S (external P.paths (Requests code)) := ⟨cover, localRequest code cover localCap localTrace localStarts⟩
  let named := request code cover localCap localTrace localStarts capOverlap traceOverlap
  let action := fixedRoof P.paths (old code) (cap code) rfl (upper code) (cap_reads code) motive
  have replay := Roof.localized_prescribed onCover named
    (request_replays code cover localCap localTrace localStarts capOverlap traceOverlap).symm
  have readNamed := Roof.localized_prescribed (Roof.direct named) named
    (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))
  exact (Roof.localized_compose onCover action).trans
    ((congrArg (fun value => (localized P.paths).thenDo value action.localizedMap) (replay.trans readNamed.symm)).trans
      (Roof.localized_compose (Roof.direct named) action).symm)

end Native

section CommonRefinement

variable {B : Context.{u}} {P : Prefix B} {S D : Shape P.paths} (first last : Roof S D)

open SignatureNativePrefixArityLimits (right)

/-- Two uniform roofs with compatible exact reads on the literal common cover give the same localized result. -/
theorem roofs_agree_on_overlap
    (agrees : (left first.resolution.toArgument last.resolution.toArgument).thenMap first.read =
      (right first.resolution.toArgument last.resolution.toArgument).thenMap last.read) :
    first.localizedMap = last.localizedMap := by
  let l := left first.resolution.toArgument last.resolution.toArgument
  let r := right first.resolution.toArgument last.resolution.toArgument
  let combined := SignatureNativeResolutionLocalization.extend first.resolution
    (SignatureNativeResolutionLocalization.reindex last.resolution first.resolution.toArgument)
  let common : Roof S D := ⟨combined, l.thenMap first.read⟩
  have sameBase : l.thenMap first.resolution.toArgument = r.thenMap last.resolution.toArgument :=
    Morphism.ext (funext (square first.resolution.toArgument last.resolution.toArgument))
  have leftReads := Roof.refine_reads (includeMaps P.paths) (Localization.inverts (D := shapes P.paths) Uniform)
    common first l rfl rfl
  have rightReads := Roof.refine_reads (includeMaps P.paths) (Localization.inverts (D := shapes P.paths) Uniform)
    common last r sameBase.symm agrees.symm
  exact leftReads.symm.trans rightReads

end CommonRefinement

section IndependentCovers

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (first last : Resolution S)
  (firstCap : Morphism first.arity (external P.paths (Binder.codes code).scope))
  (firstTrace : Morphism first.arity (external P.paths (paths russellUniverse.{u})))
  (firstStarts : firstTrace.thenMap (externalMap (endpoint russellUniverse.{u} false)) = firstCap.thenMap (externalMap (capUpper code)))
  (lastCap : Morphism last.arity (external P.paths (Binder.codes code).scope))
  (lastTrace : Morphism last.arity (external P.paths (paths russellUniverse.{u})))
  (lastStarts : lastTrace.thenMap (externalMap (endpoint russellUniverse.{u} false)) = lastCap.thenMap (externalMap (capUpper code)))
  (motive : MotiveJudgement (Binder.codes code))

open SignatureNativePrefixArityLimits (right)

variable
  (capAgrees : (left first.toArgument last.toArgument).thenMap firstCap = (right first.toArgument last.toArgument).thenMap lastCap)
  (traceAgrees : (left first.toArgument last.toArgument).thenMap firstTrace = (right first.toArgument last.toArgument).thenMap lastTrace)

include capAgrees traceAgrees in
/-- Independent coverings produce the same localized J value when the original cap and upper trace agree on their common cover. -/
theorem coveredReturns_agree : (coveredReturn code first firstCap firstTrace firstStarts motive).localizedMap =
    (coveredReturn code last lastCap lastTrace lastStarts motive).localizedMap := by
  let before : Roof S (external P.paths (Requests code)) := ⟨first, localRequest code first firstCap firstTrace firstStarts⟩
  let after : Roof S (external P.paths (Requests code)) := ⟨last, localRequest code last lastCap lastTrace lastStarts⟩
  let fixed := fixedRoof P.paths (old code) (cap code) rfl (upper code) (cap_reads code) motive
  have agrees : (left first.toArgument last.toArgument).thenMap before.read =
      (right first.toArgument last.toArgument).thenMap after.read :=
    Morphism.ext (funext fun X => Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
      (congrArg (fun m => (m.map X).apply p) capAgrees) (congrArg (fun m => (m.map X).apply p) traceAgrees)))
  exact (Roof.localized_compose before fixed).trans
    ((congrArg (fun value => (localized P.paths).thenDo value fixed.localizedMap) (roofs_agree_on_overlap before after agrees)).trans
      (Roof.localized_compose after fixed).symm)

end IndependentCovers

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJCoverDescent
