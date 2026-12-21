import CubicalSignatureNativePrefixGuardedRoofComma
import CubicalSignatureNativeRawRoofInitiality
import CubicalSignatureNativePrefixGuardedEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompletedRoofContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin
  EarlierRoof GuardedRoof forgetRoof roofFunctor LeftCap RightWitness complete completionRefinement
  leftCap legMap pulledValue pulled_index pulled_guard jointMap rectifyRoof rectifyRoof_earlier)
open SignatureNativePrefixGuardedRoofComma (Before After compare ReachMonic liftRefinement compare_faithful)
open SignatureNativeGuardedCellFilling (inclusion extend extend_over extend_on_face)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open BrownDenominators (UniformFillers ContractedFibres)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

section Witness

variable (roof : EarlierRoof source target) (cap : LeftCap roof)

private abbrev S := rule.input.space roof.apex
private abbrev E (_roof : EarlierRoof source target) := (entry.family target.old).family.total
private abbrev project (_roof : EarlierRoof source target) := (entry.family target.old).family.projection
private abbrev index := (rule.result.map roof.apex).thenMap (D.change roof.right)
private abbrev face := rule.originalArity.face roof.apex

private def endValue : Bool → Map (S roof) (E roof)
  | false => cap.value.thenMap (entry.change roof.right).value
  | true => pulledValue target roof.right

private theorem endValue_over (side : Bool) : (endValue roof cap side).thenMap (project roof) = index roof := by
  cases side with
  | false =>
    apply Map.equal_of_apply_eq
    intro d point
    exact ((entry.change roof.right).over (cap.value.apply point)).trans
      (congrArg (D.change roof.right).apply (congrArg (fun map => map.apply point) cap.index))
  | true => exact (pulled_index target roof.right).symm

private def request : Map (S roof) (relativeEnds (project roof)) where
  apply value := ⟨((index roof).thenMap (constant _)).apply value, fun side => (endValue roof cap side).apply value,
    fun side => (congrArg (fun map => map.apply value) (endValue_over roof cap side)).trans
      (restrict_weaken_close _ ((index roof).apply value) side).symm⟩
  natural value sub := RelativeEnds.ext (project roof) (((index roof).thenMap (constant _)).natural value sub)
    (funext fun side => (endValue roof cap side).natural value sub)

private abbrev wall := ((rule.includeGuard.map roof.apex).thenMap (pulledValue target roof.right)).thenMap (constant (E roof))

private theorem wall_end (side : Bool) : (rule.includeGuard.map roof.apex).thenMap (endValue roof cap side) =
    (rule.includeGuard.map roof.apex).thenMap (pulledValue target roof.right) := by
  cases side with
  | false => exact (congrArg (fun map => map.thenMap (entry.change roof.right).value) cap.guard).trans (pulled_guard target roof.right)
  | true => rfl

private theorem wall_fits : (wall roof).thenMap (relativeEndsMap (project roof)) =
    (inclusion (face roof)).thenMap (request roof cap) := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := (pulledValue target roof.right).apply ((rule.includeGuard.map roof.apex).apply point)
  refine RelativeEnds.ext (project roof) ?_ (funext fun side => ?_)
  · exact ((project roof).natural value CubeSub.weaken).symm.trans
      (congrArg (fun z => (D.space target.old).restrict z CubeSub.weaken)
        (congrArg (fun map => map.apply ((rule.includeGuard.map roof.apex).apply point)) (endValue_over roof cap true)))
  · exact (restrict_weaken_close (E roof) value side).trans (congrArg (fun map => map.apply point) (wall_end roof cap side)).symm

private def readPoint (side : Bool) : Map (relativeEnds (project roof)) (E roof) :=
  ⟨fun item => item.point side, fun _ _ => rfl⟩

private def readIndex : Map (relativeEnds (project roof)) (paths (D.space target.old)) :=
  ⟨RelativeEnds.named, fun _ _ => rfl⟩

/-- A target with uniform result fillers gives a complete preservation
    witness for every prescribed strict left cap. The guard is held
    stationary, by solving the actual relative two-end lifting problem. -/
def rightWitness (uniform : UniformFillers (over := project roof) Cofibrations.original) : RightWitness roof cap := by
  let fills := relativeEndsUniform (project roof) uniform
  let whole := extend (face roof) fills (request roof cap) (wall roof) (wall_fits roof cap)
  have reads := extend_over (face roof) fills (request roof cap) (wall roof) (wall_fits roof cap)
  exact {
    line := whole
    lower := congrArg (fun map => map.thenMap (readPoint roof false)) reads
    upper := congrArg (fun map => map.thenMap (readPoint roof true)) reads
    index := congrArg (fun map => map.thenMap (readIndex roof)) reads
    guard := extend_on_face (face roof) fills (request roof cap) (wall roof) (wall_fits roof cap) }

end Witness

section Completion

variable (source target : Model rule)

/-- An earlier right-path completion acts on original refinements. This
    packet contains only earlier-model geometry, before any guarded
    value or compatible-roof test is supplied. -/
structure Completion where
  obj : EarlierRoof source target → EarlierRoof source target
  map : ∀ {first next : EarlierRoof source target}, (Before source target).Hom first next →
    (Before source target).Hom (obj first) (obj next)
  id : ∀ roof : EarlierRoof source target, map ((Before source target).id roof) = (Before source target).id (obj roof)
  comp : ∀ {first middle last : EarlierRoof source target} (f : (Before source target).Hom first middle)
    (g : (Before source target).Hom middle last),
    map ((Before source target).thenDo f g) = (Before source target).thenDo (map f) (map g)
  graph : ∀ roof : EarlierRoof source target, (Before source target).Hom roof (obj roof)
  natural : ∀ {first next : EarlierRoof source target} (f : (Before source target).Hom first next),
    (Before source target).thenDo f (graph next) = (Before source target).thenDo (graph first) (map f)

variable (completion : Completion source target)
  (left : ∀ roof : EarlierRoof source target,
    UniformFillers (over := legMap source (completion.obj roof).left) Cofibrations.original)
  (result : UniformFillers (over := (entry.family target.old).family.projection) Cofibrations.original)
  (jointKan : ∀ roof : EarlierRoof source target, Kan Cofibrations.original (jointMap source target (completion.obj roof)))
  (separates : ∀ roof : EarlierRoof source target, ReachMonic source target (completion.obj roof))

private def finished (roof : EarlierRoof source target) : GuardedRoof source target :=
  let older := completion.obj roof
  let cap := leftCap older (left roof)
  rectifyRoof older cap (rightWitness older cap result) (jointKan roof)

private def strictEdge {a b : EarlierRoof source target} (edge : (Before source target).Hom a b) :
    (After source target).Hom (finished source target completion left result jointKan a)
      (finished source target completion left result jointKan b) :=
  liftRefinement _ _ (completion.map edge) (separates b)

/-- Joint rectification on the completed roofs lifts every earlier
    refinement to a strict refinement, using uniqueness only for the
    completed joint request. -/
def normalize : Functor (Before source target) (After source target) where
  obj := finished source target completion left result jointKan
  map := strictEdge source target completion left result jointKan separates
  map_id roof := compare_faithful source target (completion.id roof)
  map_comp first next := compare_faithful source target (completion.comp first next)

private def strictGraph (roof : GuardedRoof source target) :
    (After source target).Hom roof (finished source target completion left result jointKan (forgetRoof source target roof)) :=
  liftRefinement _ _ (completion.graph (forgetRoof source target roof)) (separates (forgetRoof source target roof))

/-- The earlier constant graph gives an original strict guarded
    refinement from each roof to its normalization. -/
def comparison : Transformation (Nerve.identity (After source target))
    ((roofFunctor source target).comp (normalize source target completion left result jointKan separates)) where
  component := strictGraph source target completion left result jointKan separates
  natural edge := compare_faithful source target (completion.natural ((compare source target).map edge))

/-- Pointwise joint Kan rectification after the functorial earlier
    completion is enough for all original roof simplices. -/
def contraction (prior : Contraction (Before source target)) : Contraction (After source target) :=
  prior.retractAlong (roofFunctor source target) (normalize source target completion left result jointKan separates)
    (.reverse (.step (Nerve.transformationHomotopy (comparison source target completion left result jointKan separates))))

/-- All lifting data are for the original result and the specified
    completed old roofs. No compatibility normalization is an input. -/
structure Filling where
  older : Completion source target
  cap : ∀ roof, UniformFillers (over := legMap source (older.obj roof).left) Cofibrations.original
  result : ContractedFibres (entry.family target.old).family.projection
  joint : ∀ roof, Kan Cofibrations.original (jointMap source target (older.obj roof))
  determines : ∀ roof, ReachMonic source target (older.obj roof)

variable {target} in
def contractionOfFilling (geometry : Filling source target) (prior : Contraction (Before source target)) :
    Contraction (After source target) :=
  contraction source target geometry.older geometry.cap
    (geometry.result.toUniformFillers (entry.family target.old).kan) geometry.joint geometry.determines prior

end Completion

section Installed

variable (names : Naming entry motion) (terminal : TerminalFibres rule old.terminal.obj)
  (supported : old.Supported D) (matching : EndpointSupport old entry)
  (prior : SignatureNativeRawRoofInitiality.Model old) (centre : Model rule) (over : centre.old = prior.object)

/-- The original installed guarded head acquires higher initiality from
    checked cubical filling conditions on functorially completed earlier
    roofs. The original guards and marks are retained. -/
def install (geometry : ∀ output : Model rule, Filling centre output) :
    SignatureNativeRawRoofInitiality.Model (adjoin rule names terminal supported matching) where
  object := centre
  outgoing output :=
    let earlier : Contraction (Cocycle.category (D := old.models) old.Marked centre.old output.old) :=
      over.symm ▸ prior.outgoing output.old
    contractionOfFilling centre (geometry output) earlier

end Installed

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompletedRoofContraction
