import CubicalSignatureNativePrefixExternalEndpointArguments
import CubicalSignatureNativePrefixEndpointMotionSubstitution
import CubicalSignatureNativePrefixSigmaMotions
import CubicalDependentPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalEndpointArguments

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput newParameter)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixSigmaEndpoints (upperEndpoint)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)
open BoundSides (CubeSub Dimension)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

namespace Native

private def fixedMotions {K : Context.{u}} (domain : Fibrant.{u+1,u} K) :
    Motions (fixed (P := P) domain) where
  value _ := constant domain.family.total
  projects _ := Map.equal_of_apply_eq fun point => (domain.family.projection.natural point CubeSub.weaken).symm
  lower _ := BrownMappingPaths.constant_endpoint domain.family.total false
  upper _ := BrownMappingPaths.constant_endpoint domain.family.total true
  graph _ := rfl

variable {scope : Scope.{u}} (site : Frame P scope) (domain : Fibrant.{u+1,u} scope.base)

/-- The external argument display moves over the evaluated base while
    its fixed external slot is constant throughout the exterior clock.
    This uses precisely the whole-motion equation of the site's external
    profile. No stationarity of the old native model is required. -/
def lowerMotions : Motions (lower site domain) :=
  reindexMotions (fixed domain) site.parameter (fixedMotions domain)

theorem lowerMotions_external {X Y : C.Obj} (f : C.Hom X Y) :
    ((lowerMotions site domain).value f).thenMap
      (applyPaths (domain.family.reindexFamilyMap (site.parameter.map Y)).value) =
      (domain.family.reindexFamilyMap (site.parameter.map (P f).apex)).value.thenMap (constant domain.family.total) :=
  reindexMotions_reads (fixed domain) site.parameter (fixedMotions domain) f

/-- The actual compact external-argument display and the original
    literally opened site agree also on the entire model motion. -/
def readOpenedMorphism : Morphism (total (lower site domain) (lowerMotions site domain)) (openedFrame site domain).input where
  map := readOpened site domain
  natural := readOpened_natural site domain
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let oldSlot := readOpened site domain (P f).apex
    let lowerPath := (lowerMotions site domain).value f
    have source := congrArg (fun map => map.apply (oldSlot.apply point)) ((oldInput site.parameter domain).preserves f)
    have keepsSlot := congrArg (fun map => map.apply (oldSlot.apply point)) ((newParameter site.parameter domain).preserves f)
    have param := congrArg (fun map => map.apply point) ((lowerMotions site domain).projects f)
    have slot := congrArg (fun map => map.apply point) (lowerMotions_external site domain f)
    exact Subtype.ext (Prod.ext (source.symm.trans param.symm) (keepsSlot.symm.trans slot.symm))

/-- The previously transported upper action is the ordinary reindexed
    action along this whole-motion comparison. -/
theorem upperEndpoint_eq (body : Endpoint (openedFrame site domain).input) :
    upperEndpoint (lower site domain) (upper site domain body) (lowerMotions site domain) =
      reindex body (readOpenedMorphism site domain) :=
  rfl

/-- Lift the recursive body's given whole trajectory to the genuine
    opened argument display used by the small product. -/
def bodyMotions (body : Endpoint (openedFrame site domain).input) (motion : Motions body) :
    Motions (upperEndpoint (lower site domain) (upper site domain body) (lowerMotions site domain)) :=
  (upperEndpoint_eq site domain body).symm ▸ reindexMotions body (readOpenedMorphism site domain) motion

section Probes

open NatCubical.DependentVectors (pathArgument)

abbrev exterior {d e : Nat} (probe : CubeSub (d+1) e) : CubeSub d e := CubeSub.weaken.thenDo probe
abbrev timeAt {d e : Nat} (probe : CubeSub (d+1) e) : CubeSub (e+1) e := pathArgument (probe 0)

theorem probe_decompose {d e : Nat} (probe : CubeSub (d+1) e) :
    (exterior probe).lift.thenDo (timeAt probe) = probe := by
  funext axis
  refine Fin.cases rfl (fun previous => ?_) axis
  change ((probe previous.succ).subst CubeSub.weaken).subst (timeAt probe) = probe previous.succ
  rw [Dimension.subst_compose, show CubeSub.weaken.thenDo (timeAt probe) = CubeSub.identity from rfl,
    Dimension.subst_identity]

variable {X Y : C.Obj} (f : C.Hom X Y)

private abbrev profile (Z : C.Obj) := site.parameter.map Z
private abbrev argumentFamily (Z : C.Obj) := ((lower site domain).family Z).family
private abbrev slots (Z : C.Obj) := (domain.family.reindexFamilyMap (profile site Z)).value
private abbrev fromApex := (site.input.space (P f).apex)
private abbrev toTarget := (site.input.space Y)
private abbrev baseMotion := site.input.motion f

private theorem slot_fits {d e : Nat} (point : (fromApex site f).At d) (probe : CubeSub (d+1) e)
    (arg : (argumentFamily site domain Y).total.At e)
    (atTarget : ((argumentFamily site domain Y).projection.apply arg) =
      (toTarget site (Y := Y)).restrict ((baseMotion site f).apply point) probe) :
    domain.family.projection.apply ((slots site domain Y).apply arg) =
      (profile site (P f).apex).apply ((fromApex site f).restrict point (exterior probe)) := by
  let raw := (baseMotion site f).apply point
  let base := (profile site (P f).apex).apply point
  have stationary : (profile site Y).apply raw = scope.base.restrict base CubeSub.weaken :=
    (congrArg (fun move => move.apply point) (site.parameter.preserves f)).symm
  exact ((domain.family.reindexFamilyMap (profile site Y)).over arg).trans
    ((congrArg (profile site Y).apply atTarget).trans
      (((profile site Y).natural raw probe).symm.trans
        ((congrArg (fun value => scope.base.restrict value probe) stationary).trans
          ((scope.base.compose base CubeSub.weaken probe).trans
            ((profile site (P f).apex).natural point (exterior probe))))))

/-- Pull a demanded target argument back along the exterior coordinates.
    The chosen external slot is kept, and the source comes from the
    original argument at the actual projected probe. -/
def probeArgument {d e : Nat} (point : (fromApex site f).At d) (probe : CubeSub (d+1) e)
    (arg : (argumentFamily site domain Y).total.At e)
    (atTarget : (argumentFamily site domain Y).projection.apply arg =
      (toTarget site (Y := Y)).restrict ((baseMotion site f).apply point) probe) :
    (argumentFamily site domain (P f).apex).total.At e :=
  (domain.family.reindexLift (profile site (P f).apex)).lift
    ((fromApex site f).restrict point (exterior probe)) ((slots site domain Y).apply arg)
    (slot_fits site domain f point probe arg atTarget)

variable {d e : Nat} (point : (fromApex site f).At d) (probe : CubeSub (d+1) e)
  (arg : (argumentFamily site domain Y).total.At e)
  (atTarget : (argumentFamily site domain Y).projection.apply arg =
    (toTarget site (Y := Y)).restrict ((baseMotion site f).apply point) probe)

theorem probeArgument_base :
    (argumentFamily site domain (P f).apex).projection.apply (probeArgument site domain f point probe arg atTarget) =
      (fromApex site f).restrict point (exterior probe) :=
  (domain.family.reindexLift (profile site (P f).apex)).lift_parameter _ _ _

theorem probeArgument_slot :
    (slots site domain (P f).apex).apply (probeArgument site domain f point probe arg atTarget) =
      (slots site domain Y).apply arg :=
  (domain.family.reindexLift (profile site (P f).apex)).lift_value _ _ _

/-- Moving the uniquely read source argument and plugging the actual
    clock term recovers the entire demanded target argument. -/
theorem probeArgument_motion :
    (argumentFamily site domain Y).total.restrict
      (((lowerMotions site domain).value f).apply (probeArgument site domain f point probe arg atTarget))
      (timeAt probe) = arg := by
  let source := probeArgument site domain f point probe arg atTarget
  let whole := ((lowerMotions site domain).value f).apply source
  let base := (baseMotion site f).apply point
  let outer := exterior probe
  let clock := timeAt probe
  let current := argumentFamily site domain Y
  apply (domain.family.reindexLift (profile site Y)).ext
  · have projects : current.projection.apply whole =
        (baseMotion site f).apply ((fromApex site f).restrict point outer) :=
      (congrArg (fun move => move.apply source) ((lowerMotions site domain).projects f)).trans
        (congrArg (baseMotion site f).apply (probeArgument_base site domain f point probe arg atTarget))
    exact (current.projection.natural whole clock).symm.trans
      ((congrArg (fun cube => (toTarget site (Y := Y)).restrict cube clock) projects).trans
        ((congrArg (fun cube => (toTarget site (Y := Y)).restrict cube clock)
          ((baseMotion site f).natural point outer).symm).trans
          (((toTarget site (Y := Y)).compose base outer.lift clock).trans
            ((congrArg ((toTarget site (Y := Y)).restrict base) (probe_decompose probe)).trans atTarget.symm))))
  · have keeps : (slots site domain Y).apply whole =
        domain.family.total.restrict ((slots site domain Y).apply arg) CubeSub.weaken :=
      (congrArg (fun move => move.apply source) (lowerMotions_external site domain f)).trans
        (congrArg (fun cube => domain.family.total.restrict cube CubeSub.weaken)
          (probeArgument_slot site domain f point probe arg atTarget))
    exact ((slots site domain Y).natural whole clock).symm.trans
      ((congrArg (fun cube => domain.family.total.restrict cube clock) keeps).trans
        ((domain.family.total.compose ((slots site domain Y).apply arg) CubeSub.weaken clock).trans
          (domain.family.total.identity ((slots site domain Y).apply arg))))

variable (body : Endpoint (openedFrame site domain).input) (motion : Motions body)

private abbrev upperFamily (Z : C.Obj) := ((upper site domain body).family Z).family

variable (sectionValue : DependentProduct.Section (argumentFamily site domain (P f).apex).projection
  (upperFamily site domain body (P f).apex).projection point)

private abbrev chosenValue := sectionValue.apply (exterior probe) (probeArgument site domain f point probe arg atTarget)
  (probeArgument_base site domain f point probe arg atTarget)

/-- Evaluate one generalized product probe by reading the old section
    at the corresponding source slot and applying the whole body motion. -/
def moveProbe : (upperFamily site domain body Y).total.At e :=
  (upperFamily site domain body Y).total.restrict
    (((bodyMotions site domain body motion).value f).apply
      (chosenValue site domain f point probe arg atTarget body sectionValue))
    (timeAt probe)

theorem moveProbe_over :
    (upperFamily site domain body Y).projection.apply (moveProbe site domain f point probe arg atTarget body motion sectionValue) =
      arg := by
  let selected := chosenValue site domain f point probe arg atTarget body sectionValue
  let whole := ((bodyMotions site domain body motion).value f).apply selected
  have projects : (upperFamily site domain body Y).projection.apply whole =
      ((lowerMotions site domain).value f).apply ((upperFamily site domain body (P f).apex).projection.apply selected) :=
    congrArg (fun map => map.apply selected) ((bodyMotions site domain body motion).projects f)
  have actual := sectionValue.atArgument (exterior probe) (probeArgument site domain f point probe arg atTarget)
    (probeArgument_base site domain f point probe arg atTarget)
  exact ((upperFamily site domain body Y).projection.natural whole (timeAt probe)).symm.trans
    ((congrArg (fun cube => (argumentFamily site domain Y).total.restrict cube (timeAt probe)) projects).trans
      ((congrArg (fun source => (argumentFamily site domain Y).total.restrict
        (((lowerMotions site domain).value f).apply source) (timeAt probe)) actual).trans
        (probeArgument_motion site domain f point probe arg atTarget)))

end Probes

end Native

export Native (exterior timeAt probe_decompose)

variable {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)

abbrev lowerMotions := Native.lowerMotions (Frame.ofSite site) domain

abbrev lowerMotions_external {X Y : C.Obj} (f : C.Hom X Y) :=
  Native.lowerMotions_external (Frame.ofSite site) domain f

abbrev readOpenedMorphism := Native.readOpenedMorphism (Frame.ofSite site) domain

abbrev upperEndpoint_eq (body : Endpoint (opened site domain).input) :=
  Native.upperEndpoint_eq (Frame.ofSite site) domain body

abbrev bodyMotions (body : Endpoint (opened site domain).input) (motion : Motions body) :=
  Native.bodyMotions (Frame.ofSite site) domain body motion

abbrev probeArgument {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.probeArgument B C carrier P scope (Frame.ofSite site) domain X Y f

abbrev probeArgument_base {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.probeArgument_base B C carrier P scope (Frame.ofSite site) domain X Y f

abbrev probeArgument_slot {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.probeArgument_slot B C carrier P scope (Frame.ofSite site) domain X Y f

abbrev probeArgument_motion {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.probeArgument_motion B C carrier P scope (Frame.ofSite site) domain X Y f

abbrev moveProbe {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.moveProbe B C carrier P scope (Frame.ofSite site) domain X Y f

abbrev moveProbe_over {X Y : C.Obj} (f : C.Hom X Y) :=
  @Native.moveProbe_over B C carrier P scope (Frame.ofSite site) domain X Y f

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalEndpointArguments
