import CubicalSignatureNativeCheckedPositivePi
import CubicalSignatureNativePiClockComparison

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPositivePiMotion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeCheckedPositivePi (lower lowerCartesian lowerLift upper openedRead)
open SignatureNativePiClockComparison (clockLower productMotion product_projects product_signed product_graph compact_then)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u

noncomputable section
set_option maxHeartbeats 1000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain bodySource : RawTerm}
  (selected : CodeRead host site domain)
  (body : Meaning host (positiveSite selected) bodySource)

abbrev lowerMotion := SignatureNativePrefixNativePullbackDisplays.motion selected.index

/-- The actual lower proof-parameter square evaluated at the whole
    supplied clock, including generalized clock substitutions. -/
def clockArgument {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  clockLower (site.input.motion f) ((lowerMotion selected).value f) ((lowerMotion selected).projects f)

/-- The chosen argument lift at each full clock. The native Π motion
    depends on this lift in addition to the earlier strict comparisons. -/
abbrev ClockLifts :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), (clockArgument selected f).Lift

private abbrev reopened := reindex body.endpoint (openedRead selected)

abbrev upperMotion (motion : Motions body.endpoint) : Motions (reopened selected body) :=
  reindexMotions body.endpoint (openedRead selected) motion

variable (motion : Motions body.endpoint) (ambient : lowerCartesian (P := P)) (clocked : ClockLifts selected)
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev chosen := SignatureNativeCheckedPositivePi.endpoint selected body ambient

/-- The actual whole motion of the checked compact positive Π at the
    chosen mapping-path apex, using the explicit joint clock lift. -/
def value : Map ((chosen selected body ambient).family (P.paths f).apex).family.total
    (paths ((chosen selected body ambient).family Y).family.total) :=
  productMotion (site.input.motion f) ((lowerMotion selected).value f) ((upperMotion selected body motion).value f)
    ((lowerMotion selected).projects f) ((upperMotion selected body motion).projects f) (clocked f)

theorem projects :
    (value selected body motion ambient clocked f).thenMap
      (applyPaths ((chosen selected body ambient).family Y).family.projection) =
    ((chosen selected body ambient).family (P.paths f).apex).family.projection.thenMap (site.input.motion f) :=
  product_projects (site.input.motion f) ((lowerMotion selected).value f) ((upperMotion selected body motion).value f)
    ((lowerMotion selected).projects f) ((upperMotion selected body motion).projects f) (clocked f)

theorem upper_face :
    (value selected body motion ambient clocked f).thenMap (endpoint _ true) =
      ((chosen selected body ambient).change (P.paths f).right).value :=
  product_signed (site.input.motion f) ((lowerMotion selected).value f) ((upperMotion selected body motion).value f)
    ((lowerMotion selected).projects f) ((upperMotion selected body motion).projects f) (clocked f) true
    ((lower selected).change (P.paths f).right) ((upper selected body).change (P.paths f).right)
    (lowerLift selected ambient (P.paths f).right) (site.input.motion_upper f)
    ((lowerMotion selected).upper f) ((upperMotion selected body motion).upper f)

theorem lower_face :
    (value selected body motion ambient clocked f).thenMap (endpoint _ false) =
      ((chosen selected body ambient).change (P.paths f).left).value.thenMap
        ((chosen selected body ambient).change f).value := by
  let first := (lower selected).change (P.paths f).left
  let last := (lower selected).change f
  let firstBody := (upper selected body).change (P.paths f).left
  let lastBody := (upper selected body).change f
  let firstLift := lowerLift selected ambient (P.paths f).left
  let lastLift := lowerLift selected ambient f
  exact (product_signed (site.input.motion f) ((lowerMotion selected).value f) ((upperMotion selected body motion).value f)
    ((lowerMotion selected).projects f) ((upperMotion selected body motion).projects f) (clocked f) false
    (first.thenFamily last) (firstBody.thenFamily lastBody) (firstLift.thenLift lastLift)
    (site.input.motion_lower f) ((lowerMotion selected).lower f) ((upperMotion selected body motion).lower f)).trans
      (congrArg FamilyMap.value (compact_then first firstBody firstLift last lastBody lastLift)).symm

theorem graph :
    ((chosen selected body ambient).change (P.paths f).graph).value.thenMap
      (value selected body motion ambient clocked f) =
      ((chosen selected body ambient).change f).value.thenMap (constant ((chosen selected body ambient).family Y).family.total) :=
  product_graph (site.input.motion f) ((lowerMotion selected).value f) ((upperMotion selected body motion).value f)
    ((lowerMotion selected).projects f) ((upperMotion selected body motion).projects f) (clocked f)
    ((lower selected).change (P.paths f).graph) ((upper selected body).change (P.paths f).graph)
    (lowerLift selected ambient (P.paths f).graph)
    ((lower selected).change f) ((upper selected body).change f) (lowerLift selected ambient f)
    (site.input.motion_graph f) ((lowerMotion selected).graph f) ((upperMotion selected body motion).graph f)

/-- Whole motion of the actual checked positive product, with its
    original signed maps and its stationary model graph. The clock
    argument is named by the supplied Cartesian clock-square lifts. -/
def motions : Motions (chosen selected body ambient) where
  value := value selected body motion ambient clocked
  projects := projects selected body motion ambient clocked
  lower := lower_face selected body motion ambient clocked
  upper := upper_face selected body motion ambient clocked
  graph := graph selected body motion ambient clocked

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPositivePiMotion
