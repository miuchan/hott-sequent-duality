import CubicalSignatureNativeCodeLineJointIdentityPathKan
import CubicalSignatureNativePrefixCodeLineSingletonTerminal

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeLineJointIdentityPathKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice withNamed wholeSupported)
open SignatureNativeMixedCodeLineExtension (Cones)
open SignatureNativePrefixCodeLineNamedPathComparison (displayIso)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport Repairs cones)
open SignatureNativePrefixCodeLineSingletonTerminal (choice)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeJointRoofReplacement (identityJoint identityPath product pair_left pair_right)
open SignatureNativeUniverseJointPathChart (Projection)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniversePaths (apex left right)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (terminal : TerminalChoice old ends) (motion : ∀ side, Motions (ends side))
  (named : ∀ side, Naming (ends side) (motion side)) (selected : Cones old ends)
  (Y : Model ends)

private abbrev P := withNamed old ends terminal motion named selected
private abbrev pair := product (P terminal motion named selected) Y Y
private abbrev rawId := (Arrow.id Y).native
private abbrev chart := displayIso (Arrow.id Y) motion named
private abbrev joint := identityJoint (P terminal motion named selected) Y

private def rawJoint : SignatureNativePrefixUniverseModels.Arrow (apex (rawId Y)) (pair terminal motion named selected Y).apex.native where
  old := (joint terminal motion named selected Y).native.old
  value := ⟨(chart motion named Y).forward.thenMap (joint terminal motion named selected Y).native.value.value,
    fun point => (joint terminal motion named selected Y).native.value.over ((chart motion named Y).forward.apply point)⟩

private def jointProjection : Projection Y.native where
  target := (pair terminal motion named selected Y).apex.native
  project := rawJoint terminal motion named selected Y
  lower := (pair terminal motion named selected Y).left.native
  upper := (pair terminal motion named selected Y).right.native
  lower_reads := by
    have reads := congrArg Arrow.native (pair_left (P := P terminal motion named selected)
      (identityPath (P terminal motion named selected) Y).left (identityPath (P terminal motion named selected) Y).right)
    have same := congrArg SignatureNativePrefixUniverseModels.Arrow.old reads
    apply SignatureNativePrefixUniverseModels.Arrow.ext
      (first := (rawJoint terminal motion named selected Y).thenMap (pair terminal motion named selected Y).left.native)
      (next := left (rawId Y)) same
    exact Map.equal_of_apply_eq fun point =>
      (congrArg (fun arrow => arrow.value.value.apply ((chart motion named Y).forward.apply point)) reads).trans
        (congrArg (left (rawId Y)).value.value.apply ((chart motion named Y).backward_forward point))
  upper_reads := by
    have reads := congrArg Arrow.native (pair_right (P := P terminal motion named selected)
      (identityPath (P terminal motion named selected) Y).left (identityPath (P terminal motion named selected) Y).right)
    have same := congrArg SignatureNativePrefixUniverseModels.Arrow.old reads
    apply SignatureNativePrefixUniverseModels.Arrow.ext
      (first := (rawJoint terminal motion named selected Y).thenMap (pair terminal motion named selected Y).right.native)
      (next := right (rawId Y)) same
    exact Map.equal_of_apply_eq fun point =>
      (congrArg (fun arrow => arrow.value.value.apply ((chart motion named Y).forward.apply point)) reads).trans
        (congrArg (right (rawId Y)).value.value.apply ((chart motion named Y).backward_forward point))

/-- The actual chosen joint matching map of the named path is Kan.
    The original relative endpoint path box supplies it through the
    precise display chart and the actual chosen product projections. -/
def matchingKan : Kan Cofibrations.original (matchingMap (joint terminal motion named selected Y).native) := by
  let P := P terminal motion named selected
  let support := wholeSupported old ends terminal motion named selected (P.terminal.arrow Y) (P.terminal.arrow Y) (P.terminalFib Y)
  let raw := SignatureNativeUniverseJointPathChart.matchingKan (jointProjection terminal motion named selected Y) support.jointlyMonic
  exact (chart motion named Y).symm.readKan _ raw

/-- At a named installation the remaining old fibration is taken
    on the actual older arrow of the selected joint. -/
def withPrevious (previous : old.Fibration (joint terminal motion named selected Y).native.old) :
    (P terminal motion named selected).Fibration (identityJoint (P terminal motion named selected) Y) :=
  ⟨previous, matchingKan terminal motion named selected Y⟩

section Canonical

variable (fibres : ∀ side, SingletonAlong ((ends side).family old.terminal.obj).family.projection
    (Map.identityMap (S.space old.terminal.obj)))
  (arity : old.Supported S) (endpointSupport : ∀ side, EndpointSupport old (ends side))
  (repair : Repairs old ends arity endpointSupport)

private abbrev terminalChoice := choice old ends fibres
private abbrev canonicalCones := cones old ends arity endpointSupport repair
private abbrev installed := withNamed old ends (terminalChoice fibres) motion named (canonicalCones arity endpointSupport repair)

/-- For the canonical terminal and repaired matching cones, the
    selected joint reads exactly the original older joint arrow. -/
def canonical (previous : old.Fibration (identityJoint old Y.old)) :
    (installed motion named fibres arity endpointSupport repair).Fibration
      (identityJoint (installed motion named fibres arity endpointSupport repair) Y) :=
  withPrevious (terminalChoice fibres) motion named
    (canonicalCones arity endpointSupport repair) Y previous

end Canonical

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeLineJointIdentityPathKan
