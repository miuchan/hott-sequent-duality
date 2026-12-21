import CubicalSignatureNativeUniverseJointPathChart
import CubicalSignatureNativeJointRoofReplacement
import CubicalSignatureNativeMixedCodeLineEvaluated

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineJointIdentityPathKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativeMixedCodeLineExtension (Cones Ready withCones whole_supportedWith)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeJointRoofReplacement (identityJoint identityPath product pair_left pair_right)
open SignatureNativeUniverseJointPathChart (Projection)
open SignatureNativePrefixUniverseModels (matchingMap)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (terminal : ∀ side, (ends side).family old.terminal.obj =
    SignatureNativePointedRoofs.unitFamily (S.space old.terminal.obj))
  (selected : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f)
  (cones : Cones old ends)

private abbrev P := withCones old ends terminal selected cones

variable (Y : Model ends)

private abbrev productOf := product (P terminal selected cones) Y Y

private def jointProjection : Projection Y.native where
  target := (productOf terminal selected cones Y).apex.native
  project := (identityJoint (P terminal selected cones) Y).native
  lower := (productOf terminal selected cones Y).left.native
  upper := (productOf terminal selected cones Y).right.native
  lower_reads := congrArg Arrow.native (pair_left (P := P terminal selected cones)
    (identityPath (P terminal selected cones) Y).left (identityPath (P terminal selected cones) Y).right)
  upper_reads := congrArg Arrow.native (pair_right (P := P terminal selected cones)
    (identityPath (P terminal selected cones) Y).left (identityPath (P terminal selected cones) Y).right)

private abbrev chosenTerminal := (P terminal selected cones).terminal.arrow Y

private abbrev productTotal := whole_supportedWith old ends terminal selected cones
  (chosenTerminal terminal selected cones Y) (chosenTerminal terminal selected cones Y)
  ((P terminal selected cones).terminalFib Y)

/-- On any exact whole-path installation, including one with
    realigned products, the original total pullback reads both
    endpoint values and supplies the joint relative Kan operation. -/
def matchingKan :
    Kan Cofibrations.original (matchingMap (identityJoint (P terminal selected cones) Y).native) :=
  SignatureNativeUniverseJointPathChart.matchingKan (jointProjection terminal selected cones Y)
    (productTotal terminal selected cones Y).jointlyMonic

variable {terminal selected cones}

private abbrev repairedPath (checked : Endpoints old ends) {X Y : Model ends} (f : Arrow X Y) :=
  SignatureNativePrefixCodeLineEndpointPaths.ready f checked.paths

private abbrev repairs (checked : Endpoints old ends) :=
  SignatureNativePrefixCodeLineMatchingGlue.cones old ends checked.arity checked.matching checked.kan

/-- A repaired checked line has both original joint fibrations.
    The selected repaired product retains the old chosen pullback,
    while its exact total chart reads the realigned whole display. -/
def repaired (checked : Endpoints old ends) (previous : old.Fibration (identityJoint old Y.old)) :
    (SignatureNativeMixedCodeLineEvaluated.adjoin old checked).Fibration
      (identityJoint (SignatureNativeMixedCodeLineEvaluated.adjoin old checked) Y) :=
  ⟨previous, matchingKan checked.unitEnds (repairedPath checked) (repairs checked) Y⟩

/-- For literal matching choices the same old cone comparison
    applies without the realignment of the whole product. -/
def literal (checked : Ready old ends) (previous : old.Fibration (identityJoint old Y.old)) :
    (SignatureNativeMixedCodeLineExtension.adjoin old ends checked).Fibration
      (identityJoint (SignatureNativeMixedCodeLineExtension.adjoin old ends checked) Y) :=
  ⟨previous, matchingKan checked.unitEnds checked.path
    (SignatureNativeMixedCodeLineExtension.literalCones old ends checked) Y⟩

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineJointIdentityPathKan
