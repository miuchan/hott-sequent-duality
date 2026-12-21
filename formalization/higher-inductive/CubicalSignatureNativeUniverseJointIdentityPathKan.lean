import CubicalSignatureNativeJointIdentityPathKan
import CubicalSignatureNativeUniverseJointPathChart

namespace NatCubical.Glue.Sections.SignatureNativeUniverseJointIdentityPathKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap)
open SignatureNativePrefixUniversePaths (apex left right)
open SignatureNativeJointRoofReplacement (product pair_left pair_right identityJoint)
open SignatureNativeUniverseJointPathChart (Projection)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} (Y : Model S)

private abbrev P := old.adjoinUniverse S
private abbrev f := Arrow.id Y
private abbrev q : Arrow (apex (f Y)) (product (P (S := S)) Y Y).apex := identityJoint (P (S := S)) Y

private def jointProjection : Projection Y where
  target := (product (P (S := S)) Y Y).apex
  project := q Y
  lower := (product (P (S := S)) Y Y).left
  upper := (product (P (S := S)) Y Y).right
  lower_reads := pair_left (P := P (S := S)) (left (f Y)) (right (f Y))
  upper_reads := pair_right (P := P (S := S)) (left (f Y)) (right (f Y))

variable (supported : old.Supported S)

private abbrev prodTotal := old.universe_total_supported (S := S) supported
  ((P (S := S)).terminal.arrow Y) ((P (S := S)).terminal.arrow Y) ((P (S := S)).terminalFib Y)

/-- The actual old regular pullback of the supported arity gives the
    joint source/target read for the newly declared whole path. -/
def matchingKan : Kan Cofibrations.original (matchingMap (q Y)) :=
  SignatureNativeUniverseJointPathChart.matchingKan (jointProjection Y) (prodTotal Y supported).jointlyMonic

/-- A supported universe extends the old joint identity-path
    fibration with the actual new relative Kan operation. -/
def identityFibration (previous : old.Fibration (identityJoint old Y.old)) :
    (P (S := S)).Fibration (identityJoint (P (S := S)) Y) :=
  ⟨previous, matchingKan Y supported⟩

end
end NatCubical.Glue.Sections.SignatureNativeUniverseJointIdentityPathKan
