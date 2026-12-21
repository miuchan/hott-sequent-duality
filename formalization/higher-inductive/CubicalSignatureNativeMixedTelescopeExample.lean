import CubicalSignatureNativeMixedTelescope
import CubicalSignatureNativePrefixCylinders
import CubicalSignatureNativeClockEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeMixedTelescopeExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Guarded Telescope)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external projection weaken constructorValue)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (endPosition_restrict)
open SignatureNativePrefixCylinders (cylinder cylinder_pullback)
open SignatureNativeGuardedCellFilling (faceContext)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}

private def emptyClock : CofibrantParameterFace Cofibrations.original Clock.{u} where
  extent {d} _ := Extent.empty d
  pull _ sub := Extent.ext_holds fun next =>
    ⟨fun h => (Extent.empty_elim (sub := sub.thenDo next) h).elim, fun h => (Extent.empty_elim h).elim⟩
  allows {d} _ := Extent.empty_allowed d
  test _ _ := isFalse Extent.empty_elim

private def atZero (S : Shape P.paths) : Morphism S (external P.paths Clock) where
  map _ := ⟨fun _ => ⟨RelativeMapHomotopy.endPosition false⟩, fun _ sub =>
    congrArg ULift.up (endPosition_restrict false sub)⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ =>
    congrArg ULift.up (endPosition_restrict false BoundSides.CubeSub.weaken)

private theorem noGuard {X : P.models.Obj} {d : Nat}
    (point : ((guardShape S (atZero S) emptyClock).space X).At d) : False :=
  Extent.empty_elim point.property

/-- Adjoin a point with an argument in the newly declared family. -/
def point (support : P.Supported S) (result : Morphism S (indices P.paths)) : Guarded P where
  input := S
  supported := support
  profile := Clock
  parameter := atZero S
  face := emptyClock
  index := result
  boundary := {
    map _ := ⟨fun point => (noGuard point).elim, fun point _ => (noGuard point).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (noGuard point).elim
    preserves _ := Map.equal_of_apply_eq fun point => (noGuard point).elim }
  over _ := Map.equal_of_apply_eq fun point => (noGuard point).elim

variable (first : Guarded P)

private abbrev earlier := weaken first.rule first.evaluation first.input

private def selected : Morphism (earlier first) (totals first.next.paths) :=
  constructorValue first.rule first.evaluation

/-- The following nonempty guard reads the prior chosen point on both signed endpoints. -/
def loop : Guarded first.next where
  input := cylinder (earlier first)
  supported a b fib := cylinder_pullback (earlier first) (first.next.pullback a b fib).1.cone
    (first.weaken_supported first.supported a b fib)
  profile := Clock
  parameter := SignatureNativePrefixCylinders.clock (earlier first)
  face := clockGuard
  index := (SignatureNativePrefixCylinders.forget (earlier first)).thenMap
    ((selected first).thenMap (projection first.next.paths))
  boundary := ((guardInclusion _ (SignatureNativePrefixCylinders.clock (earlier first)) clockGuard).thenMap
    (SignatureNativePrefixCylinders.forget (earlier first))).thenMap (selected first)
  over _ := rfl

section Instance

variable (B : Context.{u})

abbrev start := Prefix.native B
abbrev sortArity := indices (start B).paths

abbrev afterSort := (start B).adjoinUniverse (sortArity B)

/-- The point's actual input is the new total carrier. Its support is
    computed by the relative pullback test of that same new universe. -/
def firstPoint : Guarded (afterSort B) :=
  point ((start B).universe_total_supported ((start B).generated_supported .index))
    (SignatureNativePrefixUniverseShapes.declaredProjection (sortArity B))

abbrev afterLoop := (loop (firstPoint B)).next
abbrev lastArity := weaken (loop (firstPoint B)).rule (loop (firstPoint B)).evaluation (loop (firstPoint B)).input

def telescope : Telescope (start B) ((afterLoop B).adjoinUniverse (lastArity B)) :=
  .sort (sortArity B) ((start B).generated_supported .index) (.guarded (firstPoint B)
    (.guarded (loop (firstPoint B)) (.sort (lastArity B)
      ((loop (firstPoint B)).weaken_supported (loop (firstPoint B)).supported) (.endAt _))))

theorem length : (telescope B).length = 4 := rfl

end Instance

end
end NatCubical.Glue.Sections.SignatureNativeMixedTelescopeExample
