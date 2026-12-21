import CubicalSignatureNativeArityMotionPullbacks
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeArityExactnessObstruction

open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeArityMotions (Shape Morphism constant)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)

universe u

noncomputable section

/-- The actual representable interval, lifted into the external universe. -/
def interval : Context.{u} where
  At d := ULift.{u+1} ((representable 1).At d)
  restrict point sub := ⟨(representable 1).restrict point.down sub⟩
  identity point := congrArg ULift.up ((representable 1).identity point.down)
  compose point first next := congrArg ULift.up ((representable 1).compose point.down first next)
  congruent point _ _ same := congrArg ULift.up ((representable 1).congruent point.down same)

def signedEndpoint (side : Bool) : Map onePoint.{u+1} interval.{u} where
  apply _ := ⟨endPosition side⟩
  natural _ _ := by cases side <;> rfl

private def clockBit {d : Nat} : (representable 1).At d → Bool :=
  Quot.lift (fun name : CubeSub 1 d => (name 0).erase.eval (fun _ => false))
    (fun _ _ same => same 0 (fun _ => false))

theorem signedEndpoints_ne {d : Nat} (point : (onePoint.{u+1}).At d) :
    (signedEndpoint false).apply point ≠ (signedEndpoint true).apply point := by
  intro same
  have separate := congrArg (fun tick : interval.{u}.At d => clockBit tick.down) same
  change false = true at separate
  cases separate

variable (B : Context.{u})

abbrev vertexShape : Shape B := constant B onePoint.{u+1}
abbrev intervalShape : Shape B := constant B interval.{u}

/-- On constant shapes, each endpoint map preserves the literal whole motion. -/
def signedMorphism (side : Bool) : Morphism (vertexShape B) (intervalShape B) where
  map _ := signedEndpoint side
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun point => (signedEndpoint side).natural point CubeSub.weaken

/-- This is the actual literal pullback made by the native arity compiler. -/
def strictPullback : Shape B :=
  SignatureNativeArityMotionPullbacks.pullback (signedMorphism B false) (signedMorphism B true)

theorem strictPullback_no_point (X : Model B) {d : Nat} (point : ((strictPullback B).space X).At d) : False := by
  have sameVertex : point.val.1 = point.val.2 := by
    cases point.val.1
    cases point.val.2
    rfl
  exact signedEndpoints_ne point.val.1
    (point.property.symm.trans (congrArg (signedEndpoint true).apply sameVertex).symm)

/-- The two endpoints nevertheless admit the full generic interval path.
    This map is defined at all generalized probes, not just at the vertex. -/
def connectingPath : Map onePoint.{u+1} (paths interval.{u}) where
  apply _ := ⟨Quot.mk _ (fun _ => .literal 0 true)⟩
  natural _ _ := rfl

theorem connectingPath_ends (side : Bool) :
    (connectingPath.{u}).thenMap (endpoint interval.{u} side) = signedEndpoint side := by
  cases side <;> exact Map.equal_of_apply_eq fun _ => rfl

/-- The literal pullback is initial among motion shapes since every one
    of its generalized probe types is empty. -/
def emptyTo (target : Shape B) : Morphism (strictPullback B) target where
  map X := ⟨fun point => (strictPullback_no_point B X point).elim, fun point _ => (strictPullback_no_point B X point).elim⟩
  natural _ := Map.equal_of_apply_eq fun point => (strictPullback_no_point B _ point).elim
  preserves _ := Map.equal_of_apply_eq fun point => (strictPullback_no_point B _ point).elim

theorem emptyTo_unique (target : Shape B) (other : Morphism (strictPullback B) target) :
    other = emptyTo B target :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => (strictPullback_no_point B X point).elim)

end
end NatCubical.Glue.Sections.SignatureNativeArityExactnessObstruction
