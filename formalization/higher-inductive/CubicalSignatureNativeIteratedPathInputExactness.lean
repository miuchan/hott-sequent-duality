import CubicalSignatureNativeIteratedPathInput
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeIteratedPathInputExactness

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixMatchingLimits (Limits Matching RightMatching)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape fromNative fromNativeMap external projection ruleShape)
open SignatureNativePrefixArityLimits (product pullback)
open SignatureNativePrefixIdentityInputs (identityArity)
open SignatureNativePrefixExactExpressions (Generated preserves relative PreservesPullbacks weakenGenerated)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativeGuardedPrefixPaths (extendedCarrier)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeIteratedPathInput (previousRule previousEvaluation previousPaths previousInput previousValue
  previousIndex loopInput inputParts input clock rule evaluation paths)
open SignatureNativePathInputRule (ArgumentPart Clock clockGuard)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable (B : Context.{u})

/-- The original checked compiler's actual base arity has a generated proof. -/
def firstInput : Generated (SignatureNativePrefixPaths.native B)
    (ruleShape (previousRule B) (previousEvaluation B)) := by
  change Generated _ (product (fun part => fromNative (SignatureNativePathInputRule.argumentShapes B part)))
  refine .products _ ?_
  intro part
  cases part with
  | clock => exact .fixed Clock
  | identity =>
    let over := SignatureNativeArityMotions.projection B
    let prescribed := SignatureNativeArityRelativeIdentities.prescribed
      (SignatureNativePathInputRule.pairIndex B) (SignatureNativePathInputRule.pairEnd B)
    let observed := SignatureNativeArityRelativeIdentities.observed over
    change Generated _ (pullback (fromNativeMap prescribed) (fromNativeMap observed))
    refine .compatible _ _ (.compatible (projection _) (projection _) .total .total .index) (.paths .total) ?_
    change Generated _ (product (fun part => fromNative (SignatureNativeArityRelativeIdentities.requestShapes
      (SignatureNativeArityMotions.totals B) (SignatureNativeArityMotions.indices B) part)))
    refine .products _ ?_
    intro part
    cases part with
    | endpoint _ => exact .total
    | index => exact .paths .index

def earlierInput : Generated (previousPaths B) (previousInput B) :=
  weakenGenerated (previousRule B) (previousEvaluation B) (firstInput B)

def newLoop : Generated (previousPaths B) (loopInput B) :=
  relative (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B)
    (earlierInput B) .total .index

def newInput : Generated (previousPaths B) (input B) :=
  .products (inputParts B) fun
    | .identity => newLoop B
    | .clock => .fixed Clock

def newGuard : Generated (previousPaths B) (guardShape (input B) (clock B) clockGuard) :=
  .guard (clock B) clockGuard (newInput B)

def firstLimits : Limits (extendedCarrier (previousRule B)) :=
  SignatureNativePrefixMatchingLimits.extend (previousRule B) (SignatureNativePrefixMatchingLimits.native B)

def limits : Limits (extendedCarrier (rule B)) :=
  SignatureNativePrefixMatchingLimits.extend (rule B) (firstLimits B)

def rightMatching : RightMatching (paths B) :=
  SignatureNativePrefixMatchingLimits.rightMatchingExtend (rule B) (evaluation B)
    (SignatureNativePrefixMatchingLimits.rightMatchingExtend (previousRule B) (previousEvaluation B)
      (SignatureNativePrefixMatchingLimits.rightMatchingNative B))

def exactInput : PreservesPullbacks (firstLimits B) (input B) := fun f g fib =>
  preserves ((firstLimits B).pullback f g fib) (newInput B)

def exactGuard : PreservesPullbacks (firstLimits B) (guardShape (input B) (clock B) clockGuard) :=
  fun f g fib => preserves ((firstLimits B).pullback f g fib) (newGuard B)

end
end NatCubical.Glue.Sections.SignatureNativeIteratedPathInputExactness
