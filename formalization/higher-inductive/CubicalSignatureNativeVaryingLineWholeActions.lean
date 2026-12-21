import CubicalSignatureNativeVaryingLineMarkComparison
import SyntacticCwFHammockMarkedFactorActions

namespace NatCubical.Glue.Sections.SignatureNativeVaryingLineWholeActions

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingLineMarkComparison (original coarse factor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureSimplicialHomotopyCategory (Zigzag)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends) {X Y : Model ends}
  (f : Arrow X Y) (marked : (coarse ends).weak f)

private abbrev M := original ends

/-- The reverse map is the actual original backward-then-forward
two-leg hammock, with its original relative mark on the backward leg. -/
def reversePoint : Simplicial.Map Simplicial.Point (mappingSpace (M ends) Y X) :=
  MarkedFactorActions.reversePoint (M ends) f (factor ends fills f marked)

/-- Both composites with the actual two-legged reverse point are
connected to the original identity points by simplicial zigzags. -/
theorem forward_reverse :
    Zigzag (composePoints (M ends) (forward (M ends) f) (reversePoint ends fills f marked)) (unit (M ends) X) :=
  MarkedFactorActions.forward_reverse (M ends) f (factor ends fills f marked)

theorem reverse_forward :
    Zigzag (composePoints (M ends) (reversePoint ends fills f marked) (forward (M ends) f)) (unit (M ends) Y) :=
  MarkedFactorActions.reverse_forward (M ends) f (factor ends fills f marked)

variable (Z : Model ends)

/-- Postcomposition on the original unsaturated reduced hammocks is
inverted up to actual simplicial zigzags by the same original roof
word, prior to any fibrant completion. -/
theorem postZigzags :
    Zigzag ((postPoint (M ends) Z (forward (M ends) f)).thenMap (postPoint (M ends) Z (reversePoint ends fills f marked)))
      (Simplicial.Map.identity (mappingSpace (M ends) Z X)) ∧
    Zigzag ((postPoint (M ends) Z (reversePoint ends fills f marked)).thenMap (postPoint (M ends) Z (forward (M ends) f)))
      (Simplicial.Map.identity (mappingSpace (M ends) Z Y)) :=
  MarkedFactorActions.postZigzags (M ends) f (factor ends fills f marked) Z

/-- Precomposition uses the same actual reverse word and preserves
all original uncompleted mapping degrees. -/
theorem preZigzags :
    Zigzag ((prePoint (M ends) Z (reversePoint ends fills f marked)).thenMap (prePoint (M ends) Z (forward (M ends) f)))
      (Simplicial.Map.identity (mappingSpace (M ends) X Z)) ∧
    Zigzag ((prePoint (M ends) Z (forward (M ends) f)).thenMap (prePoint (M ends) Z (reversePoint ends fills f marked)))
      (Simplicial.Map.identity (mappingSpace (M ends) Y Z)) :=
  MarkedFactorActions.preZigzags (M ends) f (factor ends fills f marked) Z

end
end NatCubical.Glue.Sections.SignatureNativeVaryingLineWholeActions
