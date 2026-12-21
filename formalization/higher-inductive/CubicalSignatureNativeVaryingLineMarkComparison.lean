import CubicalSignatureNativeVaryingArrowReplacement
import SyntacticCwFHammockMarkingComparison

namespace NatCubical.Glue.Sections.SignatureNativeVaryingLineMarkComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks)
open SignatureNativeVaryingArrowReplacement
  (Inputs middle left right sectionOf left_marked right_marked section_left section_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection.Localization (MarkedFactor)
open RoofNerves
open SyntacticCwF.Hammock

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends

abbrev original := lineMarks ends
abbrev coarse := SignatureNativeVaryingMarkedTransportRows.lineMarks ends

theorem intoCoarse {X Y : Model ends} (f : Arrow X Y) (mark : (original ends).weak f) :
    (coarse ends).weak f :=
  mark.1

variable (fills : RelativeEndpointFills ends)

/-- The original strict forward edge factors through the globally
chosen replacement with two originally marked roof legs. -/
def factor {X Y : Model ends} (f : Arrow X Y) (mark : (coarse ends).weak f) :
    MarkedFactor (original ends).weak f :=
  let input : (Inputs ends).Obj := ⟨X, Y, f, mark⟩
  ⟨(middle fills).obj input, (sectionOf fills).component input, (left fills).component input,
    (right fills).component input, section_left fills input, section_right fills input,
    left_marked fills input, right_marked fills input⟩

def originalInverse {X Y : Model ends} (f : Arrow X Y) (mark : (coarse ends).weak f) :
    Inverse ((Components.inclusion (original ends)).map f) :=
  Components.inverseFromWords (original ends) f (factor ends fills f mark).inverse

include fills in
private theorem known {X Y : Model ends} (f : Arrow X Y) (mark : (coarse ends).weak f) :
    Nonempty (Inverse ((Components.inclusion (original ends)).map f)) :=
  ⟨originalInverse ends fills f mark⟩

include fills in
/-- Saturation of the original matching fillers gives exactly the
same arrow predicate as saturation of the prior-model marks. -/
theorem saturations :
    SaturatedRoofs.marking (original ends) = SaturatedRoofs.marking (coarse ends) :=
  MarkingComparison.saturation_eq (original ends) (coarse ends) (intoCoarse ends) (known ends fills)

/-- This is a strict simplicial inverse on the entire saturated
reduced hammock, including every finite length and degree. -/
def saturatedHammockInverse (X Y : Model ends) :=
  MarkingComparison.saturatedInverse (original ends) (coarse ends) (intoCoarse ends) (known ends fills) X Y

end
end NatCubical.Glue.Sections.SignatureNativeVaryingLineMarkComparison
