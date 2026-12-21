import CubicalSignatureNativeFixedSpanMovingRoofReplacement
import SyntacticCwFHammockMarkedClassificationReplacement

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanClassificationSaturation

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanMappingPaths (allWeak)
open SignatureNativeFixedSpanHammockEntrance (originalMarks all_saturated)
open SignatureNativeFixedSpanMovingRoofReplacement (replacement action_marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves
open SignatureSimplicialRealization (Bisimplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open MarkedRowsCofinality (ActionAlongTarget)

universe u
noncomputable section

variable {K : Context.{u}} (ends : Bool → Model K)

private abbrev spans := category ends
private abbrev V := originalMarks ends
private abbrev M := allWeak ends
private abbrev Sat := SaturatedRoofs.marking (V ends)

private theorem actionAlongTarget : ActionAlongTarget (V ends) (M ends) (replacement ends) :=
  ActionAlongTarget.ofSides _ _ (replacement ends) (fun move => action_marked move)

private abbrev allComparison := MarkedClassificationReplacement.comparison (M ends) (V ends) (fun _ _ => trivial)

private def allRowInverse (n : Nat) :
    Inverse (nativeRealization.functor.map ((allComparison ends).row n)) :=
  MarkedClassificationReplacement.rowInverse (M ends) (V ends) (fun _ _ => trivial)
    (replacement ends) (fun _ => trivial) (actionAlongTarget ends) n

private theorem markingExt {C : SortCategory.{u,u}} {U W : Marking C}
    (same : ∀ {X Y} (f : C.Hom X Y), U.weak f ↔ W.weak f) : U = W := by
  cases U with
  | mk first first_id first_comp =>
    cases W with
    | mk next next_id next_comp =>
      have weakEq : @first = @next := funext fun _ => funext fun _ => funext fun f => propext (same f)
      cases weakEq
      rfl

/-- Saturation of the original fixed-span marks is the entire map
    class, by the original relative mapping-path factors. -/
theorem saturated_eq : Sat ends = M ends :=
  markingExt (fun f => ⟨fun _ => trivial, fun _ => all_saturated ends f⟩)

/-- The canonical comparison of original and saturated classification
    diagrams retains every original horizontal arrow in every row. -/
abbrev comparison := MarkedClassificationReplacement.comparison (Sat ends) (V ends) (SaturatedRoofs.includesOriginal (V ends))

/-- All actual rows of the fixed-profile classification diagram are
    invariant under saturation of the original marking. -/
def rowInverse (n : Nat) :
    Inverse (nativeRealization.functor.map ((comparison ends).row n)) :=
  let Property := fun M : Marking (spans ends) =>
    ∀ (keeps : ∀ {X Y} (f : (spans ends).Hom X Y), (V ends).weak f → M.weak f),
      Inverse (nativeRealization.functor.map ((MarkedClassificationReplacement.comparison M (V ends) keeps).row n))
  let proved : Property (M ends) := fun _ => allRowInverse ends n
  let byEquality : Property (Sat ends) := Eq.mpr (congrArg Property (saturated_eq ends)) proved
  byEquality (SaturatedRoofs.includesOriginal (V ends))

/-- Strict bisimplicial compatibility of the row comparison yields the
    realized diagonal equivalence for the same original comparison. -/
def diagonalInverse :
    Inverse (nativeRealization.functor.map (comparison ends).diagonal) :=
  nativeRealization.rows (comparison ends) (rowInverse ends)

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanClassificationSaturation
