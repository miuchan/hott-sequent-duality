import CubicalSignatureBrownMappingPaths
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeUpperPathUniform

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)

universe u
noncomputable section

def reverse (A : Presheaf.{u}) : Map (paths A) (paths A) where
  apply {d} line := A.restrict line (reverseLineSub d)
  natural line sub := restrict_reverseLine_lift A line sub

variable {A B : Presheaf.{u}} (over : Map A B)

/-- Keep a whole base path together with the prescribed upper cube. -/
def relativeUpper : Map (paths A) ((endpoint B true).pullback over) where
  apply line := ⟨((endpoint A true).apply line, over.apply line), over.natural line (CubeSub.close true)⟩
  natural line sub := Subtype.ext (Prod.ext ((endpoint A true).natural line sub) (over.natural line sub.lift))

private def turn (side : Bool) : Map ((endpoint B side).pullback over) ((endpoint B (!side)).pullback over) where
  apply point := ⟨(point.val.1, (reverse B).apply point.val.2),
    by cases side <;> exact (restrict_reverseLine_close B point.val.2 _).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((reverse B).natural point.val.2 sub))

private theorem turn_twice (side : Bool) {d : Nat} (point : ((endpoint B side).pullback over).At d) :
    (turn over (!side)).apply ((turn over side).apply point) ≍ point := by
  cases side <;> exact heq_of_eq (Subtype.ext (Prod.ext rfl (restrict_reverseLine_twice B point.val.2)))

/-- A relative Kan operation extends a whole cube path from its exact
    upper endpoint, holding the original partial path family fixed. -/
def uniform (chosen : Kan Cofibrations.original over) :
    UniformFillers (over := relativeUpper over) Cofibrations.original :=
  UniformFillers.retract (larger := relativeLower over) {
    intoDomain := reverse A
    backDomain := reverse A
    intoBase := turn over true
    backBase := turn over false
    intoSquare line := Subtype.ext (Prod.ext (restrict_reverseLine_close A line false)
      (over.natural line (reverseLineSub _)).symm)
    backSquare line := Subtype.ext (Prod.ext (restrict_reverseLine_close A line true)
      (over.natural line (reverseLineSub _)).symm)
    domainCancel := restrict_reverseLine_twice A
    baseCancel point := eq_of_heq (turn_twice over true point) } (relativeLowerUniform over chosen)

end
end NatCubical.Glue.Sections.SignatureNativeUpperPathUniform
