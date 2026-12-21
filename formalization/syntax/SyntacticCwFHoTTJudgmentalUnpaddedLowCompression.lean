import SyntacticCwFHoTTJudgmentalExtendedLowCompression
import SyntacticCwFHammockUnpaddedLowCharts

namespace SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Unpadded

open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.LowCompression
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

private abbrev M := HammockRoofWords.contextualMarking
private abbrev unit := emptyContext

abbrev shortHead := UnpaddedCharts.shortHead
abbrev longHead := UnpaddedCharts.longHead

def terminalName (A : TelescopeContext) : Arrow A unit :=
  classOf (forgetAll A)

theorem terminalUnique {A : TelescopeContext} (first next : Arrow A unit) : first = next :=
  (Judgmental.forget_unique first).trans (Judgmental.forget_unique next).symm

variable {n : Nat} (k : Nat) (X Z : TelescopeContext) (signs : Fin n → Direction)

abbrev insertion := UnpaddedCharts.insertion M unit terminalName terminalUnique k X Z signs

abbrev vertex_left := UnpaddedCharts.vertex_left M unit terminalName terminalUnique k X Z signs
abbrev vertex_right := UnpaddedCharts.vertex_right M unit terminalName terminalUnique k X Z signs
abbrev edge_left := UnpaddedCharts.edge_left M unit terminalName terminalUnique k X Z signs
abbrev edge_right := UnpaddedCharts.edge_right M unit terminalName terminalUnique k X Z signs
abbrev edge_seam := UnpaddedCharts.edge_seam M unit terminalName terminalUnique k X Z signs
abbrev direction_left := UnpaddedCharts.direction_left k signs
abbrev direction_right := UnpaddedCharts.direction_right k signs
abbrev direction_seam := UnpaddedCharts.direction_seam k signs

abbrev move_left {first next} := UnpaddedCharts.move_left M unit terminalName terminalUnique k X Z signs
  (first := first) (next := next)

abbrev move_right {first next} := UnpaddedCharts.move_right M unit terminalName terminalUnique k X Z signs
  (first := first) (next := next)

/-- Realize the original contextual Low comparison and use the shared
    strict charts to eliminate the terminal padding. -/
noncomputable def realizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (insertion k X Z signs))) :=
  UnpaddedCharts.realizedInverse M unit terminalName terminalUnique k X Z signs nativeRealization
    (Extended.fixedTailRealizedInverse (k := k) (X := X) (Y := unit) (0 : Fin 2) Z signs)

end SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Unpadded
