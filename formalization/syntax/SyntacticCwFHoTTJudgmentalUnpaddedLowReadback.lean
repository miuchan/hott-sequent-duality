import SyntacticCwFHoTTJudgmentalUnpaddedLowSigns

namespace SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Unpadded

open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.LowCompression
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

private abbrev M := HammockRoofWords.contextualMarking
private abbrev unit := emptyContext

variable {n : Nat} (k : Nat) (X Z : TelescopeContext) (signs : Fin n → Direction)

abbrev column_left {rank} := UnpaddedCharts.column_left M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev column_right {rank} := UnpaddedCharts.column_right M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev column_edge_left {rank} := UnpaddedCharts.column_edge_left M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev column_edge_right {rank} := UnpaddedCharts.column_edge_right M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev column_edge_seam {rank} := UnpaddedCharts.column_edge_seam M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev numberedReads {rank} := UnpaddedCharts.numberedReads M unit terminalName terminalUnique k X Z signs (rank := rank)
abbrev literalPadding {rank} := UnpaddedCharts.literalPadding M unit terminalName terminalUnique k X Z signs (rank := rank)

/-- The literal insertion at a positive forward prefix in the original
    contextual category, with any remaining signed tail. -/
noncomputable def realizedPositiveInsertion :
    Inverse (nativeRealization.functor.map
      (DistinguishedColumn.insertBackward M X Z (List.replicate (k+1) .forward) (List.ofFn signs))) :=
  UnpaddedCharts.realizedPositiveInsertion M unit terminalName terminalUnique k X Z signs nativeRealization
    (realizedInverse k X Z signs)

noncomputable def realizedPositiveInsertionOfList (suffix : List Direction) :
    Inverse (nativeRealization.functor.map
      (DistinguishedColumn.insertBackward M X Z (List.replicate (k+1) .forward) suffix)) := by
  let sign : Fin suffix.length → Direction := fun i => suffix[i]
  have signsRead : List.ofFn sign = suffix := List.ofFn_getElem
  exact signsRead ▸ realizedPositiveInsertion k X Z sign

end SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Unpadded
