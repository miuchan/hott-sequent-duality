import SyntacticCwFHammockAdjoinTerminalRoofs
import SyntacticCwFHammockAdjoinTerminalReversals
import SyntacticCwFHammockRoofComparisonOfReversals

namespace SyntacticCwF.Hammock.LowCompression

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C)
  (good : ∀ {A X Y}, C.Hom A X → C.Hom A Y → Prop)
  (covers : HypercoverSystem (D := C) V.weak)
  (coverWeak : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (C.thenDo f g) → M.weak g)
  (reversals : Reversals.ReversalSystem M V.weak good) (X Y : C.Obj)

private theorem refineOriginal {a b : Cocycle (D := C) M.weak X Y}
    (move : Cocycle.Refinement M.weak a b) (cancelRight :
      ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (C.thenDo f g) → M.weak f) :
    M.weak move.value :=
  cancelRight b.cover (move.left.symm ▸ a.cover)

/-- The existing Low insertion theorem applies without a terminal
    in the original category. The formal new terminal leaves the
    original roof and reduced hammock simplicial sets strictly unchanged. -/
def weakRoofInverseWithoutTerminal :
    Inverse (nativeRealization.functor.map (RoofWords.toHammock M M.weak (X := X) (Y := Y)
      (fun move => refineOriginal M X Y move cancelRight) (fun _ mark => mark))) :=
  AdjoinTerminal.transferEntrance M X Y M (fun _ mark => mark) (fun move => refineOriginal M X Y move cancelRight)
    nativeRealization (WithReversals.weakRoofInverse (AdjoinTerminal.marking M)
      (AdjoinTerminal.hypercovers V covers) (AdjoinTerminal.keepExtended V M coverWeak)
      (AdjoinTerminal.cancelExtendedRight M cancelRight) (AdjoinTerminal.cancelExtendedLeft M cancelLeft)
      (AdjoinTerminal.reversals M V good reversals) (AdjoinTerminal.terminal C) (AdjoinTerminal.toTerminal C)
      (AdjoinTerminal.terminal_unique C) (some X) (some Y)
      (fun {a b} move => AdjoinTerminal.cancelExtendedRight M cancelRight b.cover (move.left.symm ▸ a.cover)))

end
end SyntacticCwF.Hammock.LowCompression
