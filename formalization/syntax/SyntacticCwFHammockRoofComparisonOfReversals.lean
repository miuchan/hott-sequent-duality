import SyntacticCwFHammockRoofComparisonOfInsertions
import SyntacticCwFHammockUnpaddedLowReadback
import SyntacticCwFHammockReversalLowCompression

namespace SyntacticCwF.Hammock.LowCompression.WithReversals

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open DistinguishedColumn

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)
  {V : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  {good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop}
  (hypercovers : HypercoverSystem (D := C) V)
  (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
  (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (C.thenDo f g) → M.weak g)
  (reversals : Reversals.ReversalSystem M V good)
  (terminal : C.Obj) (toTerminal : ∀ A, C.Hom A terminal)
  (terminalUnique : ∀ {A} (first next : C.Hom A terminal), first = next)

def positiveInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (k : Nat) (X Y : C.Obj) (suffix : List Direction) :
    Inverse (eval.functor.map (insertBackward M X Y (List.replicate (k+1) .forward) suffix)) := by
  let signs : Fin suffix.length → Direction := fun i => suffix[i]
  have reads : List.ofFn signs = suffix := List.ofFn_getElem
  let middle := tailInverse M V good coverWeak cancelRight (0 : Fin 2) hypercovers cancelLeft
    (FixedShapeTail.start M signs Y) (k := k) (X := X) (Y := terminal) eval reversals
  let actual := UnpaddedCharts.realizedInverse M terminal toTerminal terminalUnique k X Y signs eval middle
  exact reads ▸ UnpaddedCharts.realizedPositiveInsertion M terminal toTerminal terminalUnique k X Y signs eval actual

/-- For any category with the specified strict reversal geometry,
    the original weak-roof entrance has an inverse under ordinary
    Kan completion. The terminal object is used only to splice the
    arbitrary signed continuation. -/
def weakRoofInverse (X Y : C.Obj)
    (marked : ∀ {a b : Cocycle (D := C) M.weak X Y}, (move : Cocycle.Refinement M.weak a b) → M.weak move.value) :
    Inverse (nativeRealization.functor.map (RoofWords.toHammock M M.weak marked (fun _ cover => cover))) := by
  apply roofInverseOfSingleInsertions M X Y nativeRealization marked
  intro before after forward
  have reads := forwardOnly_eq_replicate before forward
  cases count : before.length with
  | zero =>
    have empty : before = [] := reads.trans (by rw [count]; rfl)
    subst before
    exact realizedZeroInsertion M X Y after
  | succ k =>
    have prefixReads : before = List.replicate (k+1) .forward :=
      reads.trans (congrArg (List.replicate · Direction.forward) count)
    exact prefixReads.symm ▸ positiveInverse M hypercovers coverWeak cancelRight cancelLeft reversals
      terminal toTerminal terminalUnique nativeRealization k X Y after

end
end SyntacticCwF.Hammock.LowCompression.WithReversals
