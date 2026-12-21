import SyntacticCwFHammockLowWithoutTerminal
import CubicalSignatureMarkedRoofReplacement
import CubicalSignatureSimplicialHomotopyCategory

namespace SyntacticCwF.Hammock.LowCompression

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Inverse)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureMarkedRoofReplacement (Replacement replace includeOriginal coarseUnit)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} (W M : Marking C) (X Y : C.Obj)
  (widen : ∀ {A B} (f : C.Hom A B), W.weak f → M.weak f)
  (cancel : ∀ {A B T} {f : C.Hom A B} {g : C.Hom B T}, M.weak g → M.weak (C.thenDo f g) → M.weak f)

include cancel in
private theorem weakRefiner {a b : Cocycle (D := C) M.weak X Y} (move : Cocycle.Refinement M.weak a b) :
    M.weak move.value :=
  cancel b.cover (move.left.symm ▸ a.cover)

include widen cancel in
private theorem narrowRefiner {a b : Cocycle (D := C) W.weak X Y} (move : Cocycle.Refinement W.weak a b) :
    M.weak move.value :=
  cancel (widen b.left b.cover) (move.left.symm ▸ widen a.left a.cover)

abbrev narrowEntrance :=
  RoofWords.toHammock M W.weak (X := X) (Y := Y) (narrowRefiner W M X Y widen cancel) widen

abbrev weakEntrance :=
  RoofWords.toHammock M M.weak (X := X) (Y := Y) (weakRefiner M X Y cancel) (fun _ mark => mark)

/-- Only the denominator proof changes across the strict inclusion.
    The two entrances therefore agree on the entire original simplex. -/
theorem narrowEntrance_reads :
    (Simplicial.nerveMap (includeOriginal (X := X) Y widen)).thenMap (weakEntrance M X Y cancel) =
      narrowEntrance W M X Y widen cancel :=
  Simplicial.Map.ext (fun _ => rfl)

/-- The chosen replacement gives an actual simplicial homotopy in
    the reduced hammock for each whole original weak-roof simplex. -/
def replacementMotion (data : Replacement W M X) :
    Simplicial.Homotopy (weakEntrance M X Y cancel)
      ((Simplicial.nerveMap (replace Y data)).thenMap (narrowEntrance W M X Y widen cancel)) :=
  let motion := Simplicial.nerveHomotopy (Nerve.transformationHomotopy (coarseUnit Y data widen))
  have reads : (Simplicial.nerveMap ((replace Y data).comp (includeOriginal (X := X) Y widen))).thenMap
      (weakEntrance M X Y cancel) =
        (Simplicial.nerveMap (replace Y data)).thenMap (narrowEntrance W M X Y widen cancel) :=
    Simplicial.Map.ext (fun _ => rfl)
  reads ▸ Homotopy.postcompose motion (weakEntrance M X Y cancel)

/-- A realized inverse for the weak-roof entrance transfers to the
    actual original roof entrance using the chosen replacement. -/
def narrowInverseOfWeak {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (data : Replacement W M X) (known : Inverse (eval.functor.map (weakEntrance M X Y cancel))) :
    Inverse (eval.functor.map (narrowEntrance W M X Y widen cancel)) :=
  narrowEntrance_reads W M X Y widen cancel ▸ eval.composed
    (NatCubical.Glue.Sections.SignatureMarkedRoofReplacement.realizedInverse Y data widen eval) known

/-- The terminal-free Low criterion for original strict roofs with
    a functorial replacement of arbitrary weak denominators. -/
def narrowRoofInverseWithoutTerminal (V : Marking C)
    (good : ∀ {A B T}, C.Hom A B → C.Hom A T → Prop)
    (covers : HypercoverSystem (D := C) V.weak)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
    (cancelLeft : ∀ {A B T} {f : C.Hom A B} {g : C.Hom B T}, M.weak f → M.weak (C.thenDo f g) → M.weak g)
    (reversals : Reversals.ReversalSystem M V.weak good) (data : Replacement W M X) :
    Inverse (nativeRealization.functor.map (narrowEntrance W M X Y widen cancel)) :=
  narrowInverseOfWeak W M X Y widen cancel nativeRealization data
    (weakRoofInverseWithoutTerminal M V good covers coverWeak cancel cancelLeft reversals X Y)

end
end SyntacticCwF.Hammock.LowCompression
