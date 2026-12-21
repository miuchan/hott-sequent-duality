import SyntacticCwFHammockRoofProducts
import SyntacticCwFHammockRoofPostNaturality

namespace SyntacticCwF.Hammock.RoofProducts

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialMappingObject (product productMap)
open NatCubical.Glue.Sections.SignatureSimplicialProductRealization (pair productInverse)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C)
  {W : ∀ {S T : C.Obj}, C.Hom S T → Prop} (system : HypercoverSystem (D := C) W)
  {S X Y : C.Obj} {l : C.Hom X S} {r : C.Hom Y S} (P : Pullback (D := C) l r)
  (terminal : ∀ {A : C.Obj} (first next : C.Hom A S), first = next)

/-- The two actual endpoint projections, read on the complete
    simplicial hammock mapping space. -/
noncomputable def hammockPair :
    Simplicial.Map (mappingSpace M S P.apex) (product (mappingSpace M S X) (mappingSpace M S Y)) :=
  pair (postPoint M S (forward M P.left)) (postPoint M S (forward M P.right))

variable
  (refines : ∀ {T : C.Obj} {first next : Cocycle W S T}, (move : Cocycle.Refinement W first next) → M.weak move.value)
  (covered : ∀ {U V : C.Obj} (f : C.Hom U V), W f → M.weak f)

private noncomputable abbrev entrance (T : C.Obj) :=
  RoofWords.toHammock M W (X := S) (Y := T) refines covered

/-- The comparison is a strict square on the original roof and
    hammock simplices, using actual right-leg fusion for both projections. -/
theorem hammockPair_reads :
    (compare (W := W) P).thenMap (productMap (entrance M refines covered X) (entrance M refines covered Y)) =
      (entrance M refines covered P.apex).thenMap (hammockPair M P) := by
  rw [compare_reads]
  apply Simplicial.Map.ext
  intro n point
  exact Prod.ext
    (congrArg (fun map : Simplicial.Map _ (mappingSpace M S X) => map.apply point)
      (RoofWords.toHammock_post M W refines refines covered P.left))
    (congrArg (fun map : Simplicial.Map _ (mappingSpace M S Y) => map.apply point)
      (RoofWords.toHammock_post M W refines refines covered P.right))

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- The two original projections identify an actual product endpoint
    hammock with the product of the section hammocks. -/
noncomputable def hammockPairInverse
    (joint : Inverse (eval.functor.map (entrance M refines covered P.apex)))
    (first : Inverse (eval.functor.map (entrance M refines covered X)))
    (second : Inverse (eval.functor.map (entrance M refines covered Y))) :
    Inverse (eval.functor.map (hammockPair M P)) := by
  let r := eval.functor
  let source := entrance M refines covered P.apex
  let target := productMap (entrance M refines covered X) (entrance M refines covered Y)
  let top := compare (W := W) P
  let bottom := hammockPair M P
  have square := (r.map_comp top target).symm.trans
    ((congrArg r.map (hammockPair_reads M P refines covered)).trans (r.map_comp source bottom))
  exact InvertibleSquare.bottom square joint
    (productInverse eval (entrance M refines covered X) (entrance M refines covered Y) first second)
    (realizedInverse system P terminal eval)

end SyntacticCwF.Hammock.RoofProducts
