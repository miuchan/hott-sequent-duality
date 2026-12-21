import SyntacticCwFHammockComponentActions
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.MarkedFactorActions

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (inverseOfSection composeInverse)
open GuardedCarrierReflection.Localization (MarkedFactor)
open SignatureSimplicialHomotopyCategory (Zigzag)
open SignatureSimplicialRealization (Simplicial)

universe u

noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y : C.Obj}
  (f : C.Hom X Y) (parts : MarkedFactor M.weak f)

/-- The reverse map is the actual original backward-then-forward
two-leg hammock, with its original relative mark on the backward leg. -/
def reversePoint : Simplicial.Map Simplicial.Point (mappingSpace M Y X) :=
  composePoints M (backward M parts.right parts.right_marked)
    (forward M parts.left)

private def split {E : PrincipalMatching.SortCategory} {a b : E.Obj} {first next : E.Hom a b}
    (same : first = next) (inv : Inverse first) : Inverse next :=
  ⟨inv.inv, (congrArg (fun g => E.thenDo g inv.inv) same).symm.trans inv.forward_inv,
    (congrArg (E.thenDo inv.inv) same).symm.trans inv.inv_forward⟩

private def splitInverse : Inverse ((Components.inclusion M).map f) := by
  let Q := Components.inclusion M
  let L := Components.category M
  have graphBack : L.thenDo (Q.map parts.graph) (Q.map parts.left) = L.id X :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map parts.graph_left).trans (Q.map_id X))
  have graphThen : L.thenDo (Q.map parts.graph) (Q.map parts.right) = Q.map f :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map parts.graph_right)
  exact split graphThen (composeInverse
    (inverseOfSection (Components.marked_inverse M parts.left parts.left_marked) graphBack)
    (Components.marked_inverse M parts.right parts.right_marked))

/-- Both composites with the actual two-legged reverse point are
connected to the original identity points by simplicial zigzags. -/
theorem forward_reverse :
    Zigzag (composePoints M (forward M f) (reversePoint M f parts)) (unit M X) :=
  Components.zigzag_of_components (splitInverse M f parts).forward_inv

theorem reverse_forward :
    Zigzag (composePoints M (reversePoint M f parts) (forward M f)) (unit M Y) :=
  Components.zigzag_of_components (splitInverse M f parts).inv_forward

variable (Z : C.Obj)

private theorem postZigzag {L R : C.Obj} {a b : Simplicial.Map Simplicial.Point (mappingSpace M L R)}
    (motion : Zigzag a b) : Zigzag (postPoint M Z a) (postPoint M Z b) := by
  induction motion with
  | refl _ => exact .refl _
  | forward h => exact .forward (postPointHomotopy M Z h)
  | backward h => exact .backward (postPointHomotopy M Z h)
  | trans _ _ first next => exact .trans first next

private theorem preZigzag {L R : C.Obj} {a b : Simplicial.Map Simplicial.Point (mappingSpace M L R)}
    (motion : Zigzag a b) : Zigzag (prePoint M Z a) (prePoint M Z b) := by
  induction motion with
  | refl _ => exact .refl _
  | forward h => exact .forward (prePointHomotopy M Z h)
  | backward h => exact .backward (prePointHomotopy M Z h)
  | trans _ _ first next => exact .trans first next

private theorem postComp {L N R : C.Obj}
    (a : Simplicial.Map Simplicial.Point (mappingSpace M L N))
    (b : Simplicial.Map Simplicial.Point (mappingSpace M N R)) :
    (postPoint M Z a).thenMap (postPoint M Z b) = postPoint M Z (composePoints M a b) :=
  Simplicial.Map.ext (fun word => associative M word _ _)

private theorem preComp {L N R : C.Obj}
    (a : Simplicial.Map Simplicial.Point (mappingSpace M L N))
    (b : Simplicial.Map Simplicial.Point (mappingSpace M N R)) :
    (prePoint M Z b).thenMap (prePoint M Z a) = prePoint M Z (composePoints M a b) :=
  Simplicial.Map.ext (fun word => (associative M _ _ word).symm)

private theorem postUnit (R : C.Obj) :
    postPoint M Z (unit M R) = Simplicial.Map.identity (mappingSpace M Z R) :=
  Simplicial.Map.ext (fun word => right_unit M word)

private theorem preUnit (R : C.Obj) :
    prePoint M Z (unit M R) = Simplicial.Map.identity (mappingSpace M R Z) :=
  Simplicial.Map.ext (fun word => left_unit M word)

/-- Postcomposition on the original unsaturated reduced hammocks is
inverted up to actual simplicial zigzags by the same original roof
word, prior to any fibrant completion. -/
theorem postZigzags :
    Zigzag ((postPoint M Z (forward M f)).thenMap (postPoint M Z (reversePoint M f parts)))
      (Simplicial.Map.identity (mappingSpace M Z X)) ∧
    Zigzag ((postPoint M Z (reversePoint M f parts)).thenMap (postPoint M Z (forward M f)))
      (Simplicial.Map.identity (mappingSpace M Z Y)) :=
  ⟨(postComp M Z _ _).symm ▸ postUnit M Z X ▸
      postZigzag M Z (forward_reverse M f parts),
    (postComp M Z _ _).symm ▸ postUnit M Z Y ▸
      postZigzag M Z (reverse_forward M f parts)⟩

/-- Precomposition uses the same actual reverse word and preserves
all original uncompleted mapping degrees. -/
theorem preZigzags :
    Zigzag ((prePoint M Z (reversePoint M f parts)).thenMap (prePoint M Z (forward M f)))
      (Simplicial.Map.identity (mappingSpace M X Z)) ∧
    Zigzag ((prePoint M Z (forward M f)).thenMap (prePoint M Z (reversePoint M f parts)))
      (Simplicial.Map.identity (mappingSpace M Y Z)) :=
  ⟨(preComp M Z _ _).symm ▸ preUnit M Z X ▸
      preZigzag M Z (forward_reverse M f parts),
    (preComp M Z _ _).symm ▸ preUnit M Z Y ▸
      preZigzag M Z (reverse_forward M f parts)⟩


end
end SyntacticCwF.Hammock.MarkedFactorActions
