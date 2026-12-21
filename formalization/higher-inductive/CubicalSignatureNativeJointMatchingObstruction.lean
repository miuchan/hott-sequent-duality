import CubicalFreeChosenCirclePoints
import CubicalSignatureNativeDirectedMappingFamilies
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeJointMatchingObstruction

open BoundSides (CubeSub)
open SignatureNativeDirectedMappingFamilies (Product)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

variable (E : Presheaf.{u})

def jointIdentity : Map E (Product E E) := ⟨fun point => (point, point), fun _ _ => rfl⟩

private abbrev bottom (edge : E.At 1) := E.restrict edge (CubeSub.close false)
private abbrev top (edge : E.At 1) := E.restrict edge (CubeSub.close true)

private def divergingRequest (edge : E.At 1) : Box (jointIdentity E) 0 where
  parameter := (E.restrict (bottom E edge) CubeSub.weaken, edge)
  extent := Extent.empty 0
  cap := bottom E edge
  side := ⟨fun _ active => (Extent.empty_elim active).elim,
    fun _ _ active _ => (Extent.empty_elim active).elim,
    fun _ active _ => (Extent.empty_elim active).elim⟩
  capAt := Prod.ext (restrict_weaken_close E (bottom E edge) false).symm rfl
  sideAt _ active := (Extent.empty_elim active).elim
  lower _ active := (Extent.empty_elim active).elim

/-- Joint Kan lifting can fail when each leg is an identity. The cap
    asks for one common vertex, and the two upper requests disagree. -/
theorem no_jointKan (edge : E.At 1) (distinct : bottom E edge ≠ top E edge) :
    ¬ Nonempty (Kan Cofibrations.original (jointIdentity E)) := by
  rintro ⟨kan⟩
  let box := divergingRequest E edge
  let allowed : Cofibrations.original.allows box.extent := Extent.empty_allowed 0
  have upper := kan.atUpper box allowed
  have first : kan.compose box allowed = E.restrict (E.restrict (bottom E edge) CubeSub.weaken) (CubeSub.close true) :=
    congrArg Prod.fst upper
  have second : kan.compose box allowed = top E edge := congrArg Prod.snd upper
  exact distinct (((first.trans (restrict_weaken_close E (bottom E edge) true)).symm).trans second)

private abbrev testSpace := FreeChosenCirclePoints.Counting.space

private def testEdge : testSpace.At 1 := fun vertex => if vertex 0 then 1 else 0

/-- Separate uniform lifting, including a uniform left leg, does not
    imply uniform or even Kan lifting of the two joint requests. -/
theorem separate_not_joint : Nonempty (UniformFillers (over := Map.identityMap testSpace) Cofibrations.original) ∧
    ¬ Nonempty (Kan Cofibrations.original (jointIdentity testSpace)) := by
  refine ⟨⟨UniformFillers.identity testSpace Cofibrations.original⟩, no_jointKan testSpace testEdge ?_⟩
  intro equality
  have impossible := congrArg (fun vertex => vertex Fin.elim0) equality
  exact (by decide : (0 : Nat) ≠ 1) impossible

end NatCubical.Glue.Sections.SignatureNativeJointMatchingObstruction
