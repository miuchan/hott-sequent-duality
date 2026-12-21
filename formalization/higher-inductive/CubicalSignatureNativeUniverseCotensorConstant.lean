import CubicalSignatureNativeUniverseCotensors

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget)

universe u

noncomputable section

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B) (rank : Nat)

private def stationaryCube : Cube family.family.projection family rank :=
  ⟨forget family.family.total rank, fun _ => rfl⟩

/-- Name a constant cube in the literal small cotensor. -/
def constantFamily : FamilyMap family.family.projection
    (cotensor family rank).family.projection (Map.identityMap B) :=
  nameFamily family rank (stationaryCube family rank)

theorem asCube_constant {d : Nat} (point : family.family.total.At d) :
    asCube family rank ((constantFamily family rank).value.apply point) =
      family.family.total.restrict point (exterior rank d) :=
  nameFamily_asCube family rank (stationaryCube family rank) point

theorem element_constant {d : Nat} (point : family.family.total.At d) (ticks : CubeSub rank d) :
    element family rank ((constantFamily family rank).value.apply point) ticks = point := by
  unfold element
  rw [asCube_constant, family.family.total.compose, exterior_join, family.family.total.identity]

/-- Enlarging a box named by the constant family map only weakens its
    original extent, cap and walls along the parameter block. -/
theorem enlargeBox_constant {d : Nat} (box : Box family.family.projection d) :
    enlargeBox family rank ((constantFamily family rank).mapBox box) = box.pull (exterior rank d) := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact asCube_constant family rank box.cap
  · intro e sub before after
    change element family rank
      ((constantFamily family rank).value.apply (box.side.value ((exterior rank d).thenDo sub) before))
      (((clocks rank d).thenDo sub).thenDo CubeSub.weaken) =
        box.side.value ((exterior rank d).thenDo sub) after
    exact element_constant family rank _ _

/-- The constant map into any finite cotensor preserves the chosen Kan
    composition, including its result over every exterior cube. -/
theorem constant_preserves :
    (constantFamily family rank).Preserves family.kan (cotensor family rank).kan := by
  intro d box allowed
  apply asCube_injective family rank
  rw [asCube_constant]
  change _ = asCube family rank (composeCotensor family rank ((constantFamily family rank).mapBox box) allowed)
  exact (family.kan.natural box allowed (exterior rank d)).trans
    ((family.kan.compose_equal (enlargeBox_constant family rank box).symm _ _).trans
      (composeCotensor_asCube family rank ((constantFamily family rank).mapBox box) allowed).symm)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors
