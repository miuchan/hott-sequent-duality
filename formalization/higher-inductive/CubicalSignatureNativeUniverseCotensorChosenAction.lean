import CubicalSignatureNativeUniverseCotensorAction
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)

universe u

noncomputable section

variable {A B : Context.{u}} {X : Fibrant.{u+1,u} A} {Y : Fibrant.{u+1,u} B}
  {base : Map A B} (arrow : FamilyMap X.family.projection Y.family.projection base) (rank : Nat)

theorem action_element {d : Nat} (point : (cotensor X rank).family.total.At d) (ticks : CubeSub rank d) :
    element Y rank ((action arrow rank).value.apply point) ticks = arrow.value.apply (element X rank point ticks) :=
  (congrArg (fun value => Y.family.total.restrict value (join CubeSub.identity ticks))
    (action_block arrow rank point)).trans (arrow.value.natural (asCube X rank point) (join CubeSub.identity ticks))

/-- Mapping all values in a cotensor box commutes exactly with enlarging
    that box by the full finite parameter block. -/
theorem enlargeBox_action {d : Nat} (box : Box (cotensor X rank).family.projection d) :
    enlargeBox Y rank ((action arrow rank).mapBox box) = arrow.mapBox (enlargeBox X rank box) := by
  apply Box.ext_components
  · exact base.natural box.parameter (exterior rank (d+1))
  · rfl
  · exact action_block arrow rank box.cap
  · intro e sub before after
    change element Y rank
      ((action arrow rank).value.apply (box.side.value ((exterior rank d).thenDo sub) before))
      (((clocks rank d).thenDo sub).thenDo CubeSub.weaken) =
      arrow.value.apply (element X rank (box.side.value ((exterior rank d).thenDo sub) after)
        (((clocks rank d).thenDo sub).thenDo CubeSub.weaken))
    exact action_element arrow rank _ _

/-- Cotensoring a family map that preserves the original chosen Kan
    operation preserves the actual chosen operation on both cotensors. -/
theorem action_preserves (preserves : arrow.Preserves X.kan Y.kan) :
    (action arrow rank).Preserves (cotensor X rank).kan (cotensor Y rank).kan := by
  intro d box allowed
  apply asCube_injective Y rank
  exact (action_block arrow rank _).trans
    ((congrArg arrow.value.apply (composeCotensor_asCube X rank box allowed)).trans
      ((preserves (enlargeBox X rank box) (Cofibrations.original.pull allowed (exterior rank d))).trans
        ((Y.kan.compose_equal (enlargeBox_action arrow rank box).symm _ _).trans
          (composeCotensor_asCube Y rank ((action arrow rank).mapBox box) allowed).symm)))

/-- The cotensor/reindex chart also identifies the actual chosen Kan
    operations on the two reindexed families. -/
def reindexFibrantIso (Y : Fibrant.{u+1,u} B) (base : Map A B) (rank : Nat) :
    FibrantIso (cotensor (Y.reindex base) rank) ((cotensor Y rank).reindex base) :=
  Fibrant.reindexIso (reindexAction Y base rank) (reindexChart Y base rank)
    (action_preserves (X := Y.reindex base) (Y := Y) (Y.family.reindexFamilyMap base) rank (Y.reindex_preserves base))

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors
