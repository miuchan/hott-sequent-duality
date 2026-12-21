import CubicalSignatureNativeUniverseCotensorChosenAction

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)

universe u

noncomputable section

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B) (rank : Nat)

private abbrev once := cotensor family rank
private abbrev twice := cotensor (once family rank) rank

private def diagonalClock (rank d : Nat) : CubeSub (rank+(rank+d)) (rank+d) :=
  join CubeSub.identity (clocks rank d)

private theorem diagonal_exterior (rank d : Nat) :
    (exterior rank (rank+d)).thenDo (diagonalClock rank d) = CubeSub.identity :=
  exterior_join CubeSub.identity (clocks rank d)

private theorem diagonal_clocks (rank d : Nat) :
    (clocks rank (rank+d)).thenDo (diagonalClock rank d) = clocks rank d :=
  clocks_join CubeSub.identity (clocks rank d)

private def diagonalAt {d : Nat} (point : (twice family rank).family.total.At d) : (once family rank).family.total.At d :=
  let value := asCube (once family rank) rank point
  ofCube family rank point.1 (element family rank value (clocks rank d)) (element_over family rank value _)

private theorem diagonalAt_block {d : Nat} (point : (twice family rank).family.total.At d) :
    asCube family rank (diagonalAt family rank point) = element family rank (asCube (once family rank) rank point) (clocks rank d) :=
  asCube_of family rank point.1 _ (element_over family rank (asCube (once family rank) rank point) (clocks rank d))

/-- Identify the two finite parameter blocks and keep every exterior axis. -/
def diagonalFamily : FamilyMap (twice family rank).family.projection (once family rank).family.projection (Map.identityMap B) where
  value := ⟨diagonalAt family rank, fun {d e} point sub => by
    apply asCube_injective family rank
    exact (asCube_restrict family rank (diagonalAt family rank point) sub).symm.trans
      ((congrArg (fun cube => family.family.total.restrict cube (extend rank sub)) (diagonalAt_block family rank point)).trans
        ((element_natural family rank (asCube (once family rank) rank point) (clocks rank d) (extend rank sub)).trans
          ((congrArg (fun value => element family rank value ((clocks rank d).thenDo (extend rank sub)))
            (asCube_restrict (once family rank) rank point sub)).trans
            ((congrArg (element family rank (asCube (once family rank) rank ((twice family rank).family.total.restrict point sub)))
              (clocks_extend rank sub)).trans (diagonalAt_block family rank _).symm))))⟩
  over _ := rfl

theorem diagonal_element {d : Nat} (point : (twice family rank).family.total.At d) (ticks : CubeSub rank d) :
    element family rank ((diagonalFamily family rank).value.apply point) ticks =
      element family rank (element (once family rank) rank point ticks) ticks := by
  unfold element at ⊢
  change family.family.total.restrict (asCube family rank (diagonalAt family rank point)) (join CubeSub.identity ticks) = _
  rw [diagonalAt_block]
  exact (element_natural family rank (asCube (once family rank) rank point) (clocks rank d) (join CubeSub.identity ticks)).trans
    (congrArg (element family rank (element (once family rank) rank point ticks)) (clocks_join CubeSub.identity ticks))

/-- A simultaneous evaluation sees both copies of the parameter as the
    same clock, in the complete composition box. -/
theorem enlargeBox_diagonal {d : Nat} (box : Box (twice family rank).family.projection d) :
    enlargeBox family rank ((diagonalFamily family rank).mapBox box) =
      (enlargeBox family rank (enlargeBox (once family rank) rank box)).pull (diagonalClock rank d) := by
  apply Box.ext_components
  · change B.restrict box.parameter (exterior rank (d+1)) =
      B.restrict (B.restrict (B.restrict box.parameter (exterior rank (d+1))) (exterior rank ((rank+d)+1)))
        (diagonalClock rank d).lift
    rw [B.compose (B.restrict box.parameter (exterior rank (d+1))), show exterior rank ((rank+d)+1) = (exterior rank (rank+d)).lift from rfl,
      CubeSub.lift_compose, diagonal_exterior, cube_lift_identity, B.identity]
  · change box.extent.pull (exterior rank d) =
      ((box.extent.pull (exterior rank d)).pull (exterior rank (rank+d))).pull (diagonalClock rank d)
    rw [Extent.pull_compose_extent, diagonal_exterior]
    exact Extent.ext_holds (fun _ => Iff.rfl)
  · exact diagonalAt_block family rank box.cap
  · intro e sub active after
    have extCoords : (exterior rank (rank+d)).thenDo ((diagonalClock rank d).thenDo sub) = sub := by
      rw [← cube_compose, diagonal_exterior, cube_left_identity]
    have clockCoords : (clocks rank (rank+d)).thenDo ((diagonalClock rank d).thenDo sub) = (clocks rank d).thenDo sub := by
      rw [← cube_compose, diagonal_clocks]
    let outer := (exterior rank d).thenDo sub
    let inner := (exterior rank (rank+d)).thenDo ((diagonalClock rank d).thenDo sub)
    let ticks := ((clocks rank d).thenDo sub).thenDo CubeSub.weaken
    change element family rank ((diagonalFamily family rank).value.apply (box.side.value outer active)) ticks =
      element family rank (element (once family rank) rank (box.side.value ((exterior rank d).thenDo inner) after)
        (((clocks rank d).thenDo inner).thenDo CubeSub.weaken))
        (((clocks rank (rank+d)).thenDo ((diagonalClock rank d).thenDo sub)).thenDo CubeSub.weaken)
    have wall := box.side.value_congr (congrArg (exterior rank d).thenDo extCoords.symm) active after
    refine (diagonal_element family rank _ ticks).trans ?_
    exact (congrArg (fun cube => element family rank (element (once family rank) rank cube ticks) ticks) wall).trans
      ((congrArg (fun tick => element family rank
        (element (once family rank) rank (box.side.value ((exterior rank d).thenDo inner) after) tick) ticks)
        (congrArg (fun move => ((clocks rank d).thenDo move).thenDo CubeSub.weaken) extCoords.symm)).trans
        (congrArg (element family rank
          (element (once family rank) rank (box.side.value ((exterior rank d).thenDo inner) after)
            (((clocks rank d).thenDo inner).thenDo CubeSub.weaken)))
          (congrArg (fun move => move.thenDo CubeSub.weaken) clockCoords.symm)))

/-- Taking the same whole cube in both parameter blocks preserves Kan exactly. -/
theorem diagonal_preserves :
    (diagonalFamily family rank).Preserves (twice family rank).kan (once family rank).kan := by
  intro d box allowed
  apply asCube_injective family rank
  let expanded := enlargeBox (once family rank) rank box
  let face := Cofibrations.original.pull allowed (exterior rank d)
  let both := enlargeBox family rank expanded
  let bothFace := Cofibrations.original.pull face (exterior rank (rank+d))
  refine (diagonalAt_block family rank _).trans ?_
  refine (congrArg (fun point => element family rank point (clocks rank d))
    (composeCotensor_asCube (once family rank) rank box allowed)).trans ?_
  change family.family.total.restrict (asCube family rank (composeCotensor family rank expanded face)) (diagonalClock rank d) = _
  refine (congrArg (fun value => family.family.total.restrict value (diagonalClock rank d))
    (composeCotensor_asCube family rank expanded face)).trans ?_
  exact (family.kan.natural both bothFace (diagonalClock rank d)).trans
    ((family.kan.compose_equal (enlargeBox_diagonal family rank box).symm _ _).trans
      (composeCotensor_asCube family rank ((diagonalFamily family rank).mapBox box) allowed).symm)

private theorem universal_element {d : Nat} (point : (once family rank).family.total.At d) :
    element family rank ((once family rank).family.total.restrict point (exterior rank d)) (clocks rank d) =
      asCube family rank point := by
  have exact : join (exterior rank d) (clocks rank d) = CubeSub.identity := by
    simpa only [cube_right_identity] using join_split (n := rank) (d := d) (CubeSub.identity : CubeSub (rank+d) (rank+d))
  exact (element_joined family rank point (exterior rank d) (clocks rank d)).trans
    ((congrArg (family.family.total.restrict (asCube family rank point)) exact).trans (family.family.total.identity _))

/-- Comparing all actual specialized values determines the natural
    map into a cotensor, using a generic full-rank coordinate. -/
theorem cotensor_value_ext {E : Context.{u}} {first next : Map E (once family rank).family.total}
    (same : ∀ {d : Nat} (point : E.At d) (ticks : CubeSub rank d),
      element family rank (first.apply point) ticks = element family rank (next.apply point) ticks) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  apply asCube_injective family rank
  exact (universal_element family rank (first.apply point)).symm.trans
    ((congrArg (fun value => element family rank value (clocks rank d)) (first.natural point (exterior rank d))).trans
      ((same (E.restrict point (exterior rank d)) (clocks rank d)).trans
        ((congrArg (fun value => element family rank value (clocks rank d)) (next.natural point (exterior rank d))).symm.trans
          (universal_element family rank (next.apply point)))))

theorem diagonal_outer_unit :
    (constantFamily (once family rank) rank).value.thenMap (diagonalFamily family rank).value = Map.identityMap _ := by
  apply cotensor_value_ext family rank
  intro d point ticks
  change element family rank ((diagonalFamily family rank).value.apply ((constantFamily (once family rank) rank).value.apply point))
    ticks = element family rank point ticks
  rw [diagonal_element, element_constant]

theorem diagonal_inner_unit :
    (action (constantFamily family rank) rank).value.thenMap (diagonalFamily family rank).value = Map.identityMap _ := by
  apply cotensor_value_ext family rank
  intro d point ticks
  change element family rank ((diagonalFamily family rank).value.apply ((action (constantFamily family rank) rank).value.apply point))
    ticks = element family rank point ticks
  rw [diagonal_element, action_element, element_constant]

theorem diagonal_assoc :
    (action (diagonalFamily family rank) rank).value.thenMap (diagonalFamily family rank).value =
      (diagonalFamily (once family rank) rank).value.thenMap (diagonalFamily family rank).value := by
  apply cotensor_value_ext family rank
  intro d point ticks
  change element family rank ((diagonalFamily family rank).value.apply ((action (diagonalFamily family rank) rank).value.apply point)) ticks =
    element family rank ((diagonalFamily family rank).value.apply ((diagonalFamily (once family rank) rank).value.apply point)) ticks
  rw [diagonal_element, action_element, diagonal_element, diagonal_element, diagonal_element]

theorem action_value_congr {A : Context.{u}} {source : Fibrant.{u+1,u} A}
    {firstBase nextBase : Map A B}
    {first : FamilyMap source.family.projection family.family.projection firstBase}
    {next : FamilyMap source.family.projection family.family.projection nextBase}
    (reads : first.value = next.value) : (action first rank).value = (action next rank).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply asCube_injective family rank
  exact (action_block first rank point).trans
    ((congrArg (fun map => map.apply (asCube source rank point)) reads).trans (action_block next rank point).symm)

variable {A : Context.{u}} (source : Fibrant.{u+1,u} A)
  {base : Map A B} (arrow : FamilyMap source.family.projection family.family.projection base)

theorem diagonal_natural :
    (diagonalFamily source rank).value.thenMap (action arrow rank).value =
      (action (action arrow rank) rank).value.thenMap (diagonalFamily family rank).value := by
  apply cotensor_value_ext family rank
  intro d point ticks
  change element family rank ((action arrow rank).value.apply ((diagonalFamily source rank).value.apply point)) ticks =
    element family rank ((diagonalFamily family rank).value.apply ((action (action arrow rank) rank).value.apply point)) ticks
  rw [action_element, diagonal_element, diagonal_element, action_element, action_element]

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors
