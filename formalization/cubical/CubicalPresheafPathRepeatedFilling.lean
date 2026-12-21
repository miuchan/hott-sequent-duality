import CubicalPresheafPathKan
import CubicalPresheafRepeatedFilling

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open SquareAxes (swapFresh)

universe u v w

namespace SquareAxes

private theorem filling_swap (d : Nat) :
    (swapFresh d).thenDo (Connection.diagonal (d+1)) =
      (Connection.diagonal d).lift.thenDo ((swapFresh (d+1)).thenDo (swapFresh d).lift) := by
  funext name
  exact Fin.cases rfl (fun name => Fin.cases rfl (fun _ => rfl) name) name

private theorem cap_swap (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (swapFresh d) = CubeSub.weaken := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

private theorem specialize_cap (sub : CubeSub ((d+1)+1) e) :
    ((exteriorMap (exteriorMap sub)).lift.thenDo (CubeSub.weaken : CubeSub e (e+1)).lift).thenDo
        (FibreAxes.specializePath (sub 1)) =
      (exteriorMap sub).thenDo CubeSub.weaken := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change (((sub old.succ.succ).subst CubeSub.weaken).subst (CubeSub.weaken : CubeSub e (e+1)).lift).subst
      (FibreAxes.specializePath (sub 1)) = (sub old.succ.succ).subst CubeSub.weaken
  rw [Dimension.subst_compose _ CubeSub.weaken, weaken_lift, ← Dimension.subst_compose,
    Dimension.subst_compose _ CubeSub.weaken, FibreAxes.weaken_specializePath, Dimension.subst_identity]

private theorem specialize_connect (position time : Dimension e) :
    (FibreAxes.specializePath position).thenDo (Connection.meetAt time) =
      (Connection.meetAt time).lift.thenDo (FibreAxes.specializePath position) := by
  funext name
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun _ => rfl) next) name
  · change (position.subst CubeSub.weaken).subst (Connection.meetAt time) = position.subst CubeSub.weaken
    rw [Dimension.subst_compose, Connection.weaken_meetAt]
  · change Dimension.meet (.literal 0 true) (time.subst CubeSub.weaken) =
      Dimension.meet (.literal 0 true)
        (((time.subst CubeSub.weaken).subst CubeSub.weaken).subst (FibreAxes.specializePath position))
    rw [Dimension.subst_compose, FibreAxes.weaken_specializePath, Dimension.subst_identity]

end SquareAxes

namespace PathLine

variable {base : Presheaf.{w}} {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  (data : PathLine base over) (box : Box data.displayed.projection d)

/-- Enlarging the box by the dependent path axis commutes with
    connection filling, after swapping the two exterior axes. -/
theorem compositionBox_fillingBox :
    (data.compositionBox box).fillingBox = (data.compositionBox box.fillingBox).pull (swapFresh d) := by
  apply Box.ext_components
  · change context.restrict (context.restrict (data.line box.parameter) (swapFresh d)) (Connection.diagonal (d+1)) =
      context.restrict (context.restrict (data.line (base.restrict box.parameter (Connection.diagonal d)))
        (swapFresh (d+1))) (swapFresh d).lift
    rw [← data.natural, context.compose, context.compose, context.compose, SquareAxes.filling_swap]
  · apply Extent.ext_holds
    intro e sub
    change (Extent.newest (d+1) false).holds sub ∨
      (((Extent.newest d false).holds (exteriorMap sub) ∨ (Extent.newest d true).holds (exteriorMap sub)) ∨
        box.extent.holds (exteriorMap (exteriorMap sub))) ↔
      (((Extent.newest (d+1) false).holds ((swapFresh d).thenDo sub) ∨
        (Extent.newest (d+1) true).holds ((swapFresh d).thenDo sub)) ∨
        ((Extent.newest d false).holds (exteriorMap ((swapFresh d).thenDo sub)) ∨
          box.extent.holds (exteriorMap (exteriorMap ((swapFresh d).thenDo sub)))))
    simp only [Extent.newest_holds]
    change (sub 0).neg.erase.holds [] = true ∨ (((sub 1).neg.erase.holds [] = true ∨
      (sub 1).erase.holds [] = true) ∨ box.extent.holds (exteriorMap (exteriorMap sub))) ↔
      ((sub 1).neg.erase.holds [] = true ∨ (sub 1).erase.holds [] = true) ∨
        ((sub 0).neg.erase.holds [] = true ∨ box.extent.holds (exteriorMap (exteriorMap sub)))
    exact or_left_comm
  · change family.restrict box.cap.2.value CubeSub.weaken =
      family.restrict (family.restrict box.cap.2.value (CubeSub.weaken : CubeSub d (d+1)).lift) (swapFresh d)
    rw [family.compose, SquareAxes.cap_swap]
  · intro e sub before after
    let prior := exteriorMap sub
    let swapped := (swapFresh d).thenDo sub
    let exterior := exteriorMap swapped
    let small := exteriorMap prior
    have onEndpoint (which : Bool) (onPath : (Extent.newest d which).holds prior) :
        (Extent.newest (d+1) which).holds swapped := by
      rw [Extent.newest_holds] at onPath ⊢
      exact onPath
    change (data.compositionBox box).fillingWall.value sub before =
      (data.compositionBox box.fillingBox).side.value swapped after
    rcases before with atZero | outer
    · have atFill : (Extent.newest d false).holds exterior := by
        rw [Extent.newest_holds] at atZero ⊢
        exact atZero
      have atGiven : (box.fillingBox.extent.pull CubeSub.weaken).holds swapped := .inl atFill
      rw [(data.compositionBox box).fillingWall_on_cap sub atZero,
        data.compositionBox_side_atGiven box.fillingBox swapped atGiven after]
      change family.restrict (family.restrict box.cap.2.value prior) CubeSub.weaken =
        family.restrict ((box.fillingWall.value exterior (.inl atFill)).2.value) (FibreAxes.specializePath (sub 1))
      rw [box.fillingWall_on_cap exterior atFill]
      change family.restrict (family.restrict box.cap.2.value prior) CubeSub.weaken =
        family.restrict (family.restrict (family.restrict box.cap.2.value small.lift)
          (CubeSub.weaken : CubeSub e (e+1)).lift) (FibreAxes.specializePath (sub 1))
      rw [family.compose (family.restrict box.cap.2.value small.lift), family.compose, family.compose]
      exact congrArg (family.restrict box.cap.2.value)
        ((SquareAxes.specialize_cap sub).symm.trans (cube_compose _ _ _))
    · rw [(data.compositionBox box).fillingWall_on_exterior sub outer]
      change family.restrict ((data.compositionBox box).side.value prior outer) (Connection.meetAt (sub 0)) = _
      have endpoint (which : Bool) (atPath : (Extent.newest d which).holds prior) :
          family.restrict ((data.compositionBox box).side.value prior outer) (Connection.meetAt (sub 0)) =
            (data.compositionBox box.fillingBox).side.value swapped after := by
        rw [data.compositionBox_side_atEndpoint box which prior atPath outer,
          data.compositionBox_side_atEndpoint box.fillingBox which swapped (onEndpoint which atPath) after]
        change family.restrict (family.restrict ((data.endpoint which).apply box.parameter) small.lift)
            (Connection.meetAt (sub 0)) =
          family.restrict ((data.endpoint which).apply (base.restrict box.parameter (Connection.diagonal d))) exterior.lift
        rw [← (data.endpoint which).natural, family.compose, family.compose, Connection.diagonal_at]
        rfl
      rcases outer with (zero | one) | atSide
      · exact endpoint false zero
      · exact endpoint true one
      · have atGiven : (box.fillingBox.extent.pull CubeSub.weaken).holds swapped := .inr atSide
        refine (congrArg (fun value => family.restrict value (Connection.meetAt (sub 0)))
          (data.compositionBox_side_atGiven box prior atSide (.inr atSide))).trans ?_
        refine Eq.trans ?_ (data.compositionBox_side_atGiven box.fillingBox swapped atGiven after).symm
        change family.restrict (family.restrict (box.side.value small atSide).2.value
            (FibreAxes.specializePath (sub 1))) (Connection.meetAt (sub 0)) =
          family.restrict ((box.fillingWall.value exterior (.inr atSide)).2.value) (FibreAxes.specializePath (sub 1))
        rw [box.fillingWall_on_exterior exterior atSide]
        change family.restrict (family.restrict (box.side.value small atSide).2.value
            (FibreAxes.specializePath (sub 1))) (Connection.meetAt (sub 0)) =
          family.restrict (family.restrict (box.side.value small atSide).2.value
            (Connection.meetAt (sub 0)).lift) (FibreAxes.specializePath (sub 1))
        rw [family.compose, family.compose, SquareAxes.specialize_connect]

/-- A second fill of an already expanded dependent J box is the
    pullback of the original expanded box along a connection, with
    the path axis retained. -/
theorem compositionBox_fillingBox_twice :
    (data.compositionBox box.fillingBox).fillingBox =
      (data.compositionBox box.fillingBox).pull ((Connection.diagonal d).lift.thenDo (swapFresh (d+1))) := by
  rw [data.compositionBox_fillingBox, box.fillingBox_twice, ← data.compositionBox_pull, Box.pull_compose]

end PathLine

end NatCubical.Glue.Sections
