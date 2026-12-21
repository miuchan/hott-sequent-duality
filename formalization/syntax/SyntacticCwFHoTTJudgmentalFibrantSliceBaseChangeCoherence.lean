import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

local infixr:70 " ≫ " => Judgmental.comp

variable {B S T : TelescopeContext} (u : Judgmental.Arrow S B) (v : Judgmental.Arrow T S)

/-- The two chosen base changes pasted with their original legs. -/
noncomputable def pasted (X : Object B) :
    Pullback (D := Judgmental.category) (v ≫ u) X.projection :=
  swapPullback (pastePullbacks
    (swapPullback (selected u X).square) (swapPullback (selected v (object u X)).square))

/-- The original quotient comparison preserves both legs of the
    composed pullback. -/
noncomputable def compositeComparison (X : Object B) :
    PullbackComparison (pasted u v X) (selected (v ≫ u) X).square :=
  comparePullbacks (pasted u v X) (selected (v ≫ u) X).square

noncomputable def compositeForward (X : Object B) :
    Arrow (object v (object u X)) (object (v ≫ u) X) :=
  ⟨(compositeComparison u v X).forward, (compositeComparison u v X).readsLeft⟩

/-- The comparison of chosen base-change objects is an isomorphism
    over the original new base. -/
noncomputable def compositeInverse (X : Object B) :
    Inverse (E := category T) (compositeForward u v X) := by
  let chosen := compositeComparison u v X
  let forward := chosen.forward
  let backward := chosen.inverse.inv
  let leg := (selected (v ≫ u) X).square.left
  let prior := (pasted u v X).left
  have reads : backward ≫ prior = leg := by
    calc
      _ = backward ≫ forward ≫ leg := congrArg (Judgmental.comp backward) chosen.readsLeft.symm
      _ = (backward ≫ forward) ≫ leg := (Judgmental.category.assoc backward forward leg).symm
      _ = Judgmental.category.id _ ≫ leg := congrArg (fun f => f ≫ leg) chosen.inverse.inv_forward
      _ = _ := Judgmental.category.id_then leg
  exact ⟨⟨backward, reads⟩, Arrow.ext chosen.inverse.forward_inv, Arrow.ext chosen.inverse.inv_forward⟩

/-- The second original comparison leg reads through the two selected
    restrictions back to the old total context. -/
theorem compositeForward_right (X : Object B) :
    (compositeForward u v X).value ≫ (selected (v ≫ u) X).square.right =
      (selected v (object u X)).square.right ≫ (selected u X).square.right :=
  (compositeComparison u v X).readsRight

private theorem named_ext {A C D R : TelescopeContext} {f : Judgmental.Arrow A D} {g : Judgmental.Arrow C D}
    (p : Pullback (D := Judgmental.category) f g) {a b : Judgmental.Arrow R p.apex}
    (left : a ≫ p.left = b ≫ p.left) (right : a ≫ p.right = b ≫ p.right) : a = b := by
  have agrees : (b ≫ p.left) ≫ f = (b ≫ p.right) ≫ g :=
    (Judgmental.category.assoc b p.left f).trans
      ((congrArg (Judgmental.comp b) p.square).trans (Judgmental.category.assoc b p.right g).symm)
  exact (p.unique _ _ agrees a left right).trans (p.unique _ _ agrees b rfl rfl).symm

/-- The canonical comparison of successive and composite base
    changes commutes with each actual reindexed slice arrow. -/
theorem composite_natural {X Y : Object B} (f : Arrow X Y) :
    (map v (map u f)).thenMap (compositeForward u v Y) =
      (compositeForward u v X).thenMap (map (v ≫ u) f) := by
  let p := (selected (v ≫ u) Y).square
  let fst := (map v (map u f)).value
  let snd := (compositeForward u v Y).value
  let init := (compositeForward u v X).value
  let final := (map (v ≫ u) f).value
  let x := (selected v (object u X)).square.right
  let y := (selected v (object u Y)).square.right
  let l := (selected u X).square.right
  let r := (selected u Y).square.right
  let middle := (map u f).value
  apply Arrow.ext
  apply named_ext p
  · exact ((map v (map u f)).thenMap (compositeForward u v Y)).over.trans
      ((compositeForward u v X).thenMap (map (v ≫ u) f)).over.symm
  · have firstMap : fst ≫ y = x ≫ middle := map_right v (map u f)
    have nextMap : init ≫ (selected (v ≫ u) X).square.right = x ≫ l := compositeForward_right u v X
    have firstStep : fst ≫ y ≫ r = (fst ≫ y) ≫ r := (Judgmental.category.assoc fst y r).symm
    have firstCongr : (fst ≫ y) ≫ r = (x ≫ middle) ≫ r := congrArg (fun g => g ≫ r) firstMap
    have firstRead : (fst ≫ snd) ≫ p.right = x ≫ l ≫ f.value :=
      (Judgmental.category.assoc fst snd p.right).trans
        ((congrArg (Judgmental.comp fst) (compositeForward_right u v Y)).trans
          (firstStep.trans (firstCongr.trans ((Judgmental.category.assoc x middle r).trans
            (congrArg (Judgmental.comp x) (map_right u f))))))
    have nextStep : init ≫ (selected (v ≫ u) X).square.right ≫ f.value =
        (init ≫ (selected (v ≫ u) X).square.right) ≫ f.value :=
      (Judgmental.category.assoc init (selected (v ≫ u) X).square.right f.value).symm
    have nextCongr : (init ≫ (selected (v ≫ u) X).square.right) ≫ f.value = (x ≫ l) ≫ f.value :=
      congrArg (fun g => g ≫ f.value) nextMap
    have nextRead : (init ≫ final) ≫ p.right = x ≫ l ≫ f.value :=
      (Judgmental.category.assoc init final p.right).trans
        ((congrArg (Judgmental.comp init) (map_right (v ≫ u) f)).trans
          (nextStep.trans (nextCongr.trans (Judgmental.category.assoc x l f.value))))
    exact firstRead.trans nextRead.symm

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.BaseChange
