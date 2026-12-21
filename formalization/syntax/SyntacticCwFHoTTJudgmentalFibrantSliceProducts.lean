import SyntacticCwFHoTTJudgmentalRightProperness

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

variable {B : TelescopeContext} {A E R : Object B}

local infixr:70 " ≫ " => Arrow.thenMap

/-- Right properness inside the actual fibrant slice, for any chosen
    slice pullback square. Compare to the literal ambient displayed
    pullback before applying its right properness theorem. -/
theorem pullback_right_weak {f : Arrow A R} {p : Arrow E R} (weak : Weak f) (display : Display p)
    (square : Pullback (D := category B) f p) : Weak square.right := by
  let selected := pullback f p display
  have original : Weak selected.right :=
    Judgmental.pullbackWeakAlongDisplay weak (Classical.choice display) (ambientPullback f p display).square
  let comparison := comparePullbacks selected square
  have comparisonWeak : Weak comparison.forward := (marked_of_iso comparison.inverse).2
  have reads : comparison.forward ≫ square.right = selected.right := comparison.readsRight
  have composite : Weak (comparison.forward ≫ square.right) := by rw [reads]; exact original
  exact (weak_two_of_three comparison.forward.value square.right.value).2.1 comparisonWeak composite

/-- Whenever the first leg is displayed, the opposite leg of any
    actual slice pullback is a display by the pullback comparison. -/
theorem pullback_right_display {f : Arrow A R} {p : Arrow E R} (display : Display f)
    (square : Pullback (D := category B) f p) : Display square.right := by
  let selected := pullback p f display
  let comparison := comparePullbacks (swapPullback square) selected
  have chosen := Classical.choice (pullback_left_display p f display)
  have reads : Judgmental.comp comparison.forward.value selected.left.value = square.right.value :=
    congrArg Arrow.value comparison.readsLeft
  exact ⟨reads ▸ chosen.precomposeIso (forgetInverse comparison.inverse)⟩

namespace Product

variable (X Y : Object B)

noncomputable def square : Pullback (D := category B) (toTerminal X) (toTerminal Y) :=
  pullback (toTerminal X) (toTerminal Y) (toTerminal_display Y)

noncomputable abbrev object := (square X Y).apex
noncomputable abbrev fst := (square X Y).left
noncomputable abbrev snd := (square X Y).right

theorem fstDisplay : Display (fst X Y) := pullback_left_display _ _ (toTerminal_display Y)

theorem sndDisplay : Display (snd X Y) := pullback_right_display (toTerminal_display X) (square X Y)

variable {X Y} {S X' Y' X'' Y'' : Object B}

private theorem consistent (left : Arrow S X) (right : Arrow S Y) :
    left ≫ toTerminal X = right ≫ toTerminal Y :=
  (toTerminal_unique _).trans (toTerminal_unique _).symm

/-- Pair the two original arrows over the fixed base using its
    actual displayed pullback. -/
noncomputable def pair (left : Arrow S X) (right : Arrow S Y) : Arrow S (object X Y) :=
  (square X Y).lift left right (consistent left right)

@[simp] theorem pair_fst (left : Arrow S X) (right : Arrow S Y) : pair left right ≫ fst X Y = left :=
  (square X Y).lift_left _ _ _

@[simp] theorem pair_snd (left : Arrow S X) (right : Arrow S Y) : pair left right ≫ snd X Y = right :=
  (square X Y).lift_right _ _ _

theorem pair_unique (left : Arrow S X) (right : Arrow S Y) (map : Arrow S (object X Y))
    (atLeft : map ≫ fst X Y = left) (atRight : map ≫ snd X Y = right) : map = pair left right :=
  (square X Y).unique left right (consistent left right) map atLeft atRight

theorem hom_ext {first next : Arrow S (object X Y)} (left : first ≫ fst X Y = next ≫ fst X Y)
    (right : first ≫ snd X Y = next ≫ snd X Y) : first = next :=
  (pair_unique _ _ first left right).trans (pair_unique _ _ next rfl rfl).symm

@[simp] theorem pair_eta (arrow : Arrow S (object X Y)) : pair (arrow ≫ fst X Y) (arrow ≫ snd X Y) = arrow :=
  (pair_unique _ _ arrow rfl rfl).symm

noncomputable def map (f : Arrow X X') (g : Arrow Y Y') : Arrow (object X Y) (object X' Y') :=
  pair (fst X Y ≫ f) (snd X Y ≫ g)

@[simp] theorem map_fst (f : Arrow X X') (g : Arrow Y Y') : map f g ≫ fst X' Y' = fst X Y ≫ f :=
  pair_fst _ _

@[simp] theorem map_snd (f : Arrow X X') (g : Arrow Y Y') : map f g ≫ snd X' Y' = snd X Y ≫ g :=
  pair_snd _ _

private theorem through {U V W L : Object B} (a : Arrow U V) {b : Arrow V W} {c : Arrow W L}
    {d : Arrow V L} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

theorem pair_map (a : Arrow S X) (b : Arrow S Y) (f : Arrow X X') (g : Arrow Y Y') :
    pair a b ≫ map f g = pair (a ≫ f) (b ≫ g) := by
  apply hom_ext
  · exact (through (pair a b) (map_fst f g)).trans
      (((category B).assoc _ _ _).symm.trans ((congrArg (· ≫ f) (pair_fst a b)).trans (pair_fst _ _).symm))
  · exact (through (pair a b) (map_snd f g)).trans
      (((category B).assoc _ _ _).symm.trans ((congrArg (· ≫ g) (pair_snd a b)).trans (pair_snd _ _).symm))

theorem map_comp (f : Arrow X X') (g : Arrow Y Y') (a : Arrow X' X'') (b : Arrow Y' Y'') :
    map f g ≫ map a b = map (f ≫ a) (g ≫ b) :=
  (pair_map _ _ a b).trans
    ((congrArg (pair · _) ((category B).assoc _ _ _)).trans (congrArg (pair _) ((category B).assoc _ _ _)))

/-- An actual pullback for changing the first product coordinate. -/
noncomputable def leftCoordinate (f : Arrow X X') (Y : Object B) :
    Pullback (D := category B) f (fst X' Y) where
  apex := object X Y
  left := fst X Y
  right := map f (Arrow.identity Y)
  square := (map_fst _ _).symm
  lift left right _ := pair left (right ≫ snd X' Y)
  lift_left _ _ _ := pair_fst _ _
  lift_right left right agrees := by
    change pair left (right ≫ snd X' Y) ≫ map f (Arrow.identity Y) = right
    exact (pair_map left (right ≫ snd X' Y) f (Arrow.identity Y)).trans
      ((congrArg (fun a => pair a ((right ≫ snd X' Y) ≫ Arrow.identity Y)) agrees).trans
        ((congrArg (pair (right ≫ fst X' Y)) ((category B).then_id (right ≫ snd X' Y))).trans (pair_eta right)))
  unique left right _ arrow atLeft atRight := by
    apply pair_unique left (right ≫ snd X' Y) arrow atLeft
    have reads : map f (Arrow.identity Y) ≫ snd X' Y = snd X Y :=
      (map_snd _ _).trans ((category B).then_id _)
    exact ((through arrow reads).symm.trans (congrArg (· ≫ snd X' Y) atRight))

/-- The second coordinate uses the actual opposite display of the
    chosen slice product. -/
noncomputable def rightCoordinate (X : Object B) (g : Arrow Y Y') :
    Pullback (D := category B) g (snd X Y') where
  apex := object X Y
  left := snd X Y
  right := map (Arrow.identity X) g
  square := (map_snd _ _).symm
  lift left right _ := pair (right ≫ fst X Y') left
  lift_left _ _ _ := pair_snd _ _
  lift_right left right agrees := by
    change pair (right ≫ fst X Y') left ≫ map (Arrow.identity X) g = right
    exact (pair_map (right ≫ fst X Y') left (Arrow.identity X) g).trans
      ((congrArg (fun a => pair a (left ≫ g)) ((category B).then_id (right ≫ fst X Y'))).trans
        ((congrArg (pair (right ≫ fst X Y')) agrees).trans (pair_eta right)))
  unique left right _ arrow atLeft atRight := by
    apply pair_unique (right ≫ fst X Y') left arrow _ atLeft
    have reads : map (Arrow.identity X) g ≫ fst X Y' = fst X Y :=
      (map_fst _ _).trans ((category B).then_id _)
    exact ((through arrow reads).symm.trans (congrArg (· ≫ fst X Y') atRight))

theorem map_first_weak (f : Arrow X X') (Y : Object B) (weak : Weak f) :
    Weak (map f (Arrow.identity Y)) :=
  pullback_right_weak weak (fstDisplay X' Y) (leftCoordinate f Y)

theorem map_second_weak (X : Object B) (g : Arrow Y Y') (weak : Weak g) :
    Weak (map (Arrow.identity X) g) :=
  pullback_right_weak weak (sndDisplay X Y') (rightCoordinate X g)

/-- Change both endpoints of a joint displayed roof along the actual
    product of weak substitutions over the fixed base. -/
theorem map_weak (f : Arrow X X') (g : Arrow Y Y') (weakF : Weak f) (weakG : Weak g) :
    Weak (map f g) := by
  have composed : map f (Arrow.identity Y) ≫ map (Arrow.identity X') g = map f g :=
    (map_comp f (Arrow.identity Y) (Arrow.identity X') g).trans
      ((congrArg (map · _) ((category B).then_id f)).trans (congrArg (map f) ((category B).id_then g)))
  exact composed ▸ (weak_two_of_three _ _).1 (map_first_weak f Y weakF) (map_second_weak X' g weakG)

end Product
end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
