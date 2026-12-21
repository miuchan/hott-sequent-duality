import SyntacticCwFHoTTJudgmentalWeakRoofReplacement
import SyntacticCwFHoTTJudgmentalRightProperness

namespace SyntacticCwF.HoTTComprehension.Judgmental.ProductBaseChange

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

local infixr:70 " ≫ " => comp

noncomputable abbrev object (X Y : TelescopeContext) : TelescopeContext := (WeakRoofReplacement.product X Y).square.apex

noncomputable abbrev fst (X Y : TelescopeContext) : Arrow (object X Y) X := (WeakRoofReplacement.product X Y).square.left

noncomputable abbrev snd (X Y : TelescopeContext) : Arrow (object X Y) Y := (WeakRoofReplacement.product X Y).square.right

variable {R X Y X' Y' X'' Y'' : TelescopeContext}

private theorem terminal_agrees (left : Arrow R X) (right : Arrow R Y) :
    left ≫ classOf (forgetAll X) = right ≫ classOf (forgetAll Y) :=
  (forget_unique _).trans (forget_unique _).symm

/-- Pair the two original substitutions in the existing terminal pullback. -/
noncomputable def pair (left : Arrow R X) (right : Arrow R Y) : Arrow R (object X Y) :=
  (WeakRoofReplacement.product X Y).square.lift left right (terminal_agrees left right)

@[simp] theorem pair_fst (left : Arrow R X) (right : Arrow R Y) : pair left right ≫ fst X Y = left :=
  (WeakRoofReplacement.product X Y).square.lift_left _ _ _

@[simp] theorem pair_snd (left : Arrow R X) (right : Arrow R Y) : pair left right ≫ snd X Y = right :=
  (WeakRoofReplacement.product X Y).square.lift_right _ _ _

theorem pair_unique (left : Arrow R X) (right : Arrow R Y) (arrow : Arrow R (object X Y))
    (readsLeft : arrow ≫ fst X Y = left) (readsRight : arrow ≫ snd X Y = right) : arrow = pair left right :=
  (WeakRoofReplacement.product X Y).square.unique _ _ _ arrow readsLeft readsRight

theorem hom_ext {first next : Arrow R (object X Y)} (left : first ≫ fst X Y = next ≫ fst X Y)
    (right : first ≫ snd X Y = next ≫ snd X Y) : first = next :=
  (pair_unique _ _ first left right).trans (pair_unique _ _ next rfl rfl).symm

@[simp] theorem pair_eta (arrow : Arrow R (object X Y)) : pair (arrow ≫ fst X Y) (arrow ≫ snd X Y) = arrow :=
  (pair_unique _ _ arrow rfl rfl).symm

/-- The map of products uses the original two substitutions componentwise. -/
noncomputable def map (left : Arrow X X') (right : Arrow Y Y') : Arrow (object X Y) (object X' Y') :=
  pair (fst X Y ≫ left) (snd X Y ≫ right)

@[simp] theorem map_fst (left : Arrow X X') (right : Arrow Y Y') : map left right ≫ fst X' Y' = fst X Y ≫ left :=
  pair_fst _ _

@[simp] theorem map_snd (left : Arrow X X') (right : Arrow Y Y') : map left right ≫ snd X' Y' = snd X Y ≫ right :=
  pair_snd _ _

@[simp] theorem map_id (X Y : TelescopeContext) : map (category.id X) (category.id Y) = category.id (object X Y) := by
  apply hom_ext
  · exact (map_fst _ _).trans ((category.then_id _).trans (category.id_then _).symm)
  · exact (map_snd _ _).trans ((category.then_id _).trans (category.id_then _).symm)

theorem pair_map (left : Arrow R X) (right : Arrow R Y) (f : Arrow X X') (g : Arrow Y Y') :
    pair left right ≫ map f g = pair (left ≫ f) (right ≫ g) := by
  apply hom_ext
  · calc
      _ = pair left right ≫ (map f g ≫ fst X' Y') := category.assoc _ _ _
      _ = pair left right ≫ fst X Y ≫ f := congrArg (comp (pair left right)) (map_fst f g)
      _ = (pair left right ≫ fst X Y) ≫ f := (category.assoc _ _ _).symm
      _ = left ≫ f := congrArg (fun arrow => arrow ≫ f) (pair_fst left right)
      _ = _ := (pair_fst _ _).symm
  · calc
      _ = pair left right ≫ (map f g ≫ snd X' Y') := category.assoc _ _ _
      _ = pair left right ≫ snd X Y ≫ g := congrArg (comp (pair left right)) (map_snd f g)
      _ = (pair left right ≫ snd X Y) ≫ g := (category.assoc _ _ _).symm
      _ = right ≫ g := congrArg (fun arrow => arrow ≫ g) (pair_snd left right)
      _ = _ := (pair_snd _ _).symm

theorem map_comp (f : Arrow X X') (g : Arrow Y Y') (f' : Arrow X' X'') (g' : Arrow Y' Y'') :
    map f g ≫ map f' g' = map (f ≫ f') (g ≫ g') := by
  calc
    _ = pair ((fst X Y ≫ f) ≫ f') ((snd X Y ≫ g) ≫ g') := pair_map _ _ f' g'
    _ = pair (fst X Y ≫ f ≫ f') ((snd X Y ≫ g) ≫ g') := congrArg (fun arrow => pair arrow _) (category.assoc _ _ _)
    _ = _ := congrArg (pair (fst X Y ≫ f ≫ f')) (category.assoc _ _ _)

noncomputable def fstDisplay (X Y : TelescopeContext) : PresentedDisplay (fst X Y) :=
  (WeakRoofReplacement.product X Y).display

noncomputable def sndDisplay (X Y : TelescopeContext) : PresentedDisplay (snd X Y) :=
  Pullback.rightDisplay (WeakRoofReplacement.product X Y).square (terminalDisplay (classOf (forgetAll X)))

/-- Changing the first coordinate is the actual pullback of the first product projection. -/
noncomputable def leftCoordinate (f : Arrow X X') (Y : TelescopeContext) :
    Pullback (D := category) f (fst X' Y) where
  apex := object X Y
  left := fst X Y
  right := map f (category.id Y)
  square := (map_fst f (category.id Y)).symm
  lift left right _ := pair left (right ≫ snd X' Y)
  lift_left _ _ _ := pair_fst _ _
  lift_right left right agrees := by
    calc
      _ = pair (left ≫ f) ((right ≫ snd X' Y) ≫ category.id Y) := pair_map _ _ _ _
      _ = pair (right ≫ fst X' Y) ((right ≫ snd X' Y) ≫ category.id Y) := congrArg (fun arrow => pair arrow _) agrees
      _ = pair (right ≫ fst X' Y) (right ≫ snd X' Y) := congrArg (pair (right ≫ fst X' Y)) (category.then_id _)
      _ = _ := pair_eta right
  unique left right _ arrow atLeft atRight := by
    apply pair_unique left (right ≫ snd X' Y) arrow atLeft
    have reads : map f (category.id Y) ≫ snd X' Y = snd X Y := (map_snd _ _).trans (category.then_id _)
    exact (congrArg (comp arrow) reads.symm).trans
      ((category.assoc _ _ _).symm.trans (congrArg (fun map => map ≫ snd X' Y) atRight))

/-- Changing the second coordinate is the actual pullback of the second product projection. -/
noncomputable def rightCoordinate (X : TelescopeContext) (g : Arrow Y Y') :
    Pullback (D := category) g (snd X Y') where
  apex := object X Y
  left := snd X Y
  right := map (category.id X) g
  square := (map_snd (category.id X) g).symm
  lift left right _ := pair (right ≫ fst X Y') left
  lift_left _ _ _ := pair_snd _ _
  lift_right left right agrees := by
    calc
      _ = pair ((right ≫ fst X Y') ≫ category.id X) (left ≫ g) := pair_map _ _ _ _
      _ = pair (right ≫ fst X Y') (left ≫ g) := congrArg (fun arrow => pair arrow (left ≫ g)) (category.then_id _)
      _ = pair (right ≫ fst X Y') (right ≫ snd X Y') := congrArg (pair (right ≫ fst X Y')) agrees
      _ = _ := pair_eta right
  unique left right _ arrow atLeft atRight := by
    apply pair_unique (right ≫ fst X Y') left arrow _ atLeft
    have reads : map (category.id X) g ≫ fst X Y' = fst X Y := (map_fst _ _).trans (category.then_id _)
    exact (congrArg (comp arrow) reads.symm).trans
      ((category.assoc _ _ _).symm.trans (congrArg (fun map => map ≫ fst X Y') atRight))

/-- Right properness applied to the actual first-coordinate square. -/
theorem map_first_weak (f : Arrow X X') (Y : TelescopeContext) (weak : Weak f) :
    Weak (map f (category.id Y)) := pullbackWeakAlongDisplay weak (fstDisplay X' Y) (leftCoordinate f Y)

/-- Right properness applied to the actual second-coordinate square. -/
theorem map_second_weak (X : TelescopeContext) (g : Arrow Y Y') (weak : Weak g) :
    Weak (map (category.id X) g) := pullbackWeakAlongDisplay weak (sndDisplay X Y') (rightCoordinate X g)

/-- A product of two original weak substitutions is weak. -/
theorem map_weak (f : Arrow X X') (g : Arrow Y Y') (weakF : Weak f) (weakG : Weak g) : Weak (map f g) := by
  have composed : map f (category.id Y) ≫ map (category.id X') g = map f g :=
    (map_comp f (category.id Y) (category.id X') g).trans
      ((congrArg (fun first => map first (category.id Y ≫ g)) (category.then_id f)).trans
        (congrArg (map f) (category.id_then g)))
  exact composed ▸ (weak_two_of_three _ _).1 (map_first_weak f Y weakF) (map_second_weak X' g weakG)

end SyntacticCwF.HoTTComprehension.Judgmental.ProductBaseChange
