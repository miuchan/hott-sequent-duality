import SyntacticCwFHoTTJudgmentalProductBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalRoofPullback

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open WeakRoofReplacement (WeakRoof FunctionalRoof joint_left joint_right)
open ProductBaseChange (fst snd pair pair_fst pair_snd hom_ext)

private abbrev D := Judgmental.category
local infixr:70 " ≫ " => Judgmental.comp

private noncomputable abbrev roofJoint {X Y : TelescopeContext} (roof : WeakRoof X Y) :=
  WeakRoofReplacement.joint roof

variable {X Y U V : TelescopeContext}

/-- The literal two weak endpoint maps of a roof ladder. -/
structure Endpoints (X Y U V : TelescopeContext) where
  source : Arrow X U
  target : Arrow Y V
  sourceWeak : Weak source
  targetWeak : Weak target

variable (along : Endpoints X Y U V) (original : FunctionalRoof U V)

private theorem through {A B C E : TelescopeContext} (a : Arrow A B) {b : Arrow B C} {c : Arrow C E}
    {d : Arrow B E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (D.assoc a b c).trans (congrArg (comp a) reads)

private theorem fromPrefix {A B C E : TelescopeContext} {a : Arrow A B} {b : Arrow B C} (c : Arrow C E)
    {d : Arrow A C} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (D.assoc a b c).symm.trans (congrArg (fun f => f ≫ c) reads)

/-- The joint display is pulled back along the map of actual products. -/
noncomputable def selected :
    DisplayedPullback (ProductBaseChange.map along.source along.target) (roofJoint original.val) :=
  (Classical.choice original.property).pullback (ProductBaseChange.map along.source along.target)

noncomputable abbrev square := (selected along original).square

noncomputable def left : Arrow (square along original).apex X :=
  (square along original).left ≫ fst X Y

noncomputable def right : Arrow (square along original).apex Y :=
  (square along original).left ≫ snd X Y

theorem left_read :
    (square along original).right ≫ original.val.left = left along original ≫ along.source := by
  let p := square along original
  calc
    _ = p.right ≫ roofJoint original.val ≫ fst U V := congrArg (comp p.right) (joint_left original.val).symm
    _ = (p.right ≫ roofJoint original.val) ≫ fst U V := (D.assoc _ _ _).symm
    _ = (p.left ≫ ProductBaseChange.map along.source along.target) ≫ fst U V :=
      congrArg (fun f => f ≫ fst U V) p.square.symm
    _ = p.left ≫ fst X Y ≫ along.source := through p.left (ProductBaseChange.map_fst along.source along.target)
    _ = _ := (D.assoc p.left (fst X Y) along.source).symm

theorem right_read :
    (square along original).right ≫ original.val.right = right along original ≫ along.target := by
  let p := square along original
  calc
    _ = p.right ≫ roofJoint original.val ≫ snd U V := congrArg (comp p.right) (joint_right original.val).symm
    _ = (p.right ≫ roofJoint original.val) ≫ snd U V := (D.assoc _ _ _).symm
    _ = (p.left ≫ ProductBaseChange.map along.source along.target) ≫ snd U V :=
      congrArg (fun f => f ≫ snd U V) p.square.symm
    _ = p.left ≫ snd X Y ≫ along.target := through p.left (ProductBaseChange.map_snd along.source along.target)
    _ = _ := (D.assoc p.left (snd X Y) along.target).symm

theorem comparisonWeak : Weak (square along original).right :=
  pullbackWeakAlongDisplay
    (ProductBaseChange.map_weak along.source along.target along.sourceWeak along.targetWeak)
    (Classical.choice original.property) (square along original)

theorem leftWeak : Weak (left along original) := by
  have total : Weak (left along original ≫ along.source) :=
    left_read along original ▸ (weak_two_of_three (square along original).right original.val.left).1
      (comparisonWeak along original) original.val.cover
  exact (weak_two_of_three (left along original) along.source).2.2 along.sourceWeak total

noncomputable def weakRoof : WeakRoof X Y :=
  ⟨(square along original).apex, left along original, right along original, leftWeak along original⟩

theorem joint_read : roofJoint (weakRoof along original) = (square along original).left :=
  hom_ext (joint_left (weakRoof along original)) (joint_right (weakRoof along original))

/-- The pulled back roof remains functional, with its original
    display after reindexing to the new endpoints. -/
noncomputable def roof : FunctionalRoof X Y := by
  have reads : (square along original).left = WeakRoofReplacement.joint (weakRoof along original) :=
    (joint_read along original).symm
  exact ⟨weakRoof along original, ⟨reads ▸ (selected along original).display⟩⟩

section Universal

variable {A B : TelescopeContext} (source : WeakRoof A B)
  (front : Arrow A X) (back : Arrow B Y) (move : Arrow source.apex original.val.apex)

private noncomputable def pairedSource : Arrow source.apex (ProductBaseChange.object X Y) :=
  ProductBaseChange.pair (source.left ≫ front) (source.right ≫ back)

private theorem agrees (first : move ≫ original.val.left = source.left ≫ front ≫ along.source)
    (next : move ≫ original.val.right = source.right ≫ back ≫ along.target) :
    pairedSource source front back ≫ ProductBaseChange.map along.source along.target = move ≫ roofJoint original.val := by
  apply hom_ext
  · calc
      _ = (pairedSource source front back ≫ fst X Y) ≫ along.source :=
        (through (pairedSource source front back) (ProductBaseChange.map_fst along.source along.target)).trans
          (D.assoc _ _ _).symm
      _ = (source.left ≫ front) ≫ along.source :=
        congrArg (fun leg => leg ≫ along.source) (pair_fst (source.left ≫ front) (source.right ≫ back))
      _ = source.left ≫ front ≫ along.source := D.assoc _ _ _
      _ = move ≫ original.val.left := first.symm
      _ = _ := (through move (joint_left original.val)).symm
  · calc
      _ = (pairedSource source front back ≫ snd X Y) ≫ along.target :=
        (through (pairedSource source front back) (ProductBaseChange.map_snd along.source along.target)).trans
          (D.assoc _ _ _).symm
      _ = (source.right ≫ back) ≫ along.target :=
        congrArg (fun leg => leg ≫ along.target) (pair_snd (source.left ≫ front) (source.right ≫ back))
      _ = source.right ≫ back ≫ along.target := D.assoc _ _ _
      _ = move ≫ original.val.right := next.symm
      _ = _ := (through move (joint_right original.val)).symm

/-- The cartesian property holds for an arbitrary source roof, including
    roofs whose joint map is not displayed. All three original leg
    equations are retained in the unique lift. -/
theorem cartesian (first : move ≫ original.val.left = source.left ≫ front ≫ along.source)
    (next : move ≫ original.val.right = source.right ≫ back ≫ along.target) :
    ∃ found : Arrow source.apex (roof along original).val.apex,
      found ≫ left along original = source.left ≫ front ∧
      found ≫ right along original = source.right ≫ back ∧
      found ≫ (square along original).right = move ∧
      ∀ other : Arrow source.apex (roof along original).val.apex,
        other ≫ left along original = source.left ≫ front →
        other ≫ right along original = source.right ≫ back →
        other ≫ (square along original).right = move → other = found := by
  let p := square along original
  let pairMap := pairedSource source front back
  have fits := agrees along original source front back move first next
  let found := p.lift pairMap move fits
  have read := p.lift_left pairMap move fits
  refine ⟨found, (fromPrefix (fst X Y) read).trans (pair_fst _ _), (fromPrefix (snd X Y) read).trans (pair_snd _ _),
    p.lift_right pairMap move fits, ?_⟩
  intro other readsLeft readsRight readsMiddle
  apply p.unique pairMap move fits other _ readsMiddle
  apply hom_ext
  · exact (D.assoc other p.left (fst X Y)).trans (readsLeft.trans (pair_fst _ _).symm)
  · exact (D.assoc other p.left (snd X Y)).trans (readsRight.trans (pair_snd _ _).symm)

end Universal
end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalRoofPullback
