import SyntacticCwFHoTTJudgmentalFibrantSliceProducts

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

variable {B : TelescopeContext}
local infixr:70 " ≫ " => Arrow.thenMap

variable (X Y : Object B)

abbrev WeakRoof := Cocycle (D := category B) (fun {_ _} f => Weak f) X Y
abbrev weakRoofs := Cocycle.category (D := category B) (fun {_ _} f => Weak f) X Y

variable {X Y}

/-- The roof's joint map is over the original fixed base, into the
    actual product in that slice. -/
noncomputable def joint (roof : WeakRoof X Y) : Arrow roof.apex (Product.object X Y) :=
  Product.pair roof.left roof.right

theorem joint_left (roof : WeakRoof X Y) : joint roof ≫ Product.fst X Y = roof.left :=
  Product.pair_fst _ _

theorem joint_right (roof : WeakRoof X Y) : joint roof ≫ Product.snd X Y = roof.right :=
  Product.pair_snd _ _

private theorem through {U V W L : Object B} (a : Arrow U V) {b : Arrow V W} {c : Arrow W L}
    {d : Arrow V L} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {U V W L : Object B} {a : Arrow U V} {b : Arrow V W} (c : Arrow W L)
    {d : Arrow U W} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  ((category B).assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

theorem joint_natural {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    move.value ≫ joint next = joint first := by
  apply Product.hom_ext
  · exact (through move.value (joint_left next)).trans (move.left.trans (joint_left first).symm)
  · exact (through move.value (joint_right next)).trans (move.right.trans (joint_right first).symm)

variable (X Y)

/-- The original weak roof, with a displayed joint substitution into
    the actual product over the held base. -/
noncomputable abbrev FunctionalRoof := {roof : WeakRoof X Y // Display (joint roof)}

noncomputable abbrev functionalRoofs : SortCategory where
  Obj := FunctionalRoof X Y
  Hom first next := (weakRoofs X Y).Hom first.val next.val
  id roof := (weakRoofs X Y).id roof.val
  thenDo f g := (weakRoofs X Y).thenDo f g
  id_then f := (weakRoofs X Y).id_then f
  then_id f := (weakRoofs X Y).then_id f
  assoc f g h := (weakRoofs X Y).assoc f g h

noncomputable def includeFunctional : Functor (functionalRoofs X Y) (weakRoofs X Y) where
  obj := Subtype.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y}

/-- Functional roofs have actual acyclic displays as their left legs. -/
theorem functionalMarked (roof : FunctionalRoof X Y) : Marked roof.val.left := by
  have displayed := (Classical.choice roof.property).compose (Classical.choice (Product.fstDisplay X Y))
  have reads := congrArg Arrow.value (joint_left roof.val)
  exact ⟨⟨reads ▸ displayed⟩, roof.val.cover⟩

theorem refinement_weak {first next : WeakRoof X Y} (move : (weakRoofs X Y).Hom first next) :
    Weak move.value := by
  have same : move.value ≫ next.left = first.left := move.left
  have weak : Weak (move.value ≫ next.left) := by rw [same]; exact first.cover
  exact (weak_two_of_three move.value.value next.left.value).2.2 next.cover weak

namespace FunctionalRoofPullback

variable {U V : Object B}

/-- The two actual weak endpoint substitutions over the same base. -/
structure Endpoints (X Y U V : Object B) where
  source : Arrow X U
  target : Arrow Y V
  sourceWeak : Weak source
  targetWeak : Weak target

variable (along : Endpoints X Y U V) (original : FunctionalRoof U V)

/-- The chosen displayed slice pullback of the full joint roof. -/
noncomputable def square : Pullback (D := category B)
    (Product.map along.source along.target) (joint original.val) :=
  pullback _ _ original.property

noncomputable def left : Arrow (square along original).apex X :=
  (square along original).left ≫ Product.fst X Y

noncomputable def right : Arrow (square along original).apex Y :=
  (square along original).left ≫ Product.snd X Y

theorem left_read :
    (square along original).right ≫ original.val.left = left along original ≫ along.source := by
  let p := square along original
  calc
    _ = (p.right ≫ joint original.val) ≫ Product.fst U V :=
      (through p.right (joint_left original.val)).symm
    _ = (p.left ≫ Product.map along.source along.target) ≫ Product.fst U V :=
      congrArg (· ≫ Product.fst U V) p.square.symm
    _ = p.left ≫ Product.fst X Y ≫ along.source := through p.left (Product.map_fst _ _)
    _ = left along original ≫ along.source := ((category B).assoc p.left (Product.fst X Y) along.source).symm

theorem right_read :
    (square along original).right ≫ original.val.right = right along original ≫ along.target := by
  let p := square along original
  calc
    _ = (p.right ≫ joint original.val) ≫ Product.snd U V :=
      (through p.right (joint_right original.val)).symm
    _ = (p.left ≫ Product.map along.source along.target) ≫ Product.snd U V :=
      congrArg (· ≫ Product.snd U V) p.square.symm
    _ = p.left ≫ Product.snd X Y ≫ along.target := through p.left (Product.map_snd _ _)
    _ = right along original ≫ along.target := ((category B).assoc p.left (Product.snd X Y) along.target).symm

theorem comparisonWeak : Weak (square along original).right :=
  pullback_right_weak (Product.map_weak _ _ along.sourceWeak along.targetWeak) original.property (square along original)

theorem leftWeak : Weak (left along original) := by
  have total : Weak (left along original ≫ along.source) := by
    rw [← left_read]
    exact (weak_two_of_three _ _).1 (comparisonWeak along original) original.val.cover
  exact (weak_two_of_three (left along original).value along.source.value).2.2 along.sourceWeak total

noncomputable def weakRoof : WeakRoof X Y :=
  ⟨(square along original).apex, left along original, right along original, leftWeak along original⟩

theorem joint_read : joint (weakRoof along original) = (square along original).left :=
  Product.hom_ext (joint_left (weakRoof along original)) (joint_right (weakRoof along original))

/-- Cartesian transport preserves the full functional roof rather
    than only a weak left leg. -/
noncomputable def roof : FunctionalRoof X Y := by
  have displayed := pullback_left_display (Product.map along.source along.target) (joint original.val) original.property
  have reads := joint_read along original
  exact ⟨weakRoof along original, by rw [reads]; exact displayed⟩

section Universal

variable {A E : Object B} (sourceRoof : WeakRoof A E)
  (front : Arrow A X) (back : Arrow E Y) (move : Arrow sourceRoof.apex original.val.apex)

private noncomputable def paired : Arrow sourceRoof.apex (Product.object X Y) :=
  Product.pair (sourceRoof.left ≫ front) (sourceRoof.right ≫ back)

private theorem agrees (first : move ≫ original.val.left = sourceRoof.left ≫ front ≫ along.source)
    (next : move ≫ original.val.right = sourceRoof.right ≫ back ≫ along.target) :
    paired sourceRoof front back ≫ Product.map along.source along.target = move ≫ joint original.val := by
  apply Product.hom_ext
  · exact (through (paired sourceRoof front back) (Product.map_fst _ _)).trans
      ((fromPrefix along.source (Product.pair_fst _ _)).trans
        (((category B).assoc _ _ _).trans (first.symm.trans (through move (joint_left original.val)).symm)))
  · exact (through (paired sourceRoof front back) (Product.map_snd _ _)).trans
      ((fromPrefix along.target (Product.pair_snd _ _)).trans
        (((category B).assoc _ _ _).trans (next.symm.trans (through move (joint_right original.val)).symm)))

/-- The chosen comparison keeps the exact three legs of the original
    arbitrary sliced roof, including nonfunctional source roofs. -/
noncomputable def lift (first : move ≫ original.val.left = sourceRoof.left ≫ front ≫ along.source)
    (next : move ≫ original.val.right = sourceRoof.right ≫ back ≫ along.target) :
    Arrow sourceRoof.apex (roof along original).val.apex :=
  (square along original).lift (paired sourceRoof front back) move
    (agrees along original sourceRoof front back move first next)

variable (first : move ≫ original.val.left = sourceRoof.left ≫ front ≫ along.source)
  (next : move ≫ original.val.right = sourceRoof.right ≫ back ≫ along.target)

theorem lift_joint : lift along original sourceRoof front back move first next ≫ (square along original).left =
    paired sourceRoof front back :=
  (square along original).lift_left _ _ _

theorem lift_left : lift along original sourceRoof front back move first next ≫ left along original = sourceRoof.left ≫ front :=
  (fromPrefix (Product.fst X Y) (lift_joint along original sourceRoof front back move first next)).trans
    (Product.pair_fst _ _)

theorem lift_right : lift along original sourceRoof front back move first next ≫ right along original = sourceRoof.right ≫ back :=
  (fromPrefix (Product.snd X Y) (lift_joint along original sourceRoof front back move first next)).trans
    (Product.pair_snd _ _)

theorem lift_middle : lift along original sourceRoof front back move first next ≫ (square along original).right = move :=
  (square along original).lift_right _ _ _

theorem lift_unique (other : Arrow sourceRoof.apex (roof along original).val.apex)
    (leftRead : other ≫ left along original = sourceRoof.left ≫ front)
    (rightRead : other ≫ right along original = sourceRoof.right ≫ back)
    (middleRead : other ≫ (square along original).right = move) :
    other = lift along original sourceRoof front back move first next := by
  apply (square along original).unique _ _ _ other _ middleRead
  apply Product.hom_ext
  · exact ((category B).assoc _ _ _).trans (leftRead.trans (Product.pair_fst _ _).symm)
  · exact ((category B).assoc _ _ _).trans (rightRead.trans (Product.pair_snd _ _).symm)

end Universal

end FunctionalRoofPullback
end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
