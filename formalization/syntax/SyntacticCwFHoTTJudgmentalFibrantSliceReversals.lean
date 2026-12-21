import SyntacticCwFHoTTJudgmentalFibrantSliceFunctionalCofinality
import SyntacticCwFHoTTJudgmentalHammockRoofWords
import SyntacticCwFHammockReversalData

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open SyntacticCwF.Hammock
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction)

variable {B : TelescopeContext}
local infixr:70 " ≫ " => Arrow.thenMap

/-- Functionality requires the original joint arrow into the actual
    product over the fixed base to be a display. -/
noncomputable def reversalGood {A X Y : Object B} (cover : Arrow A X) (exit : Arrow A Y) : Prop :=
  Display (Product.pair cover exit)

namespace ReversalGeometry

private abbrev M (B : TelescopeContext) := HammockRoofWords.sliceMarking B

abbrev WeakArrow (B : TelescopeContext) := Reversals.WeakArrow (M B)

noncomputable abbrev Reversal (arrow : WeakArrow B) :=
  Reversals.Reversal (fun {_ _} f => Marked f) (fun {_ _ _} a b => reversalGood a b) arrow

private noncomputable abbrev Fibre (arrow : WeakArrow B) :=
  Reversals.fibre (fun {_ _} f => Marked f) (fun {_ _ _} a b => reversalGood a b) arrow

private def seed (arrow : WeakArrow B) : WeakRoof arrow.target arrow.source :=
  ⟨arrow.source, arrow.value, Arrow.identity arrow.source, arrow.weak⟩

/-- Read both original legs of a functional reversal in the slice. -/
noncomputable def readRoof {arrow : WeakArrow B} (reversal : Reversal arrow) :
    FunctionalRoof arrow.target arrow.source :=
  ⟨⟨reversal.apex, reversal.cover, reversal.exit, reversal.coverIn.2⟩, reversal.functional⟩

private noncomputable def toComma (arrow : WeakArrow B) :
    Functor (Fibre arrow) (FunctionalReplacement.FunctionalComma.comma (seed arrow)) where
  obj reversal := ⟨readRoof reversal, ⟨reversal.unit, reversal.coverRead, reversal.exitRead⟩⟩
  map move := ⟨⟨move.apex, move.cover, move.exit⟩,
    Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f) move.unit⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def fromComma (arrow : WeakArrow B) :
    Functor (FunctionalReplacement.FunctionalComma.comma (seed arrow)) (Fibre arrow) where
  obj point :=
    ⟨point.model.val.apex, point.model.val.left, functionalMarked point.model, point.model.val.right,
      point.model.property, point.route.value, refinement_weak point.route, point.route.left, point.route.right⟩
  map move := ⟨move.val.value, move.val.left, move.val.right,
    congrArg (fun f => f.value) move.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem to_from (arrow : WeakArrow B) :
    (toComma arrow).comp (fromComma arrow) = Nerve.identity (Fibre arrow) := rfl

/-- The strict fibre over any actual weak arrow contracts by the
    chosen original functional replacement and exact unit triangles. -/
noncomputable def fibreContraction (arrow : WeakArrow B) : Contraction (Fibre arrow) :=
  (FunctionalReplacement.FunctionalComma.contraction (seed arrow)).retractAlong
    (toComma arrow) (fromComma arrow) (to_from arrow ▸ .refl (Nerve.identity (Fibre arrow)))

private theorem through {A C D E : Object B} (a : Arrow A C) {b : Arrow C D} {c : Arrow D E}
    {d : Arrow C E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {A C D E : Object B} {a : Arrow A C} {b : Arrow C D} (c : Arrow D E)
    {d : Arrow A D} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  ((category B).assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

private theorem pullback_ext {A C D E : Object B} {a : Arrow A D} {b : Arrow C D}
    (p : Pullback (D := category B) a b) {first next : Arrow E p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) :
    first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans ((category B).assoc _ _ _).symm
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

section Cartesian

open FunctionalRoofPullback (Endpoints)

variable {a b : WeakArrow B} (base : Reversals.WeakArrow.Square a b) (target : Reversal b)

private def along : Endpoints a.target a.source b.target b.source :=
  ⟨base.target, base.source, base.targetWeak, base.sourceWeak⟩

private noncomputable abbrev selected :=
  FunctionalRoofPullback.square (along base) (readRoof target)

private noncomputable abbrev reindexed :=
  FunctionalRoofPullback.roof (along base) (readRoof target)

private noncomputable def graphPair (a : WeakArrow B) : Arrow a.source (Product.object a.target a.source) :=
  Product.pair a.value (Arrow.identity a.source)

private theorem unitFits : graphPair a ≫ Product.map base.target base.source =
    (base.source ≫ target.unit) ≫ joint (readRoof target).val := by
  apply Product.hom_ext
  · exact (through (graphPair a) (Product.map_fst _ _)).trans
      ((fromPrefix base.target (Product.pair_fst _ _)).trans
        (base.commutes.trans ((congrArg (base.source ≫ ·) target.coverRead.symm).trans
          (((category B).assoc _ _ _).symm.trans (through (base.source ≫ target.unit) (joint_left _)).symm))))
  · exact (through (graphPair a) (Product.map_snd _ _)).trans
      ((fromPrefix base.source (Product.pair_snd _ _)).trans
        (((category B).id_then _).trans (((category B).then_id _).symm.trans
          ((congrArg (base.source ≫ ·) target.exitRead.symm).trans
            (((category B).assoc _ _ _).symm.trans (through (base.source ≫ target.unit) (joint_right _)).symm)))))

private noncomputable def upperUnit : Arrow a.source (selected base target).apex :=
  (selected base target).lift (graphPair a) (base.source ≫ target.unit) (unitFits base target)

private theorem unit_joint : upperUnit base target ≫ (selected base target).left = graphPair a :=
  (selected base target).lift_left _ _ _

private theorem unit_comparison : upperUnit base target ≫ (selected base target).right = base.source ≫ target.unit :=
  (selected base target).lift_right _ _ _

private theorem unit_weak : Weak (upperUnit base target) := by
  have right := FunctionalRoofPullback.comparisonWeak (along base) (readRoof target)
  have both : Weak (upperUnit base target ≫ (selected base target).right) := by
    rw [unit_comparison]
    exact (weak_two_of_three _ _).1 base.sourceWeak target.unitWeak
  exact (weak_two_of_three (upperUnit base target).value (selected base target).right.value).2.2 right both

/-- Pull back the actual functional joint display and lift the original
    reversal unit through the chosen common square. -/
noncomputable def pullReversal : Reversal a where
  apex := (reindexed base target).val.apex
  cover := (reindexed base target).val.left
  coverIn := functionalMarked (reindexed base target)
  exit := (reindexed base target).val.right
  functional := (reindexed base target).property
  unit := upperUnit base target
  unitWeak := unit_weak base target
  coverRead := (fromPrefix (Product.fst a.target a.source) (unit_joint base target)).trans (Product.pair_fst _ _)
  exitRead := (fromPrefix (Product.snd a.target a.source) (unit_joint base target)).trans (Product.pair_snd _ _)

section Lifting

variable {source : Reversal a} (h : Arrow source.apex target.apex)
  (coverRead : h ≫ target.cover = source.cover ≫ base.target)
  (exitRead : h ≫ target.exit = source.exit ≫ base.source)
  (unitRead : source.unit ≫ h = base.source ≫ target.unit)

include coverRead in
private theorem extendCover : h ≫ (readRoof target).val.left =
    (readRoof source).val.left ≫ Arrow.identity a.target ≫ (along base).source :=
  coverRead.trans (congrArg (source.cover ≫ ·) ((category B).id_then _).symm)

include exitRead in
private theorem extendExit : h ≫ (readRoof target).val.right =
    (readRoof source).val.right ≫ Arrow.identity a.source ≫ (along base).target :=
  exitRead.trans (congrArg (source.exit ≫ ·) ((category B).id_then _).symm)

include coverRead exitRead

private noncomputable def liftedApex : Arrow source.apex (pullReversal base target).apex :=
  FunctionalRoofPullback.lift (along base) (readRoof target) (readRoof source).val
    (Arrow.identity a.target) (Arrow.identity a.source) h (extendCover base target h coverRead) (extendExit base target h exitRead)

private theorem liftCover : liftedApex base target h coverRead exitRead ≫ (pullReversal base target).cover = source.cover :=
  (FunctionalRoofPullback.lift_left (along base) (readRoof target) (readRoof source).val
    (Arrow.identity a.target) (Arrow.identity a.source) h (extendCover base target h coverRead)
    (extendExit base target h exitRead)).trans ((category B).then_id _)

private theorem liftExit : liftedApex base target h coverRead exitRead ≫ (pullReversal base target).exit = source.exit :=
  (FunctionalRoofPullback.lift_right (along base) (readRoof target) (readRoof source).val
    (Arrow.identity a.target) (Arrow.identity a.source) h (extendCover base target h coverRead)
    (extendExit base target h exitRead)).trans ((category B).then_id _)

private theorem liftComparison : liftedApex base target h coverRead exitRead ≫ (selected base target).right = h :=
  FunctionalRoofPullback.lift_middle (along base) (readRoof target) (readRoof source).val
    (Arrow.identity a.target) (Arrow.identity a.source) h (extendCover base target h coverRead)
    (extendExit base target h exitRead)

include unitRead in
private theorem liftUnit : source.unit ≫ liftedApex base target h coverRead exitRead = upperUnit base target := by
  let p := selected base target
  apply pullback_ext p
  · apply Product.hom_ext
    · have reads : (liftedApex base target h coverRead exitRead ≫ p.left) ≫ Product.fst a.target a.source =
          source.cover :=
        ((category B).assoc _ _ _).trans (liftCover base target h coverRead exitRead)
      exact (congrArg (· ≫ Product.fst a.target a.source) ((category B).assoc _ _ _)).trans
        ((through source.unit reads).trans (source.coverRead.trans
          ((congrArg (· ≫ Product.fst a.target a.source) (unit_joint base target)).trans (Product.pair_fst _ _)).symm))
    · have reads : (liftedApex base target h coverRead exitRead ≫ p.left) ≫ Product.snd a.target a.source =
          source.exit :=
        ((category B).assoc _ _ _).trans (liftExit base target h coverRead exitRead)
      exact (congrArg (· ≫ Product.snd a.target a.source) ((category B).assoc _ _ _)).trans
        ((through source.unit reads).trans (source.exitRead.trans
          ((congrArg (· ≫ Product.snd a.target a.source) (unit_joint base target)).trans (Product.pair_snd _ _)).symm))
  · exact (through source.unit (liftComparison base target h coverRead exitRead)).trans
      (unitRead.trans (unit_comparison base target).symm)

include unitRead

private noncomputable def liftFibre :
    Reversals.FibreMove source (pullReversal base target) :=
  ⟨liftedApex base target h coverRead exitRead, liftCover base target h coverRead exitRead,
    liftExit base target h coverRead exitRead, liftUnit base target h coverRead exitRead unitRead⟩

private theorem liftFibre_unique (other : Reversals.FibreMove source (pullReversal base target))
    (comparisonRead : other.apex ≫ (selected base target).right = h) :
    other = liftFibre base target h coverRead exitRead unitRead := by
  apply Reversals.FibreMove.ext
  exact FunctionalRoofPullback.lift_unique (along base) (readRoof target) (readRoof source).val
    (Arrow.identity a.target) (Arrow.identity a.source) h (extendCover base target h coverRead)
    (extendExit base target h exitRead) other.apex
    (other.cover.trans ((category B).then_id _).symm) (other.exit.trans ((category B).then_id _).symm) comparisonRead

end Lifting

/-- Chosen strict Cartesian reversal lifts in the actual fibrant slice. -/
noncomputable def cartesian : Reversals.CartesianAlong base target where
  pull := pullReversal base target
  comparison := (selected base target).right
  cover := FunctionalRoofPullback.left_read (along base) (readRoof target)
  exit := FunctionalRoofPullback.right_read (along base) (readRoof target)
  unit := unit_comparison base target
  lift h l r u := liftFibre base target h l r u
  lift_factors h l r _ := liftComparison base target h l r
  lift_unique h l r u other reads := liftFibre_unique base target h l r u other reads

end Cartesian

end ReversalGeometry

/-- The input to the same degreewise Low comparison, instantiated by
    actual slice weak arrows, acyclic displays and relative products. -/
noncomputable def reversalSystem (B : TelescopeContext) :
    Reversals.ReversalSystem (HammockRoofWords.sliceMarking B) (fun {_ _} f => Marked f)
      (fun {_ _ _} cover exit => reversalGood cover exit) where
  contracts := ReversalGeometry.fibreContraction
  cartesian := ReversalGeometry.cartesian

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
