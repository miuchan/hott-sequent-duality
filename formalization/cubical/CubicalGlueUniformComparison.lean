import CubicalGlueFamilyComparison
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.Data.GlueComparison

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {C : Presheaf.{u}} {face : Face C} {first next : Data.{u,u} C face}
  (comparison : GlueComparison first next (Map.identityMap C)) (partLift : comparison.part.Lift)

private abbrev map := comparison.familyMap.value

variable {d : Nat} (target : next.glued.At d)

private abbrev region := Extent.atParameter face target.1

private abbrev piece {e : Nat} (sub : CubeSub d e) (active : (region target).holds sub) :=
  comparison.liftPiece partLift target.2 sub active

private theorem piece_natural {e k : Nat} (sub : CubeSub d e) (further : CubeSub e k)
    (active : (region target).holds sub) (after : (region target).holds (sub.thenDo further)) :
    first.Part.restrict (piece comparison partLift target sub active) further =
      piece comparison partLift target (sub.thenDo further) after := by
  apply partLift.ext
  · exact (first.partOver.natural (piece comparison partLift target sub active) further).symm.trans
      ((congrArg (C.restrict · further) (comparison.liftPiece_at partLift target.2 sub active)).trans
        ((C.compose target.1 sub further).trans (comparison.liftPiece_at partLift target.2 (sub.thenDo further) after).symm))
  · exact (comparison.part.value.natural (piece comparison partLift target sub active) further).symm.trans
      ((congrArg (next.Part.restrict · further) (comparison.liftPiece_value partLift target.2 sub active)).trans
        ((target.2.natural sub further _ _).trans (comparison.liftPiece_value partLift target.2 (sub.thenDo further) after).symm))

private theorem piece_congruent {e : Nat} {sub other : CubeSub d e} (same : CubeEquivalent sub other)
    (before : (region target).holds sub) (after : (region target).holds other) :
    piece comparison partLift target sub before = piece comparison partLift target other after := by
  apply partLift.ext
  · exact (comparison.liftPiece_at partLift target.2 sub before).trans
      ((C.congruent target.1 same).trans (comparison.liftPiece_at partLift target.2 other after).symm)
  · exact (comparison.liftPiece_value partLift target.2 sub before).trans
      ((target.2.congruent same _ _).trans (comparison.liftPiece_value partLift target.2 other after).symm)

private theorem piece_same {e : Nat} {sub other : CubeSub d e} (same : sub = other)
    (before : (region target).holds sub) (after : (region target).holds other) :
    piece comparison partLift target sub before = piece comparison partLift target other after := by
  subst other
  rfl

private def signedWall : Partial first.Base (region target) where
  value sub active := first.forward.apply (piece comparison partLift target sub active)
  natural sub further before after := (first.forward.natural _ further).trans
    (congrArg first.forward.apply (piece_natural comparison partLift target sub further before after))
  congruent same before after := congrArg first.forward.apply (piece_congruent comparison partLift target same before after)

private theorem signedWall_over : CubeLifting.OnCube comparison.base.value target.2.base
    (signedWall comparison partLift target) := fun sub active =>
  (comparison.forward (piece comparison partLift target sub active)).trans
    ((congrArg next.forward.apply (comparison.liftPiece_value partLift target.2 sub active)).trans (target.2.agrees sub _))

variable {extent : Extent d} (wall : Partial first.glued extent)
  (fits : CubeLifting.OnCube (map comparison) target wall)

include fits

private theorem original_base {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    (wall.value sub visible).1 = C.restrict target.1 sub :=
  congrArg Sigma.fst (fits sub visible)

private theorem oldPart_eq {e k : Nat} (sub : CubeSub d e) (visible : extent.holds sub) (probe : CubeSub e k)
    (old : face.holds (C.restrict (wall.value sub visible).1 probe))
    (new : (region target).holds (sub.thenDo probe)) :
    (wall.value sub visible).2.pieces probe old = piece comparison partLift target (sub.thenDo probe) new := by
  let prior := wall.value sub visible
  apply partLift.ext
  · exact (prior.2.piece_at probe old).trans
      ((congrArg (C.restrict · probe) (original_base comparison target wall fits sub visible)).trans
        ((C.compose target.1 sub probe).trans (comparison.liftPiece_at partLift target.2 (sub.thenDo probe) new).symm))
  · have read_equal {one two : next.glued.At e} (same : one = two)
        (atOne : face.holds (C.restrict one.1 probe)) (atTwo : face.holds (C.restrict two.1 probe)) :
        one.2.pieces probe atOne = two.2.pieces probe atTwo := by
      cases same
      rfl
    have visibleAfter : face.holds (C.restrict (C.restrict target.1 sub) probe) :=
      (C.compose target.1 sub probe).symm ▸ new
    exact (read_equal (fits sub visible) old visibleAfter).trans
      (comparison.liftPiece_value partLift target.2 (sub.thenDo probe) new).symm

private theorem overlap {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) (signed : (region target).holds sub) :
    (wall.value sub visible).2.base = (signedWall comparison partLift target).value sub signed := by
  let prior := wall.value sub visible
  have own : face.holds (C.restrict prior.1 CubeSub.identity) :=
    (C.identity prior.1).symm ▸ (original_base comparison target wall fits sub visible).symm ▸ signed
  have shown : (region target).holds (sub.thenDo CubeSub.identity) :=
    (congrArg (fun cube => (region target).holds cube) (cube_right_identity sub)).mpr signed
  have names := oldPart_eq comparison partLift target wall fits sub visible CubeSub.identity own shown
  exact ((first.Base.identity prior.2.base).symm.trans (prior.2.agrees CubeSub.identity own).symm).trans
    (congrArg first.forward.apply (names.trans (piece_same comparison partLift target (cube_right_identity sub) shown signed)))

private abbrev joinedExtent := extent.union (region target)

private def joined : Partial first.Base (joinedExtent target (extent := extent)) := by
  classical
  exact (CubeLifting.mapPartial first.unglue wall).union (signedWall comparison partLift target)
    (overlap comparison partLift target wall fits)

private theorem joined_over : CubeLifting.OnCube comparison.base.value target.2.base
    (joined comparison partLift target wall fits) := by
  classical
  intro e sub active
  rcases active with original | signed
  · exact (congrArg comparison.base.value.apply (Partial.union_left _ _ _ sub original)).trans
      (congrArg (fun point : next.glued.At e => point.2.base) (fits sub original))
  · exact (congrArg comparison.base.value.apply (Partial.union_right _ _ _ sub signed)).trans
      (signedWall_over comparison partLift target sub signed)

variable (presented : ∀ {d} (parameter : C.At d), Cofibrations.original.allows (Extent.atParameter face parameter))
  (uniform : UniformFillers (over := comparison.base.value) Cofibrations.original)
  (allowed : Cofibrations.original.allows extent)

omit fits in
private theorem joinedAllowed
    (given : ∀ {d} (parameter : C.At d), Cofibrations.original.allows (Extent.atParameter face parameter))
    (allowedFace : Cofibrations.original.allows extent) : Cofibrations.original.allows (joinedExtent target (extent := extent)) :=
  Cofibrations.original.union allowedFace (given target.1)

private def filled := uniform.lifts (joinedExtent target) (joinedAllowed target presented allowed) target.2.base
  (joined comparison partLift target wall fits) (joined_over comparison partLift target wall fits)

private def liftedValue : first.Value target.1 where
  base := (filled comparison partLift target wall fits presented uniform allowed).value
  base_at :=
    (comparison.base.over _).symm.trans
      ((congrArg next.baseOver.apply (filled comparison partLift target wall fits presented uniform allowed).over).trans target.2.base_at)
  pieces := piece comparison partLift target
  natural := piece_natural comparison partLift target
  congruent := piece_congruent comparison partLift target
  agrees sub signed := by
    classical
    exact (((filled comparison partLift target wall fits presented uniform allowed).agrees sub (.inr signed)).trans
      (Partial.union_right _ _ _ sub signed)).symm

private def lifted : first.glued.At d := ⟨target.1, liftedValue comparison partLift target wall fits presented uniform allowed⟩

private theorem lifted_over : (map comparison).apply (lifted comparison partLift target wall fits presented uniform allowed) =
    target := by
  refine Sigma.ext rfl (heq_of_eq (Value.ext_components
    (filled comparison partLift target wall fits presented uniform allowed).over ?_))
  intro e sub active
  exact comparison.liftPiece_value partLift target.2 sub active

private theorem lifted_wall {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    first.glued.restrict (lifted comparison partLift target wall fits presented uniform allowed) sub = wall.value sub visible := by
  classical
  have centre := (original_base comparison target wall fits sub visible).symm
  refine Sigma.ext centre (Value.heq_components centre ?_ ?_)
  · exact ((filled comparison partLift target wall fits presented uniform allowed).agrees sub (.inl visible)).trans
      (Partial.union_left _ _ _ sub visible)
  · intro k probe signed prior
    have along : (region target).holds (sub.thenDo probe) :=
      (congrArg face.holds (C.compose target.1 sub probe)).mp signed
    exact (oldPart_eq comparison partLift target wall fits sub visible probe prior along).symm

omit fits in
private theorem region_pull {e : Nat} (sub : CubeSub d e) : (region target).pull sub = region (next.glued.restrict target sub) :=
  (Extent.at_restrict face target.1 sub).symm

omit fits in
private theorem joinedExtent_pull {e : Nat} (sub : CubeSub d e) :
    (joinedExtent target (extent := extent)).pull sub = joinedExtent (next.glued.restrict target sub) (extent := extent.pull sub) := by
  apply Extent.ext_holds
  intro k probe
  change (extent.pull sub).holds probe ∨ ((region target).pull sub).holds probe ↔ _
  rw [region_pull]

omit fits in
private theorem piece_pull {e k : Nat} (sub : CubeSub d e) (probe : CubeSub e k)
    (before : (region target).holds (sub.thenDo probe))
    (after : (region (next.glued.restrict target sub)).holds probe) :
    piece comparison partLift target (sub.thenDo probe) before =
      piece comparison partLift (next.glued.restrict target sub) probe after := by
  apply partLift.ext
  · exact (comparison.liftPiece_at partLift target.2 _ before).trans
      ((C.compose target.1 sub probe).symm.trans (comparison.liftPiece_at partLift (target.2.restrict sub) probe after).symm)
  · exact (comparison.liftPiece_value partLift target.2 _ before).trans
      (comparison.liftPiece_value partLift (target.2.restrict sub) probe after).symm

private theorem joined_pull {e : Nat} (sub : CubeSub d e)
    (afterFits : CubeLifting.OnCube (map comparison) (next.glued.restrict target sub) (wall.pull sub)) :
    HEq ((joined comparison partLift target wall fits).pull sub)
      (joined comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits) := by
  classical
  apply Partial.values_heq (joinedExtent_pull target sub)
  intro k probe before after
  change (joined comparison partLift target wall fits).value (sub.thenDo probe) before = _
  rcases before with original | signed
  · have new : (joinedExtent (next.glued.restrict target sub) (extent := extent.pull sub)).holds probe := .inl original
    change _ = (joined comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits).value probe new
    unfold joined
    have kept := Partial.union_left (CubeLifting.mapPartial first.unglue (wall.pull sub))
      (signedWall comparison partLift (next.glued.restrict target sub))
      (overlap comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits) probe original
    exact (Partial.union_left _ _ _ (sub.thenDo probe) original).trans kept.symm
  · have nextSigned := (congrArg (fun region : Extent e => region.holds probe) (region_pull target sub)).mp signed
    have new : (joinedExtent (next.glued.restrict target sub) (extent := extent.pull sub)).holds probe := .inr nextSigned
    change _ = (joined comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits).value probe new
    unfold joined
    have kept := Partial.union_right (CubeLifting.mapPartial first.unglue (wall.pull sub))
      (signedWall comparison partLift (next.glued.restrict target sub))
      (overlap comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits) probe nextSigned
    exact (Partial.union_right _ _ _ (sub.thenDo probe) signed).trans
      ((congrArg first.forward.apply (piece_pull comparison partLift target sub probe signed nextSigned)).trans kept.symm)

omit fits in
private theorem fits_pull {e : Nat} (sub : CubeSub d e)
    (onOriginal : CubeLifting.OnCube (map comparison) target wall) :
    CubeLifting.OnCube (map comparison) (next.glued.restrict target sub) (wall.pull sub) :=
  fun probe visible => (onOriginal (sub.thenDo probe) visible).trans (next.glued.compose target sub probe).symm

omit fits in
private theorem sameFill {e : Nat} (goal : next.Base.At e) {left right : Extent e}
    {prior : Partial first.Base left} {after : Partial first.Base right} (same : left = right) (agrees : HEq prior after)
    (beforeAllowed : Cofibrations.original.allows left) (afterAllowed : Cofibrations.original.allows right)
    (beforeFits : CubeLifting.OnCube comparison.base.value goal prior)
    (afterFits : CubeLifting.OnCube comparison.base.value goal after) :
    (uniform.lifts left beforeAllowed goal prior beforeFits).value =
      (uniform.lifts right afterAllowed goal after afterFits).value := by
  cases same
  cases agrees
  rfl

private theorem filled_natural {e : Nat} (sub : CubeSub d e)
    (afterFits : CubeLifting.OnCube (map comparison) (next.glued.restrict target sub) (wall.pull sub)) :
    first.Base.restrict (filled comparison partLift target wall fits presented uniform allowed).value sub =
      (filled comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits presented uniform
        (Cofibrations.original.pull allowed sub)).value := by
  let before := joined comparison partLift target wall fits
  have beforeFits : CubeLifting.OnCube comparison.base.value target.2.base before :=
    joined_over comparison partLift target wall fits
  have moved : CubeLifting.OnCube comparison.base.value (next.Base.restrict target.2.base sub) (before.pull sub) :=
    fun probe visible => (beforeFits (sub.thenDo probe) visible).trans (next.Base.compose target.2.base sub probe).symm
  exact (uniform.natural (joinedAllowed target presented allowed) target.2.base before beforeFits sub moved).trans
    (sameFill comparison uniform _ (joinedExtent_pull target sub) (joined_pull comparison partLift target wall fits sub afterFits)
      _ _ moved (joined_over comparison partLift (next.glued.restrict target sub) (wall.pull sub) afterFits))

/-- A uniform base comparison and a Cartesian part comparison give
    uniform lifts of the actual Glue map. The signed pieces of the new
    value are retained by filling the union with the original wall. -/
def uniformGlue : UniformFillers (over := map comparison) Cofibrations.original where
  lifts _ allowed target wall fits :=
    ⟨lifted comparison partLift target wall fits presented uniform allowed,
      lifted_over comparison partLift target wall fits presented uniform allowed,
      lifted_wall comparison partLift target wall fits presented uniform allowed⟩
  natural allowed target wall fits sub afterFits :=
    Sigma.ext rfl (heq_of_eq (Value.ext_components
      (filled_natural comparison partLift target wall fits presented uniform allowed sub afterFits)
      (fun probe active => piece_pull comparison partLift target sub probe
        ((congrArg face.holds (C.compose target.1 sub probe)).mp active) active)))

end
end NatCubical.Glue.Sections.Data.GlueComparison
