import CubicalSignatureNativeUniverseCotensorConstant
import CubicalSignatureNativeUniverseRelativeCotensor

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRelativeCotensor (postcompose)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A B C : Context.{u}} {X : Fibrant.{u+1,u} A} {Y : Fibrant.{u+1,u} B} {Z : Fibrant.{u+1,u} C}
  {base : Map A B} (arrow : FamilyMap X.family.projection Y.family.projection base) (rank : Nat)

private theorem applied_over {d : Nat} (point : (cotensor X rank).family.total.At d) :
    (arrow.value.apply (asCube X rank point)).1 = B.restrict (base.apply point.1) (exterior rank d) :=
  (arrow.over (asCube X rank point)).trans (base.natural point.1 (exterior rank d)).symm

private def actAt {d : Nat} (point : (cotensor X rank).family.total.At d) : (cotensor Y rank).family.total.At d :=
  ofCube Y rank (base.apply point.1) (arrow.value.apply (asCube X rank point)) (applied_over arrow rank point)

private theorem actAt_block {d : Nat} (point : (cotensor X rank).family.total.At d) :
    asCube Y rank (actAt arrow rank point) = arrow.value.apply (asCube X rank point) :=
  asCube_of Y rank _ _ _

/-- Apply a map of displayed families to the entire cube at each exterior
    argument, over its original possibly nonidentity base map. -/
def action : FamilyMap (cotensor X rank).family.projection (cotensor Y rank).family.projection base where
  value := ⟨actAt arrow rank, fun point sub => by
    apply asCube_injective Y rank
    exact (asCube_restrict Y rank (actAt arrow rank point) sub).symm.trans
      ((congrArg (fun cube => Y.family.total.restrict cube (extend rank sub)) (actAt_block arrow rank point)).trans
        ((arrow.value.natural (asCube X rank point) (extend rank sub)).trans
          ((congrArg arrow.value.apply (asCube_restrict X rank point sub)).trans
            (actAt_block arrow rank ((cotensor X rank).family.total.restrict point sub)).symm)))⟩
  over _ := rfl

theorem action_block {d : Nat} (point : (cotensor X rank).family.total.At d) :
    asCube Y rank ((action arrow rank).value.apply point) = arrow.value.apply (asCube X rank point) :=
  actAt_block arrow rank point

theorem action_constant : (constantFamily X rank).value.thenMap (action arrow rank).value =
    arrow.value.thenMap (constantFamily Y rank).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply asCube_injective Y rank
  exact (action_block arrow rank _).trans
    ((congrArg arrow.value.apply (asCube_constant X rank point)).trans
      ((arrow.value.natural point (exterior rank d)).symm.trans (asCube_constant Y rank (arrow.value.apply point)).symm))

theorem action_id (X : Fibrant.{u+1,u} A) (rank : Nat) :
    (action (X := X) (Y := X) (FamilyMap.identityFamily X.family.projection) rank).value = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  exact asCube_injective X rank (action_block (FamilyMap.identityFamily X.family.projection) rank point)

theorem action_comp {along : Map B C} (next : FamilyMap Y.family.projection Z.family.projection along) :
    (action arrow rank).value.thenMap (action next rank).value = (action (arrow.thenFamily next) rank).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply asCube_injective Z rank
  exact (action_block next rank ((action arrow rank).value.apply point)).trans
    ((congrArg next.value.apply (action_block arrow rank point)).trans (action_block (arrow.thenFamily next) rank point).symm)

variable (lift : arrow.Lift)

private theorem block_over {d : Nat} (parameter : A.At d) (value : (cotensor Y rank).family.total.At d)
    (over : value.1 = base.apply parameter) : (asCube Y rank value).1 = base.apply (A.restrict parameter (exterior rank d)) :=
  (congrArg (fun point => B.restrict point (exterior rank d)) over).trans (base.natural parameter (exterior rank d))

private def liftBlock {d : Nat} (parameter : A.At d) (value : (cotensor Y rank).family.total.At d)
    (over : value.1 = base.apply parameter) : X.family.total.At (rank+d) :=
  lift.lift (A.restrict parameter (exterior rank d)) (asCube Y rank value) (block_over rank parameter value over)

private def liftAt {d : Nat} (parameter : A.At d) (value : (cotensor Y rank).family.total.At d)
    (over : value.1 = base.apply parameter) : (cotensor X rank).family.total.At d :=
  ofCube X rank parameter (liftBlock arrow rank lift parameter value over) (lift.lift_parameter _ _ _)

/-- Cotensor preserves literal cartesian family lifts. For an ordinary
    reindexing projection this is the exact cotensor/reindex chart. -/
def action_lift : (action arrow rank).Lift where
  lift := liftAt arrow rank lift
  lift_parameter _ _ _ := rfl
  lift_value parameter value over := by
    apply asCube_injective Y rank
    exact (action_block arrow rank _).trans
      ((congrArg arrow.value.apply (asCube_of X rank parameter _ _)).trans (lift.lift_value _ _ _))
  ext {d} {first next} names values := by
    apply asCube_injective X rank
    exact lift.ext (congrArg (fun parameter => A.restrict parameter (exterior rank d)) names)
      ((action_block arrow rank first).symm.trans ((congrArg (asCube Y rank) values).trans (action_block arrow rank next)))

/-- The fixed-base specialization is the existing uniform postcomposition operation. -/
theorem action_fixed {X Y : Fibrant.{u+1,u} A}
    (arrow : FamilyMap X.family.projection Y.family.projection (Map.identityMap A)) (rank : Nat) :
    action arrow rank = postcompose arrow rank := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact asCube_injective Y rank ((action_block arrow rank point).trans
    (SignatureNativeUniverseRelativeCotensor.postcompose_block arrow rank point).symm)

/-- The literal projection of the cotensored reindexing square. -/
abbrev reindexAction (Y : Fibrant.{u+1,u} B) (base : Map A B) (rank : Nat) :=
  action (X := Y.reindex base) (Y := Y) (Y.family.reindexFamilyMap base) rank

/-- The cartesian chart for `cotensor (reindex Y)`, over the original base. -/
abbrev reindexChart (Y : Fibrant.{u+1,u} B) (base : Map A B) (rank : Nat) :
    (reindexAction Y base rank).Lift :=
  action_lift (X := Y.reindex base) (Y := Y) (Y.family.reindexFamilyMap base) rank (Y.family.reindexLift base)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors
