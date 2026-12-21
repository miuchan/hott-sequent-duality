import SyntacticCwFHoTTJudgmentalSectionRoofChange
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.HoTTComprehension.Judgmental.SectionRoofChange

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (sections SectionRoof)

local infixr:70 " ≫ " => comp

variable {B S Y : TelescopeContext} (u : Arrow S B) (first next : Arrow B Y)

/-- The actual fixed-endpoint path fibre is a fibrant object over the
    base of the named endpoints. -/
noncomputable def pathObject : FibrantSlice.Object B :=
  ⟨(pathFibre first next).square.apex, (pathFibre first next).square.left, ⟨(pathFibre first next).display⟩⟩

private theorem endpoint_pair_change :
    u ≫ (actualEndpointLimit Y).lift first next =
      (actualEndpointLimit Y).lift (u ≫ first) (u ≫ next) := by
  let M := actualEndpointLimit Y
  apply M.ext
  · exact ((category.assoc u (M.lift first next) M.square.first).trans
      (congrArg (comp u) (M.lift_left first next))).trans (M.lift_left (u ≫ first) (u ≫ next)).symm
  · exact ((category.assoc u (M.lift first next) M.square.second).trans
      (congrArg (comp u) (M.lift_right first next))).trans (M.lift_right (u ≫ first) (u ≫ next)).symm

private def relabelLeft {A C T : TelescopeContext} {f f' : Arrow A T} {g : Arrow C T}
    (same : f = f') (p : Pullback (D := category) f g) : Pullback (D := category) f' g where
  apex := p.apex
  left := p.left
  right := p.right
  square := (congrArg (comp p.left) same).symm.trans p.square
  lift a b agreement := p.lift a b ((congrArg (comp a) same).trans agreement)
  lift_left a b agreement := p.lift_left a b ((congrArg (comp a) same).trans agreement)
  lift_right a b agreement := p.lift_right a b ((congrArg (comp a) same).trans agreement)
  unique a b agreement := p.unique a b ((congrArg (comp a) same).trans agreement)

/-- Pasting the chosen reindexing with the original endpoint pullback
    presents the same two arrows at the new endpoint substitutions. -/
noncomputable def pathAfterChange :
    Pullback (D := category) ((actualEndpointLimit Y).lift (u ≫ first) (u ≫ next)) (joint Y) :=
  let original := (pathFibre first next).square
  let new := judgmentalTarget u (pathObject first next)
  let pasted := swapPullback (pastePullbacks (swapPullback original) (swapPullback new))
  relabelLeft (endpoint_pair_change u first next) pasted

/-- Compare with the path fibre formed directly from the reindexed
    endpoints, retaining the original whole path as the other leg. -/
noncomputable def pathComparison :
    PullbackComparison (pathAfterChange u first next) (pathFibre (u ≫ first) (u ≫ next)).square :=
  comparePullbacks (pathAfterChange u first next) (pathFibre (u ≫ first) (u ≫ next)).square

theorem pathComparison_base :
    (pathComparison u first next).forward ≫ (pathFibre (u ≫ first) (u ≫ next)).square.left =
      (judgmentalTarget u (pathObject first next)).left :=
  (pathComparison u first next).readsLeft

theorem pathComparison_whole :
    (pathComparison u first next).forward ≫ (pathFibre (u ≫ first) (u ≫ next)).square.right =
      (judgmentalTarget u (pathObject first next)).right ≫ (pathFibre first next).square.right :=
  (pathComparison u first next).readsRight

/-- Both original endpoints have precisely the reindexed readback
    along the same selected base leg. -/
theorem pathComparison_endpoints :
    let f := (pathComparison u first next).forward
    let moved := (pathFibre (u ≫ first) (u ≫ next)).square
    let base := (judgmentalTarget u (pathObject first next)).left
    (f ≫ moved.right) ≫ (contextualPath Y).source = base ≫ (u ≫ first) ∧
      (f ≫ moved.right) ≫ (contextualPath Y).target = base ≫ (u ≫ next) := by
  let f := (pathComparison u first next).forward
  let moved := (pathFibre (u ≫ first) (u ≫ next)).square
  let base := (judgmentalTarget u (pathObject first next)).left
  let endpoint := actualEndpointLimit Y
  constructor
  · calc
      _ = (f ≫ moved.right ≫ joint Y) ≫ endpoint.square.first :=
        (congrArg (comp (f ≫ moved.right)) (joint_first Y endpoint).symm).trans
          ((category.assoc (f ≫ moved.right) (joint Y) endpoint.square.first).symm.trans
            (congrArg (fun t => t ≫ endpoint.square.first) (category.assoc f moved.right (joint Y))))
      _ = (f ≫ moved.left ≫ endpoint.lift (u ≫ first) (u ≫ next)) ≫ endpoint.square.first :=
        congrArg (fun t => (f ≫ t) ≫ endpoint.square.first) moved.square.symm
      _ = ((f ≫ moved.left) ≫ endpoint.lift (u ≫ first) (u ≫ next)) ≫ endpoint.square.first :=
        congrArg (fun t => t ≫ endpoint.square.first) (category.assoc f moved.left _).symm
      _ = (f ≫ moved.left) ≫ u ≫ first :=
        (category.assoc (f ≫ moved.left) _ endpoint.square.first).trans
          (congrArg (comp (f ≫ moved.left)) (endpoint.lift_left (u ≫ first) (u ≫ next)))
      _ = _ := congrArg (fun t => t ≫ (u ≫ first)) (pathComparison_base u first next)
  · calc
      _ = (f ≫ moved.right ≫ joint Y) ≫ endpoint.square.second :=
        (congrArg (comp (f ≫ moved.right)) (joint_second Y endpoint).symm).trans
          ((category.assoc (f ≫ moved.right) (joint Y) endpoint.square.second).symm.trans
            (congrArg (fun t => t ≫ endpoint.square.second) (category.assoc f moved.right (joint Y))))
      _ = (f ≫ moved.left ≫ endpoint.lift (u ≫ first) (u ≫ next)) ≫ endpoint.square.second :=
        congrArg (fun t => (f ≫ t) ≫ endpoint.square.second) moved.square.symm
      _ = ((f ≫ moved.left) ≫ endpoint.lift (u ≫ first) (u ≫ next)) ≫ endpoint.square.second :=
        congrArg (fun t => t ≫ endpoint.square.second) (category.assoc f moved.left _).symm
      _ = (f ≫ moved.left) ≫ u ≫ next :=
        (category.assoc (f ≫ moved.left) _ endpoint.square.second).trans
          (congrArg (comp (f ≫ moved.left)) (endpoint.lift_right (u ≫ first) (u ≫ next)))
      _ = _ := congrArg (fun t => t ≫ (u ≫ next)) (pathComparison_base u first next)


/-- The whole-path pullback comparison is a strict arrow over the
    new base in the actual fibrant slice. -/
noncomputable def pathForward :
    FibrantSlice.Arrow (FibrantSlice.BaseChange.object u (pathObject first next))
      (pathObject (u ≫ first) (u ≫ next)) :=
  ⟨(pathComparison u first next).forward, pathComparison_base u first next⟩

/-- Its strict inverse is over exactly the same original new base. -/
noncomputable def pathInverse :
    Inverse (E := FibrantSlice.category S) (pathForward u first next) := by
  let compared := pathComparison u first next
  let base := (judgmentalTarget u (pathObject first next)).left
  let target := (pathFibre (u ≫ first) (u ≫ next)).square.left
  let back := compared.inverse.inv
  have reads : back ≫ base = target :=
    (congrArg (comp back) (pathComparison_base u first next).symm).trans
      ((category.assoc back compared.forward target).symm.trans
        ((congrArg (fun h => h ≫ target) compared.inverse.inv_forward).trans (category.id_then target)))
  exact ⟨⟨back, reads⟩, FibrantSlice.Arrow.ext compared.inverse.forward_inv,
    FibrantSlice.Arrow.ext compared.inverse.inv_forward⟩

/-- Change the target of an original section roof along a strict
    slice arrow, keeping its left leg and every refinement value. -/
def retarget {Z W : FibrantSlice.Object S} (f : FibrantSlice.Arrow Z W) :
    Functor (sections (D := category) RoofDenominator (over := Z.projection))
      (sections (D := category) RoofDenominator (over := W.projection)) where
  obj roof := ⟨⟨roof.val.apex, roof.val.left, roof.val.right ≫ f.value, roof.val.cover⟩,
    (category.assoc roof.val.right f.value W.projection).trans
      ((congrArg (comp roof.val.right) f.over).trans roof.property)⟩
  map f := ⟨f.value, f.left, (category.assoc f.value _ _).symm.trans (congrArg (fun t => t ≫ _) f.right)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- After pulling the original strict roof to the new base, rename its
    whole path into the actual fibre of the written reindexed endpoints. -/
noncomputable def pullFixedPaths :=
  (judgmentalPull u (pathObject first next)).comp (retarget (pathForward u first next))

/-- For a marked base arrow, the reverse functor first reads through
    the inverse endpoint comparison, then pushes the original legs. -/
noncomputable def pushFixedPaths (marked : RoofDenominator u) :=
  (retarget (pathInverse u first next).inv).comp (judgmentalPush u (pathObject first next) marked)


private theorem refinement_heq {Z : FibrantSlice.Object S}
    {a b c d : SectionRoof (D := category) RoofDenominator (over := Z.projection)}
    (sameFirst : a = c) (sameNext : b = d)
    {f : Cocycle.Refinement (D := category) RoofDenominator a.val b.val}
    {g : Cocycle.Refinement (D := category) RoofDenominator c.val d.val}
    (sameValue : HEq f.value g.value) : HEq f g := by
  cases sameFirst
  cases sameNext
  exact heq_of_eq (Cocycle.Refinement.ext (D := category) RoofDenominator (eq_of_heq sameValue))

/-- Strict inverse changes of path-fibre coordinates give strictly
    inverse functors on the original roof categories. -/
theorem retarget_roundtrip {Z W : FibrantSlice.Object S}
    (f : FibrantSlice.Arrow Z W) (g : FibrantSlice.Arrow W Z)
    (reads : f.value ≫ g.value = category.id Z.total) :
    (retarget f).comp (retarget g) = Nerve.identity (sections (D := category) RoofDenominator (over := Z.projection)) := by
  have onObject (roof : SectionRoof (D := category) RoofDenominator (over := Z.projection)) :
      (retarget g).obj ((retarget f).obj roof) = roof := by
    have original : (roof.val.right ≫ f.value) ≫ g.value = roof.val.right :=
      (category.assoc roof.val.right f.value g.value).trans
        ((congrArg (comp roof.val.right) reads).trans (category.then_id roof.val.right))
    apply Subtype.ext
    exact congrArg (fun r => Cocycle.mk roof.val.apex roof.val.left r roof.val.cover) original
  apply Functor.ext_pointwise onObject
  intro a b move
  exact refinement_heq (onObject a) (onObject b) HEq.rfl

/-- The actual fixed-endpoint reindexings are simplicial homotopy
    inverses for marked base changes. The old side retains the
    original counit and both its original leg equations. -/
noncomputable def fixedPathCounit (marked : RoofDenominator u) :
    Nerve.SimplicialHomotopy
      ((pullFixedPaths u first next).comp (pushFixedPaths u first next marked))
      (Nerve.identity (sections (D := category) RoofDenominator (over := (pathObject first next).projection))) := by
  let f := pathForward u first next
  let inverse := pathInverse u first next
  have same := retarget_roundtrip f inverse.inv (congrArg FibrantSlice.Arrow.value inverse.forward_inv)
  change Nerve.SimplicialHomotopy
    (((judgmentalPull u (pathObject first next)).comp ((retarget f).comp (retarget inverse.inv))).comp
      (judgmentalPush u (pathObject first next) marked)) _
  rw [same]
  exact judgmentalCounit u (pathObject first next) marked

/-- On the new side the unit is the original pullback unit whiskered
    through both strict path-fibre comparisons. -/
noncomputable def fixedPathUnit (marked : RoofDenominator u) :
    Nerve.SimplicialHomotopy
      (Nerve.identity (sections (D := category) RoofDenominator (over := (pathObject (u ≫ first) (u ≫ next)).projection)))
      ((pushFixedPaths u first next marked).comp (pullFixedPaths u first next)) := by
  let f := pathForward u first next
  let inverse := pathInverse u first next
  let fromOld := retarget f
  let toOld := retarget inverse.inv
  let selected := judgmentalTarget u (pathObject first next)
  let changed := unit sectionHypercoverSystem selected marked
  have same := retarget_roundtrip inverse.inv f (congrArg FibrantSlice.Arrow.value inverse.inv_forward)
  let comparison := GuardedCarrierReflection.LocalizedEquivalence.postcomp (GuardedCarrierReflection.LocalizedEquivalence.precomp toOld changed) fromOld
  have changedStart : (toOld.comp (Nerve.identity _)).comp fromOld = Nerve.identity _ := same
  exact changedStart ▸ Nerve.transformationHomotopy comparison

end SyntacticCwF.HoTTComprehension.Judgmental.SectionRoofChange
