import CubicalSignatureNativePrefixGuardedRoofComma

namespace NatCubical.Glue.Sections.SignatureNativePrefixCoherentRoofRefinements

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints
  (Rule Model Arrow EarlierRoof GuardedRoof forgetRoof LeftCap RightWitness JointTarget jointMap jointLine
   Apex pulledValue joint_wall rectifyLine rectifyRoof forgetRefinement roofFunctor)
open SignatureNativePrefixGuardedRoofComma (Before After guardedMark)
open SignatureNativeGuardedCellFilling (faceContext partialAt)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open BrownMappingPaths (constant applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

structure Roof where
  earlier : EarlierRoof source target
  cap : LeftCap earlier
  witness : RightWitness earlier cap

variable {source target}

/-- An actual earlier refinement of coherent roofs preserves the source
    cap and the complete right witness on its original argument. -/
structure Refinement (first next : Roof source target) where
  earlier : Cocycle.Refinement old.Marked first.earlier next.earlier
  cap : first.cap.value.thenMap (entry.change earlier.value).value =
    (rule.input.change earlier.value).thenMap next.cap.value
  witness : first.witness.line = (rule.input.change earlier.value).thenMap next.witness.line

namespace Refinement

variable {first next last : Roof source target}

theorem ext {a b : Refinement first next} (same : a.earlier.value = b.earlier.value) : a = b := by
  cases a
  cases b
  cases Cocycle.Refinement.ext old.Marked same
  rfl

def id (roof : Roof source target) : Refinement roof roof where
  earlier := Cocycle.Refinement.identity old.Marked roof.earlier
  cap := (congrArg roof.cap.value.thenMap (entry.map_id roof.earlier.apex)).trans
    (congrArg (fun map => map.thenMap roof.cap.value) (rule.input.change_id roof.earlier.apex)).symm
  witness := (congrArg (fun map => map.thenMap roof.witness.line) (rule.input.change_id roof.earlier.apex)).symm

def thenMap (firstRef : Refinement first next) (nextRef : Refinement next last) : Refinement first last where
  earlier := Cocycle.Refinement.compose old.Marked firstRef.earlier nextRef.earlier
  cap := (congrArg first.cap.value.thenMap (entry.map_comp firstRef.earlier.value nextRef.earlier.value)).trans
    ((congrArg (fun map => map.thenMap (entry.change nextRef.earlier.value).value) firstRef.cap).trans
      ((congrArg (rule.input.change firstRef.earlier.value).thenMap nextRef.cap).trans
        (congrArg (fun map => map.thenMap last.cap.value) (rule.input.change_comp firstRef.earlier.value nextRef.earlier.value)).symm))
  witness := firstRef.witness.trans ((congrArg (rule.input.change firstRef.earlier.value).thenMap nextRef.witness).trans
    (congrArg (fun map => map.thenMap last.witness.line) (rule.input.change_comp firstRef.earlier.value nextRef.earlier.value)).symm)

end Refinement

def category (source target : Model rule) : SortCategory where
  Obj := Roof source target
  Hom := Refinement
  id := Refinement.id
  thenDo := Refinement.thenMap
  id_then f := Refinement.ext (old.models.id_then f.earlier.value)
  then_id f := Refinement.ext (old.models.then_id f.earlier.value)
  assoc f g h := Refinement.ext (old.models.assoc f.earlier.value g.earlier.value h.earlier.value)

def forget (source target : Model rule) : Functor (category source target) (Before source target) where
  obj value := value.earlier
  map comparison := comparison.earlier
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A strict roof carries its actual cap and the stationary whole right witness. -/
def fromStrict (roof : GuardedRoof source target) : Roof source target :=
  let earlier := forgetRoof source target roof
  let apex := Apex.fromStrict roof
  ⟨earlier, apex.leftCap earlier, apex.constantWitness earlier⟩

def ofStrictRefinement {first next : GuardedRoof source target} (step : (After source target).Hom first next) :
    Refinement (fromStrict first) (fromStrict next) where
  earlier := forgetRefinement source target step
  cap := step.value.preserves
  witness :=
    congrArg (fun move => ((rule.input.change move).thenMap target.value).thenMap (constant _))
      (congrArg Arrow.old step.right).symm |>.trans
      (congrArg (fun map => (map.thenMap target.value).thenMap (constant _))
        (rule.input.change_comp step.value.old next.right.old))

/-- Strict guarded roofs and their refinements form a full subcategory
    of coherent roofs via the stationary right witness. -/
def includeStrict (source target : Model rule) : Functor (After source target) (category source target) where
  obj := fromStrict
  map := ofStrictRefinement
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext rfl

def strictRefinement {first next : GuardedRoof source target} (step : Refinement (fromStrict first) (fromStrict next)) :
    (After source target).Hom first next :=
  ⟨⟨step.earlier.value, step.cap⟩, Arrow.ext step.earlier.left, Arrow.ext step.earlier.right⟩

theorem strictRefinement_roundtrip {first next : GuardedRoof source target}
    (step : Refinement (fromStrict first) (fromStrict next)) :
    ofStrictRefinement (strictRefinement step) = step := Refinement.ext rfl


section Matching

variable {first next : EarlierRoof source target}
  (step : Cocycle.Refinement old.Marked first next)

private theorem index_fits {T : old.models.Obj} (before : old.models.Hom first.apex T)
    (after : old.models.Hom next.apex T) (same : old.models.thenDo step.value after = before)
    {d : Nat} (index : (D.space first.apex).At d) :
    (D.change after).apply ((D.change step.value).apply index) = (D.change before).apply index :=
  (congrArg (fun map => map.apply index) (D.change_comp step.value after)).symm.trans
    (congrArg (fun f => (D.change f).apply index) same)

/-- The joint request changes its one computed result index along the
    actual earlier refinement, and keeps both original target values. -/
def requestMap : Map (JointTarget source target first) (JointTarget source target next) where
  apply value := ⟨(⟨(value.val.1.val.1, (D.change step.value).apply value.val.1.val.2),
    (index_fits step first.left next.left step.left value.val.1.val.2).trans value.val.1.property⟩,
    ⟨(value.val.2.val.1, (D.change step.value).apply value.val.2.val.2),
      (index_fits step first.right next.right step.right value.val.2.val.2).trans value.val.2.property⟩),
    congrArg (D.change step.value).apply value.property⟩
  natural value sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl ((D.change step.value).natural value.val.1.val.2 sub)))
    (Subtype.ext (Prod.ext rfl ((D.change step.value).natural value.val.2.val.2 sub))))

private theorem value_fits {T : old.models.Obj} (before : old.models.Hom first.apex T)
    (after : old.models.Hom next.apex T) (same : old.models.thenDo step.value after = before)
    {d : Nat} (value : (entry.family first.apex).family.total.At d) :
    (entry.change after).value.apply ((entry.change step.value).value.apply value) = (entry.change before).value.apply value :=
  (congrArg (fun map => map.apply value) (entry.map_comp step.value after)).symm.trans
    (congrArg (fun f => (entry.change f).value.apply value) same)

/-- A relative comparison of the actual joint matching maps under the
    specified earlier refinement. -/
def jointFamilyMap : FamilyMap (jointMap source target first) (jointMap source target next) (requestMap step) where
  value := (entry.change step.value).value
  over value := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (value_fits step first.left next.left step.left value) ((entry.change step.value).over value)))
    (Subtype.ext (Prod.ext (value_fits step first.right next.right step.right value) ((entry.change step.value).over value))))

end Matching

section Witness

variable {first next : Roof source target} (step : Refinement first next)

private theorem pulled_left :
    pulledValue source first.earlier.left =
      (rule.input.change step.earlier.value).thenMap (pulledValue source next.earlier.left) :=
  (congrArg (fun f => (rule.input.change f).thenMap source.value) step.earlier.left.symm).trans
    (congrArg (fun map => map.thenMap source.value) (rule.input.change_comp step.earlier.value next.earlier.left))

private theorem moves_base {d : Nat} (point : (rule.input.space first.earlier.apex).At d) :
    (D.change step.earlier.value).apply ((D.space first.earlier.apex).restrict
      ((rule.result.map first.earlier.apex).apply point) CubeSub.weaken) =
    (D.space next.earlier.apex).restrict ((rule.result.map next.earlier.apex).apply
      ((rule.input.change step.earlier.value).apply point)) CubeSub.weaken :=
  ((D.change step.earlier.value).natural ((rule.result.map first.earlier.apex).apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => (D.space next.earlier.apex).restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (rule.result.natural step.earlier.value)))

/-- A strict cap refinement transports the entire coherent request,
    including the original right witness and the computed index. -/
theorem jointLine_natural :
    (jointLine first.earlier first.cap first.witness).thenMap (applyPaths (requestMap step.earlier)) =
      (rule.input.change step.earlier.value).thenMap (jointLine next.earlier next.cap next.witness) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext
      (congrArg (fun value => (entry.family source.old).family.total.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply point) (pulled_left step)))
      (moves_base step point)))
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) step.witness) (moves_base step point))))

end Witness
section ChosenRectification

private abbrev input (roof : Roof source target) := rule.input.space roof.earlier.apex
private abbrev values (roof : Roof source target) := (entry.family roof.earlier.apex).family.total
private abbrev face (roof : Roof source target) := rule.originalArity.face roof.earlier.apex
private abbrev whole (roof : Roof source target) := jointLine roof.earlier roof.cap roof.witness
private abbrev wall (roof : Roof source target) :=
  (rule.boundary.map roof.earlier.apex).thenMap (constant (values roof))

private theorem cap_at (roof : Roof source target) {d : Nat} (point : (input roof).At d) :
    (jointMap source target roof.earlier).apply (roof.cap.value.apply point) =
      (JointTarget source target roof.earlier).restrict ((whole roof).apply point) (CubeSub.close false) := by
  have left := (congrArg (fun map => map.apply point) roof.cap.left).trans
    (restrict_weaken_close ((entry.family source.old).family.total)
      ((pulledValue source roof.earlier.left).apply point) false).symm
  have right := (congrArg (fun map => map.apply point) roof.witness.lower).symm
  have index := (congrArg (fun map => map.apply point) roof.cap.index).trans
    (restrict_weaken_close (D.space roof.earlier.apex) ((rule.result.map roof.earlier.apex).apply point) false).symm
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left index)) (Subtype.ext (Prod.ext right index)))

private theorem wall_at (roof : Roof source target) {d : Nat} (point : (faceContext (face roof)).At d) :
    (jointMap source target roof.earlier).apply ((wall roof).apply point) = (whole roof).apply point.val := by
  let chosen := (rule.boundary.map roof.earlier.apex).apply point
  have over := congrArg (fun map => map.apply point) (joint_wall source target roof.earlier)
  have guard := congrArg (fun map => map.apply point) roof.witness.guard
  exact ((jointMap source target roof.earlier).natural chosen CubeSub.weaken).symm.trans
    ((congrArg (fun pair => (JointTarget source target roof.earlier).restrict pair CubeSub.weaken) over).trans
      (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext guard.symm rfl)))))

private def witnessBox (roof : Roof source target) {d : Nat} (point : (input roof).At d) :
    Box (jointMap source target roof.earlier) d where
  parameter := (whole roof).apply point
  extent := (face roof).extent point
  cap := roof.cap.value.apply point
  side :=
    ⟨(partialAt (face roof) (wall roof) point).value, (partialAt (face roof) (wall roof) point).natural,
      (partialAt (face roof) (wall roof) point).congruent⟩
  capAt := cap_at roof point
  sideAt sub active := (wall_at roof ⟨(input roof).restrict point sub,
    ((face roof).restriction_holds point sub).mpr active⟩).trans ((whole roof).natural point sub).symm
  lower sub active := by
    let guarded : (faceContext (face roof)).At _ :=
      ⟨(input roof).restrict point sub, ((face roof).restriction_holds point sub).mpr active⟩
    exact (restrict_weaken_close (values roof) ((rule.boundary.map roof.earlier.apex).apply guarded) false).trans
      ((congrArg (fun map => map.apply guarded) roof.cap.guard).symm.trans (roof.cap.value.natural point sub).symm)

private theorem fill_at (roof : Roof source target)
    (kan : Kan Cofibrations.original (jointMap source target roof.earlier)) {d : Nat}
    (point : (input roof).At d) :
    (rectifyLine roof.earlier roof.cap roof.witness kan).value point =
      kan.cchmFilling.fill (witnessBox roof point) ((face roof).allows point) := rfl

variable {first next : Roof source target} (step : Refinement first next)

private theorem witnessBox_natural {d : Nat} (point : (input first).At d) :
    (jointFamilyMap step.earlier).mapBox (witnessBox first point) =
      witnessBox next ((rule.input.change step.earlier.value).apply point) := by
  apply Box.ext_components
  · exact congrArg (fun map => map.apply point) (jointLine_natural step)
  · exact (rule.originalArity.face_change step.earlier.value point).symm
  · exact congrArg (fun map => map.apply point) step.cap
  · intro e sub leftActive rightActive
    let reached := (rule.input.change step.earlier.value).apply point
    let before : (faceContext (face first)).At e :=
      ⟨(input first).restrict point sub, ((face first).restriction_holds point sub).mpr leftActive⟩
    let after : (faceContext (face next)).At e :=
      ⟨(input next).restrict reached sub, ((face next).restriction_holds reached sub).mpr rightActive⟩
    have point_eq : (rule.guard.change step.earlier.value).apply before = after :=
      Subtype.ext ((rule.input.change step.earlier.value).natural point sub).symm
    have boundary_eq : (entry.change step.earlier.value).value.apply
        ((rule.boundary.map first.earlier.apex).apply before) = (rule.boundary.map next.earlier.apex).apply after :=
      (congrArg (fun map => map.apply before) (rule.boundary.natural step.earlier.value)).trans
        (congrArg (rule.boundary.map next.earlier.apex).apply point_eq)
    exact ((entry.change step.earlier.value).value.natural ((rule.boundary.map first.earlier.apex).apply before)
      CubeSub.weaken).symm.trans (congrArg (fun value => (values next).restrict value CubeSub.weaken) boundary_eq)

variable (oldKan : Kan Cofibrations.original (jointMap source target first.earlier))
  (nextKan : Kan Cofibrations.original (jointMap source target next.earlier))
  (preserves : (jointFamilyMap step.earlier).Preserves oldKan nextKan)

include preserves in
/-- The full chosen lift, in every exterior dimension, follows the
    original earlier refinement when it preserves the chosen joint Kan. -/
theorem rectifyLine_natural {d : Nat} (point : (input first).At d) :
    (entry.change step.earlier.value).value.apply ((rectifyLine first.earlier first.cap first.witness oldKan).value point) =
      (rectifyLine next.earlier next.cap next.witness nextKan).value ((rule.input.change step.earlier.value).apply point) := by
  rw [fill_at, fill_at]
  exact (FamilyMap.Preserves.filling (jointFamilyMap step.earlier) preserves
    (fun _ => ⟨.literal 0 false, rfl⟩) (witnessBox first point) ((face first).allows point)).trans
      (nextKan.cchmFilling.fill_equal (witnessBox_natural step point) _ _)

/-- The strictly rectified roofs refine along the very same earlier
    arrow, with both original leg triangles. -/
def rectifyRefinement : (After source target).Hom
    (rectifyRoof first.earlier first.cap first.witness oldKan)
    (rectifyRoof next.earlier next.cap next.witness nextKan) where
  value := ⟨step.earlier.value, Map.equal_of_apply_eq fun point =>
    ((entry.change step.earlier.value).value.natural
      ((rectifyLine first.earlier first.cap first.witness oldKan).value point) (CubeSub.close true)).symm.trans
    (congrArg (fun value => (values next).restrict value (CubeSub.close true))
      (rectifyLine_natural step oldKan nextKan preserves point))⟩
  left := Arrow.ext step.earlier.left
  right := Arrow.ext step.earlier.right

theorem rectifyRefinement_earlier :
    SignatureNativePrefixGuardedEndpoints.forgetRefinement source target
      (first := rectifyRoof first.earlier first.cap first.witness oldKan)
      (next := rectifyRoof next.earlier next.cap next.witness nextKan)
      (rectifyRefinement step oldKan nextKan preserves) = step.earlier :=
  Cocycle.Refinement.ext old.Marked rfl

variable (source target)

/-- Chosen joint Kan operations natural under the actual coherent
    refinements yield a strictification functor over the earlier roofs. -/
def rectifyFunctor (chosen : ∀ roof : Roof source target,
    Kan Cofibrations.original (jointMap source target roof.earlier))
    (natural : ∀ {first next : Roof source target} (step : Refinement first next),
      (jointFamilyMap step.earlier).Preserves (chosen first) (chosen next)) :
    Functor (category source target) (After source target) where
  obj roof := rectifyRoof roof.earlier roof.cap roof.witness (chosen roof)
  map step := rectifyRefinement step (chosen _) (chosen _) (natural step)
  map_id _ := by
    apply Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule) guardedMark
    exact Arrow.ext rfl
  map_comp _ _ := by
    apply Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule) guardedMark
    exact Arrow.ext rfl

/-- The two functors to the original earlier roof category agree strictly. -/
theorem rectifyFunctor_forget (chosen : ∀ roof : Roof source target,
    Kan Cofibrations.original (jointMap source target roof.earlier))
    (natural : ∀ {first next : Roof source target} (step : Refinement first next),
      (jointFamilyMap step.earlier).Preserves (chosen first) (chosen next)) :
    (rectifyFunctor source target chosen natural).comp (roofFunctor source target) = forget source target := by
  apply Functor.ext (first := (rectifyFunctor source target chosen natural).comp (roofFunctor source target))
    (next := forget source target) rfl
  apply heq_of_eq
  funext first next step
  exact rectifyRefinement_earlier step (chosen first) (chosen next) (natural step)

end ChosenRectification
end
end NatCubical.Glue.Sections.SignatureNativePrefixCoherentRoofRefinements
