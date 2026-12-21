import CubicalSignatureNativePrefixGuardedEndpointRoofChoices
import CubicalSignatureNativeDependentCellLifts

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeDependentCellLifts (fillLine fillLine_projects fillLine_boundary fillLine_cap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open BrownMappingPaths (paths applyPaths constant endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} (roof : EarlierRoof source target)

private abbrev input := rule.input.space roof.apex
private abbrev result := rule.result.map roof.apex
private abbrev values := (entry.family roof.apex).family.total
private abbrev face := rule.originalArity.face roof.apex

/-- The old apex already carries a guarded cell and preserves its left
    leg strictly. Its right leg may still carry a preservation line. -/
structure LeftCap where
  value : Map (input roof) (values roof)
  index : value.thenMap (entry.family roof.apex).family.projection = result roof
  guard : (rule.includeGuard.map roof.apex).thenMap value = rule.boundary.map roof.apex
  left : value.thenMap (entry.change roof.left).value = pulledValue source roof.left

def leftCap (uniform : UniformFillers (over := legMap source roof.left) Cofibrations.original) : LeftCap roof :=
  let m := liftModel source roof.left uniform
  ⟨m.value, m.over, m.onBoundary, (liftArrow source roof.left uniform).preserves⟩

variable (cap : LeftCap roof)

/-- A complete preservation line in the actual right target, relative
    to the computed index and the transported original guard. -/
structure RightWitness where
  line : Map (input roof) (paths ((entry.family target.old).family.total))
  lower : line.thenMap (endpoint _ false) = cap.value.thenMap (entry.change roof.right).value
  upper : line.thenMap (endpoint _ true) = pulledValue target roof.right
  index : line.thenMap (applyPaths (entry.family target.old).family.projection) =
    ((result roof).thenMap (D.change roof.right)).thenMap (constant _)
  guard : (rule.includeGuard.map roof.apex).thenMap line =
    ((rule.includeGuard.map roof.apex).thenMap (pulledValue target roof.right)).thenMap (constant _)

variable (witness : RightWitness roof cap)

private abbrev indexLine := (result roof).thenMap (constant (D.space roof.apex))
private abbrev leftLine := (pulledValue source roof.left).thenMap (constant ((entry.family source.old).family.total))

private theorem leftFits {d : Nat} (point : (input roof).At d) :
    (D.change roof.left).apply ((indexLine roof).apply point) =
      (entry.family source.old).family.projection.apply ((leftLine roof).apply point) :=
  ((D.change roof.left).natural ((result roof).apply point) CubeSub.weaken).symm.trans
    ((congrArg (fun value => (D.space source.old).restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (pulled_index source roof.left))).trans
        ((entry.family source.old).family.projection.natural ((pulledValue source roof.left).apply point) CubeSub.weaken))

private theorem rightFits {d : Nat} (point : (input roof).At d) :
    (D.change roof.right).apply ((indexLine roof).apply point) =
      (entry.family target.old).family.projection.apply (witness.line.apply point) :=
  ((D.change roof.right).natural ((result roof).apply point) CubeSub.weaken).symm.trans
    (congrArg (fun map => map.apply point) witness.index).symm

/-- Name the single simultaneous path request with stationary left
    output and moving right output. -/
def jointLine : Map (input roof) (paths (JointTarget source target roof)) where
  apply point := ⟨(⟨((leftLine roof).apply point, (indexLine roof).apply point), leftFits roof point⟩,
    ⟨(witness.line.apply point, (indexLine roof).apply point), rightFits roof cap witness point⟩), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((leftLine roof).natural point sub) ((indexLine roof).natural point sub)))
    (Subtype.ext (Prod.ext (witness.line.natural point sub) ((indexLine roof).natural point sub))))

private def nameLine : NamedLine (input roof) (JointTarget source target roof) where
  value point := (jointLine roof cap witness).apply point
  natural := (jointLine roof cap witness).natural
  endpoint side := (jointLine roof cap witness).thenMap (endpoint _ side)
  end_at _ _ := rfl

private theorem starts :
    cap.value.thenMap (jointMap source target roof) = (nameLine roof cap witness).endpoint false := by
  apply Map.equal_of_apply_eq
  intro d point
  have left := (congrArg (fun chart => chart.apply point) cap.left).trans
    (restrict_weaken_close ((entry.family source.old).family.total) ((pulledValue source roof.left).apply point) false).symm
  have right := (congrArg (fun chart => chart.apply point) witness.lower).symm
  have index := (congrArg (fun chart => chart.apply point) cap.index).trans
    (restrict_weaken_close (D.space roof.apex) ((result roof).apply point) false).symm
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left index)) (Subtype.ext (Prod.ext right index)))

private theorem ends :
    (nameLine roof cap witness).endpoint true = jointRequest source target roof := by
  apply Map.equal_of_apply_eq
  intro d point
  have left := restrict_weaken_close ((entry.family source.old).family.total) ((pulledValue source roof.left).apply point) true
  have right := congrArg (fun chart => chart.apply point) witness.upper
  have index := restrict_weaken_close (D.space roof.apex) ((result roof).apply point) true
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left index)) (Subtype.ext (Prod.ext right index)))

private abbrev wall := (rule.boundary.map roof.apex).thenMap (constant (values roof))

private theorem wall_projects {d : Nat} (point : (faceContext (face roof)).At d) :
    (jointMap source target roof).apply ((wall roof).apply point) = (nameLine roof cap witness).value point.val := by
  let chosen := (rule.boundary.map roof.apex).apply point
  let request := (jointRequest source target roof).apply point.val
  have over : (jointMap source target roof).apply chosen = request :=
    congrArg (fun map => map.apply point) (joint_wall source target roof)
  have guard := congrArg (fun map => map.apply point) witness.guard
  exact ((jointMap source target roof).natural chosen CubeSub.weaken).symm.trans
    ((congrArg (fun pair => (JointTarget source target roof).restrict pair CubeSub.weaken) over).trans
      (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext guard.symm rfl)))))

private theorem wall_starts :
    (wall roof).thenMap (endpoint (values roof) false) = (inclusion (face roof)).thenMap cap.value :=
  Map.equal_of_apply_eq fun point =>
    (restrict_weaken_close (values roof) ((rule.boundary.map roof.apex).apply point) false).trans
      (congrArg (fun map => map.apply point) cap.guard).symm

variable (chosen : Kan Cofibrations.original (jointMap source target roof))

/-- Fill the whole right preservation line with the original left leg,
    result index and signed boundary all fixed at the same time. -/
def rectifyLine : NamedLine (input roof) (values roof) :=
  fillLine (face roof) (nameLine roof cap witness) cap.value (wall roof)
    (starts roof cap witness) (wall_projects roof cap witness) (wall_starts roof cap) chosen

theorem rectifyLine_cap : (rectifyLine roof cap witness chosen).endpoint false = cap.value :=
  fillLine_cap _ _ _ _ _ _ _ chosen

theorem rectifyLine_observes {d : Nat} (point : (input roof).At d) :
    (jointMap source target roof).apply ((rectifyLine roof cap witness chosen).value point) =
      (jointLine roof cap witness).apply point :=
  fillLine_projects _ _ _ _ _ _ _ chosen point

private theorem rectified_matches :
    ((rectifyLine roof cap witness chosen).endpoint true).thenMap (jointMap source target roof) =
      jointRequest source target roof := by
  apply Map.equal_of_apply_eq
  intro d point
  let line := rectifyLine roof cap witness chosen
  let J := JointTarget source target roof
  exact (congrArg (jointMap source target roof).apply (line.end_at point true).symm).trans
    (((jointMap source target roof).natural (line.value point) (CubeSub.close true)).symm.trans
      ((congrArg (fun pair => J.restrict pair (CubeSub.close true)) (rectifyLine_observes roof cap witness chosen point)).trans
        (congrArg (fun map => map.apply point) (ends roof cap witness))))

theorem rectifyLine_guard {d : Nat} (point : (faceContext (face roof)).At d) :
    (rectifyLine roof cap witness chosen).value point.val = (wall roof).apply point := by
  let line := rectifyLine roof cap witness chosen
  let restricted : (faceContext (face roof)).At d :=
    ⟨(input roof).restrict point.val CubeSub.identity, ((face roof).restriction_holds point.val CubeSub.identity).mpr point.property⟩
  have named := fillLine_boundary (face roof) (nameLine roof cap witness) cap.value (wall roof)
    (starts roof cap witness) (wall_projects roof cap witness) (wall_starts roof cap) chosen
    point.val (CubeSub.identity : CubeSub d d) point.property
  have same : restricted = point := Subtype.ext ((input roof).identity point.val)
  have identity : (values roof).restrict (line.value point.val) (CubeSub.identity : CubeSub d d).lift = line.value point.val :=
    (congrArg ((values roof).restrict (line.value point.val)) (cube_lift_identity d)).trans ((values roof).identity _)
  exact identity.symm.trans (named.trans (congrArg (wall roof).apply same))

private theorem rectified_boundary :
    (inclusion (face roof)).thenMap ((rectifyLine roof cap witness chosen).endpoint true) =
      rule.boundary.map roof.apex :=
  Map.equal_of_apply_eq fun point =>
    ((rectifyLine roof cap witness chosen).end_at point.val true).symm.trans
      ((congrArg (fun cube => (values roof).restrict cube (CubeSub.close true))
        (rectifyLine_guard roof cap witness chosen point)).trans
        (restrict_weaken_close (values roof) ((rule.boundary.map roof.apex).apply point) true))

def rectifyApex : Apex source target roof where
  value := (rectifyLine roof cap witness chosen).endpoint true
  index := Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.1.val.2)
    (congrArg (fun map => map.apply point) (rectified_matches roof cap witness chosen))
  boundary := rectified_boundary roof cap witness chosen
  left := Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.1.val.1)
    (congrArg (fun map => map.apply point) (rectified_matches roof cap witness chosen))
  right := Map.equal_of_apply_eq fun point => congrArg (fun pair => pair.val.2.val.1)
    (congrArg (fun map => map.apply point) (rectified_matches roof cap witness chosen))

/-- This coherent fixed-roof representative has both old legs unchanged
    as strict arrows, and the chosen lift starts at the original cell. -/
def rectifyRoof : GuardedRoof source target := (rectifyApex roof cap witness chosen).strictRoof

theorem rectifyRoof_earlier : forgetRoof source target (rectifyRoof roof cap witness chosen) = roof :=
  rfl


section WitnessComparison

def Apex.leftCap (cell : Apex source target roof) : LeftCap roof :=
  ⟨cell.value, cell.index, cell.boundary, cell.left⟩

/-- A strict right leg gives the actual constant preservation witness. -/
def Apex.constantWitness (cell : Apex source target roof) : RightWitness roof (cell.leftCap roof) where
  line := (pulledValue target roof.right).thenMap (constant _)
  lower := (Map.equal_of_apply_eq fun point =>
    restrict_weaken_close _ ((pulledValue target roof.right).apply point) false).trans cell.right.symm
  upper := Map.equal_of_apply_eq fun point =>
    restrict_weaken_close _ ((pulledValue target roof.right).apply point) true
  index := (Map.equal_of_apply_eq fun point =>
    ((entry.family target.old).family.projection.natural ((pulledValue target roof.right).apply point) CubeSub.weaken).symm).trans
      (congrArg (fun map => map.thenMap (constant _)) (pulled_index target roof.right).symm)
  guard := rfl

/-- With the actual joint Kan operation, a coherent right-leg witness on a
    strict left cap is inhabited precisely when the same earlier roof
    has a fully strict guarded lift. -/
theorem strict_iff_coherent (kan : Kan Cofibrations.original (jointMap source target roof)) :
    Nonempty {lifted : GuardedRoof source target // forgetRoof source target lifted = roof} ↔
      ∃ (cap : LeftCap roof), Nonempty (RightWitness roof cap) := by
  constructor
  · rintro ⟨⟨lifted, same⟩⟩
    let original := same ▸ Apex.fromStrict lifted
    exact ⟨original.leftCap roof, ⟨original.constantWitness roof⟩⟩
  · rintro ⟨cap, ⟨witness⟩⟩
    exact ⟨⟨rectifyRoof roof cap witness kan, rectifyRoof_earlier roof cap witness kan⟩⟩

end WitnessComparison

section Completion

/-- Complete the actual earlier right leg via its chosen mapping path,
    retaining the original left leg after the marked path projection. -/
def complete : EarlierRoof source target :=
  let path := old.paths roof.right
  ⟨path.apex, old.models.thenDo path.left roof.left, path.right,
    old.composeMarked (old.leftMarked roof.right) roof.cover⟩

/-- The constant graph refines the actual earlier roof to its completion. -/
def completionRefinement : Cocycle.Refinement old.Marked roof (complete roof) :=
  let path := old.paths roof.right
  ⟨path.graph,
    ((old.models.assoc path.graph path.left roof.left).symm.trans
      ((congrArg (fun move => old.models.thenDo move roof.left) path.graph_left).trans
        (old.models.id_then roof.left))),
    path.graph_right⟩

variable (leftUniform : UniformFillers (over := legMap source (complete roof).left) Cofibrations.original)
  (rightWitness : RightWitness (complete roof) (leftCap (complete roof) leftUniform))
  (kan : Kan Cofibrations.original (jointMap source target (complete roof)))

/-- On the chosen completed apex, a relative right witness can be
    represented by an actual strict guarded roof. -/
def completeStrictRoof : GuardedRoof source target :=
  rectifyRoof (complete roof) (leftCap (complete roof) leftUniform) rightWitness kan

theorem completeStrictRoof_earlier :
    forgetRoof source target (completeStrictRoof roof leftUniform rightWitness kan) = complete roof :=
  rfl

end Completion

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
