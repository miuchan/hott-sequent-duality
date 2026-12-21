import CubicalSignatureNativePointwiseWholePathKan
import CubicalSignatureNativePointwiseKanPullback
import CubicalSignatureNativeStationaryJointPathAction

namespace NatCubical.Glue.Sections.SignatureNativePointwiseAnchoredPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant constant_endpoint)
open CubicalMaps (Iso)
open SignatureNativeStationaryJointPath (Total project exterior)

universe u

noncomputable section

variable {E Q A : Context.{u}} (over : Map E Q) (arity : Map Q A)

abbrev input := over.thenMap arity

private abbrev intoProfile : FamilyMap (input over arity) arity (Map.identityMap A) := ⟨over, fun _ => rfl⟩

private abbrev common := SignatureNativePointwiseWholePathKan.mapFamily (input over arity) (intoProfile over arity)
private abbrev constantBase := SignatureNativePointwiseWholePathKan.constantFamily arity
private abbrev product := SignatureNativePointwiseKanPullback.Carrier (constantBase arity) (common over arity)
private abbrev projectProduct := SignatureNativePointwiseKanPullback.over (constantBase arity) (common over arity)

private def pack : Map (Total over) (product over arity) where
  apply point := ⟨(over.apply point.val.1, point.val.2), congrArg (fun value => value.val.2) point.property⟩
  natural point sub := Subtype.ext (Prod.ext (over.natural point.val.1 sub) rfl)

private def unpack : Map (product over arity) (Total over) where
  apply point := by
    have reads := (over.natural point.val.2 (CubeSub.close false)).symm.trans
      ((congrArg (fun value => Q.restrict value (CubeSub.close false)) point.property).trans
        (restrict_weaken_close Q point.val.1 false))
    exact ⟨(E.restrict point.val.2 (CubeSub.close false), point.val.2), Subtype.ext (Prod.ext rfl
      (point.property.trans (congrArg (fun value => Q.restrict value CubeSub.weaken) reads.symm)))⟩
  natural point sub := by
    apply Subtype.ext
    apply Prod.ext
    · change E.restrict (E.restrict point.val.2 (CubeSub.close false)) sub =
        E.restrict (E.restrict point.val.2 sub.lift) (CubeSub.close false)
      exact Box.end_restrict point.val.2 sub false
    · rfl

private def chart : Iso (Total over) (product over arity) where
  forward := pack over arity
  backward := unpack over arity
  backward_forward point := Subtype.ext (Prod.ext (congrArg (fun value => value.val.1) point.property) rfl)
  forward_backward point := Subtype.ext (Prod.ext ((over.natural point.val.2 (CubeSub.close false)).symm.trans
    ((congrArg (fun value => Q.restrict value (CubeSub.close false)) point.property).trans
      (restrict_weaken_close Q point.val.1 false))) rfl)

private def intoProduct : FamilyMap (project over arity) (projectProduct over arity) (Map.identityMap A) :=
  ⟨(chart over arity).forward, fun _ => rfl⟩

private def lifts : (intoProduct over arity).Lift where
  lift _ value _ := (chart over arity).backward.apply value
  lift_parameter _ value reads :=
    ((intoProduct over arity).over ((chart over arity).backward.apply value)).symm.trans
      ((congrArg (projectProduct over arity).apply ((chart over arity).forward_backward value)).trans reads)
  lift_value _ value _ := (chart over arity).forward_backward value
  ext _ same := ((chart over arity).backward_forward _).symm.trans
    ((congrArg (chart over arity).backward.apply same).trans ((chart over arity).backward_forward _))

variable (old : Kan Cofibrations.original (input over arity)) (base : Kan Cofibrations.original arity)
  (keeps : (intoProfile over arity).Preserves old base)

private abbrev productKan := SignatureNativePointwiseKanPullback.chosen (constantBase arity) (common over arity) base
  (SignatureNativePointwiseWholePathKan.chosen (input over arity) old) (SignatureNativePointwiseWholePathKan.chosen arity base)
  (SignatureNativePointwiseWholePathKan.constant_preserves arity base)
  (SignatureNativePointwiseWholePathKan.map_preserves (input over arity) (intoProfile over arity) keeps)

/-- Choose stationary-path composition from the actual input operation,
    holding the entire augmented profile constant in the path clock. -/
def chosen : Kan Cofibrations.original (project over arity) :=
  (lifts over arity).liftKan (productKan over arity old base keeps)

abbrev trajectory : FamilyMap (project over arity) (applyPaths (input over arity)) (constant A) :=
  (intoProduct over arity).thenFamily
    (SignatureNativePointwiseKanPullback.nextLeg (constantBase arity) (common over arity))

theorem trajectory_preserves : (trajectory over arity).Preserves (chosen over arity old base keeps)
    (SignatureNativePointwiseWholePathKan.chosen (input over arity) old) :=
  FamilyMap.Preserves.thenFamily ((lifts over arity).liftKan_preserves (productKan over arity old base keeps))
    (SignatureNativePointwiseKanPullback.next_preserves (constantBase arity) (common over arity) base
      (SignatureNativePointwiseWholePathKan.chosen (input over arity) old) (SignatureNativePointwiseWholePathKan.chosen arity base)
      (SignatureNativePointwiseWholePathKan.constant_preserves arity base)
      (SignatureNativePointwiseWholePathKan.map_preserves (input over arity) (intoProfile over arity) keeps))

theorem endpoint_reads (side : Bool) {d : Nat} (point : (Total over).At d) :
    (exterior over arity side).value.apply point = (endpoint E side).apply ((trajectory over arity).value.apply point) := by
  cases side
  · exact (congrArg (fun value => value.val.1) point.property).symm
  · rfl

private theorem endpoint_box (side : Bool) {d : Nat} (box : Box (project over arity) d) :
    (SignatureNativePointwiseWholePathKan.evaluate (input over arity) side).mapBox ((trajectory over arity).mapBox box) =
      (exterior over arity side).mapBox box :=
  Box.ext_components (congrArg (fun move => move.apply box.parameter) (constant_endpoint A side)) rfl
    (endpoint_reads over arity side box.cap).symm
    (fun sub active _ => (endpoint_reads over arity side (box.side.value sub active)).symm)

/-- Both evaluations preserve the very same original operation on the
    input display, without replacing it by a composed Kan operation. -/
theorem evaluate_preserves (side : Bool) : (exterior over arity side).Preserves (chosen over arity old base keeps) old := by
  intro d box ok
  exact (endpoint_reads over arity side _).trans ((congrArg (endpoint E side).apply
    (trajectory_preserves over arity old base keeps box ok)).trans
    ((SignatureNativePointwiseWholePathKan.evaluate_preserves (input over arity) old side
      ((trajectory over arity).mapBox box) ok).trans (old.compose_equal (endpoint_box over arity side box) _ _)))

private theorem trace_ext {d : Nat} {one two : (Total over).At d} (same : one.val.2 = two.val.2) : one = two :=
  Subtype.ext (Prod.ext ((congrArg (fun value => value.val.1) one.property).symm.trans
    ((congrArg (fun value => E.restrict value (CubeSub.close false)) same).trans
      (congrArg (fun value => value.val.1) two.property))) same)

def constantFamily : FamilyMap (input over arity) (project over arity) (Map.identityMap A) :=
  ⟨SignatureNativeJointMappingPathFactorization.graph (FamilyMap.identityFamily over), fun _ => rfl⟩

theorem constant_preserves : (constantFamily over arity).Preserves old (chosen over arity old base keeps) := by
  intro d box ok
  apply trace_ext over
  have sameBox : (trajectory over arity).mapBox ((constantFamily over arity).mapBox box) =
      (SignatureNativePointwiseWholePathKan.constantFamily (input over arity)).mapBox box :=
    Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)
  exact (SignatureNativePointwiseWholePathKan.constant_preserves (input over arity) old box ok).trans
    (((SignatureNativePointwiseWholePathKan.chosen (input over arity) old).compose_equal sameBox.symm ok ok).trans
      (trajectory_preserves over arity old base keeps ((constantFamily over arity).mapBox box) ok).symm)

theorem constant_evaluate_false : (constantFamily over arity).value.thenMap (exterior over arity false).value =
    Map.identityMap E := rfl

theorem identity_evaluate_constant (arity : Map E A) :
    (exterior (Map.identityMap E) arity false).value.thenMap (constantFamily (Map.identityMap E) arity).value =
      Map.identityMap (Total (Map.identityMap E)) :=
  Map.equal_of_apply_eq fun point => trace_ext (Map.identityMap E)
    ((congrArg (fun value => value.val.2) point.property).symm)

section Action

variable {F T B : Context.{u}} (next : Map F T) (nextArity : Map T B) {baseMove : Map A B}
  (index : FamilyMap arity nextArity baseMove) (move : FamilyMap over next index.value)

abbrev inputMove : FamilyMap (input over arity) (input next nextArity) baseMove :=
  DependentSum.changeFamily index move

def mapFamily : FamilyMap (project over arity) (project next nextArity) baseMove where
  value := SignatureNativeStationaryJointPath.action move
  over point := (congrArg nextArity.apply (move.over point.val.1)).trans (index.over (over.apply point.val.1))

private theorem mapBox_trajectory {d : Nat} (box : Box (project over arity) d) :
    (trajectory next nextArity).mapBox ((mapFamily over arity next nextArity index move).mapBox box) =
      (SignatureNativePointwiseWholePathKan.mapFamily (input over arity)
        (inputMove over arity next nextArity index move)).mapBox ((trajectory over arity).mapBox box) :=
  Box.ext_components (baseMove.natural box.parameter CubeSub.weaken) rfl rfl (fun _ _ _ => rfl)

variable (nextOld : Kan Cofibrations.original (input next nextArity)) (nextBase : Kan Cofibrations.original nextArity)
  (nextKeeps : (intoProfile next nextArity).Preserves nextOld nextBase)

/-- Preserving the input operations is enough for an augmented-profile
    map to preserve the actual chosen operation on its path object. -/
theorem map_preserves (preserves : (inputMove over arity next nextArity index move).Preserves old nextOld) :
    (mapFamily over arity next nextArity index move).Preserves (chosen over arity old base keeps)
      (chosen next nextArity nextOld nextBase nextKeeps) := by
  intro d box ok
  apply trace_ext next
  have reads := congrArg move.value.apply (trajectory_preserves over arity old base keeps box ok)
  have carries := SignatureNativePointwiseWholePathKan.map_preserves (input over arity)
    (inputMove over arity next nextArity index move) preserves ((trajectory over arity).mapBox box) ok
  have sameBox := (SignatureNativePointwiseWholePathKan.chosen (input next nextArity) nextOld).compose_equal
    (mapBox_trajectory over arity next nextArity index move box).symm ok ok
  exact reads.trans (carries.trans (sameBox.trans
    (trajectory_preserves next nextArity nextOld nextBase nextKeeps ((mapFamily over arity next nextArity index move).mapBox box) ok).symm))

end Action

end
end NatCubical.Glue.Sections.SignatureNativePointwiseAnchoredPath
