import CubicalSignatureNativePrefixDerivedArityReplacement

namespace NatCubical.Glue.Sections.SignatureNativePrefixDerivedArityBrown

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixDerivedPathArity (Pair Ends WithPath observe request observe_fibration)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixSliceTestHomotopies (Laws overMap pullMap pull_weak)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePathInputExactness (Vertical verticalEndpoint verticalEndpoint_over_at verticalConstant
  verticalConstant_endpoint verticalContraction verticalContraction_lower verticalContraction_upper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint constant)

universe u

noncomputable section

variable {A : Context.{u}} {L R D : Object A} (r : Move R D)

abbrev Brown := (verticalEndpoint D.project false).pullback r.val

private abbrev retract := (verticalEndpoint D.project false).pullbackProjection r.val

def graph : Map R.total (Brown r) where
  apply point := ⟨(point, (verticalConstant D.project).apply (r.val.apply point)),
    congrArg (fun map => map.apply (r.val.apply point)) (verticalConstant_endpoint D.project false)⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    (((verticalConstant D.project).natural (r.val.apply point) sub).trans
      (congrArg (verticalConstant D.project).apply (r.val.natural point sub))))

def right : Map (Brown r) D.total :=
  ((verticalEndpoint D.project false).pullbackForget r.val).thenMap (verticalEndpoint D.project true)

theorem graph_reads : (graph r).thenMap (right r) = r.val :=
  Map.equal_of_apply_eq fun point =>
     congrArg (fun map => map.apply (r.val.apply point)) (verticalConstant_endpoint D.project true)

private theorem lowerKeeps {d : Nat} (line : (Vertical D.project).At d) :
    (verticalEndpoint D.project false).apply ((verticalContraction D.project).line line) =
      D.total.restrict ((verticalEndpoint D.project false).apply line) CubeSub.weaken :=
  (D.total.compose line.val.2 (Connection.diagonal d) (CubeSub.close false)).trans
    ((D.total.congruent line.val.2 Connection.diagonal_lower).trans
      (D.total.compose line.val.2 (CubeSub.close false) CubeSub.weaken).symm)

private def contraction : RelativeMapHomotopy ((retract r).thenMap R.project) ((retract r).thenMap R.project) where
  line point := ⟨(R.total.restrict point.val.1 CubeSub.weaken, (verticalContraction D.project).line point.val.2),
    (lowerKeeps (D := D) point.val.2).trans
      ((congrArg (fun base => D.total.restrict base CubeSub.weaken) point.property).trans
        (r.val.natural point.val.1 CubeSub.weaken))⟩
  lineAt point := (R.project.natural point.val.1 CubeSub.weaken).symm
  natural point sub := Subtype.ext (Prod.ext (restrict_weaken_lift R.total point.val.1 sub)
    ((verticalContraction D.project).natural point.val.2 sub))

private theorem contraction_lower : ((contraction r).atEnd false).value = (retract r).thenMap (graph r) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (restrict_weaken_close R.total point.val.1 false)
    ((congrArg (fun map => map.apply point.val.2) (verticalContraction_lower D.project)).trans
      (congrArg (verticalConstant D.project).apply point.property)))

private theorem contraction_upper : ((contraction r).atEnd true).value = Map.identityMap (Brown r) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (restrict_weaken_close R.total point.val.1 true)
    (congrArg (fun map => map.apply point.val.2) (verticalContraction_upper D.project)))

theorem graph_weak {test : Tests.{u}} (law : Laws test) : test.weak (graph r) := by
  have retracted : (graph r).thenMap (retract r) = Map.identityMap R.total :=
    Map.equal_of_apply_eq fun _ => rfl
  have contracted := (law.sameCylinder (contraction r)).mpr
    ((contraction_upper r).symm ▸ law.identity (Brown r))
  exact law.inverseWeak (graph r) (retract r) (retracted.symm ▸ law.identity R.total)
    (contraction_lower r ▸ contracted)

theorem retract_weak {test : Tests.{u}} (law : Laws test) (model : Model test) : test.weak (retract r) := by
  have read : (graph r).thenMap (retract r) = Map.identityMap R.total := Map.equal_of_apply_eq fun _ => rfl
  exact model.cancelLeft _ _ (graph_weak r law) (read.symm ▸ law.identity R.total)

private def endpointRequest : Map (Pair R D) (Ends D) where
  apply point := ⟨(r.val.apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) r.property).symm⟩
  natural point sub := Subtype.ext (Prod.ext (r.val.natural point.val.1 sub) rfl)

private abbrev fullMatching := (observe D).pullback (endpointRequest r)

private def chart : Iso (Brown r) (fullMatching r) where
  forward := ⟨fun point => ⟨(⟨(point.val.1, (verticalEndpoint D.project true).apply point.val.2),
      (verticalEndpoint_over_at D.project point.val.2 true).trans
        ((verticalEndpoint_over_at D.project point.val.2 false).symm.trans
          ((congrArg D.project.apply point.property).trans (congrArg (fun map => map.apply point.val.1) r.property)))⟩,
      point.val.2), Subtype.ext (Prod.ext point.property rfl)⟩, fun point sub =>
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ((verticalEndpoint D.project true).natural point.val.2 sub))) rfl)⟩
  backward := ⟨fun point => ⟨(point.val.1.val.1, point.val.2), congrArg (fun p => p.val.1) point.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl (congrArg (fun p => p.val.2) point.property))) rfl)

theorem right_fibration {test : Tests.{u}} (lifting : TestLifting test) (proper : RightProper test) (model : Model test)
    (leftFib : test.relative R.project) (commonFib : test.relative D.project) :
    test.relative (right r) := by
  let middle := (observe D).pullbackProjection (endpointRequest r)
  let second := D.project.pullbackForget R.project
  have middleFib : test.relative middle := proper.baseFib _ _ (observe_fibration D lifting proper commonFib)
  have secondFib : test.relative second := by
    have swapped := proper.baseFib R.project D.project leftFib
    apply (lifting.relative_iff second).mpr
    intro K Q boundary mono weak specified target square
    let swapTo : Map (Pair R D) (Pair D R) := ⟨fun p => ⟨(p.val.2, p.val.1), p.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
    let swapBack : Map (Pair D R) (Pair R D) := ⟨fun p => ⟨(p.val.2, p.val.1), p.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
    obtain ⟨lift, onBoundary, onTarget⟩ := (lifting.relative_iff _).mp swapped boundary mono weak
      (specified.thenMap swapTo) target square
    exact ⟨lift.thenMap swapBack, congrArg (fun map => map.thenMap swapBack) onBoundary, onTarget⟩
  have composed : test.relative (middle.thenMap second) := model.relative_comp _ _ middleFib secondFib
  apply (lifting.relative_iff _).mpr
  intro S T boundary mono weak specified target square
  obtain ⟨lift, onBoundary, onTarget⟩ := (lifting.relative_iff (middle.thenMap second)).mp composed boundary mono weak
    (specified.thenMap (chart r).forward) target square
  refine ⟨lift.thenMap (chart r).backward, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (chart r).backward.apply (congrArg (fun (map : Map S (fullMatching r)) => map.apply point) onBoundary)).trans
        ((chart r).backward_forward (specified.apply point))
  · exact Map.equal_of_apply_eq fun point =>
      ((congrArg (fun p => p.val.1.val.2) ((chart r).forward_backward (lift.apply point))).trans
        (congrArg (fun map => map.apply point) onTarget))

section Arity

variable (l : Move L D)

private def pathIso : Iso ((right r).pullback l.val) (WithPath l r) where
  forward := ⟨fun point => ⟨(⟨(point.val.1, point.val.2.val.1),
      (congrArg (fun map => map.apply point.val.2.val.1) r.property).symm.trans
        ((congrArg D.project.apply point.val.2.property.symm).trans
          ((verticalEndpoint_over_at D.project point.val.2.val.2 false).trans
            ((verticalEndpoint_over_at D.project point.val.2.val.2 true).symm.trans
              ((congrArg D.project.apply point.property).trans
                (congrArg (fun map => map.apply point.val.1) l.property)))))⟩,
      point.val.2.val.2), Subtype.ext (Prod.ext point.val.2.property point.property)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.1.val.1, ⟨(point.val.1.val.2, point.val.2),
      congrArg (fun p => p.val.1) point.property⟩), congrArg (fun p => p.val.2) point.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  forward_backward _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

/-- The canonical inclusion keeps the two original operands and their
    stationary common witness. The witness calculation is literal. -/
def strictInclusion : Map (r.val.pullback l.val) (WithPath l r) :=
  (pullMap l.val ⟨graph r, graph_reads r⟩).thenMap (pathIso r l).forward

/-- In the actual test slice the original strict pullback along a
    right fibration computes the derived whole-path arity. This
    uses the Brown path graph, not a chosen original-face Kan filler. -/
theorem include_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (lifting : TestLifting test) (model : Model test)
    (rightFib : test.relative r.val) (commonFib : test.relative D.project) :
    test.weak (strictInclusion r l) := by
  let factor := pathIso r l
  have backwards : factor.forward.thenMap factor.backward = Map.identityMap _ := Map.equal_of_apply_eq factor.backward_forward
  have forwards : factor.backward.thenMap factor.forward = Map.identityMap _ := Map.equal_of_apply_eq factor.forward_backward
  have weakIso : test.weak factor.forward := laws.inverseWeak factor.forward factor.backward
    (backwards.symm ▸ laws.identity _) (forwards.symm ▸ laws.identity _)
  have leftFib : test.relative R.project := r.property ▸ model.relative_comp _ _ rightFib commonFib
  exact proper.compose _ _ (pull_weak laws ⟨graph r, graph_reads r⟩ rightFib
    (right_fibration r lifting proper model leftFib commonFib) (graph_weak r laws) l.val) weakIso

section Natural

variable {L' R' D' : Object A} (l' : Move L' D') (r' : Move R' D')
  (moveL : Move L L') (moveR : Move R R') (moveD : Move D D')
  (left_eq : l.thenDo moveD = moveL.thenDo l') (right_eq : r.thenDo moveD = moveR.thenDo r')

/-- The actual change of strict compatibility uses its unchanged two
    operand coordinates and the given common comparison. -/
def strictMove : Map (r.val.pullback l.val) (r'.val.pullback l'.val) :=
  SignatureNativePrefixCompatibleTestArity.comparison l.val r.val l'.val r'.val moveL.val moveR.val moveD.val
    (congrArg Subtype.val left_eq) (congrArg Subtype.val right_eq)

/-- The strict-to-whole-path comparison is genuinely natural on
    arbitrary raw cospan maps, independently of any fibrating choices. -/
theorem inclusion_natural :
    (strictMove r l l' r' moveL moveR moveD left_eq right_eq).thenMap (strictInclusion r' l') =
      (strictInclusion r l).thenMap
        (SignatureNativePrefixDerivedPathArity.map l r l' r' moveL moveR moveD left_eq right_eq).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := r.val.apply point.val.2
  have landed : r'.val.apply (moveR.val.apply point.val.2) = moveD.val.apply original :=
    (congrArg (fun (arrow : Move R D') => arrow.val.apply point.val.2) right_eq).symm
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    ((congrArg D'.project.apply landed).trans (congrArg (fun m => m.apply original) moveD.property))
    ((congrArg (fun named => D'.total.restrict named CubeSub.weaken) landed).trans
      (moveD.val.natural original CubeSub.weaken)))))

end Natural
end Arity
end
end NatCubical.Glue.Sections.SignatureNativePrefixDerivedArityBrown
