import CubicalSignatureNativePrefixTestEndpointCorner
import CubicalSignatureNativePrefixStructuralTestRules
import CubicalSignatureNativePrefixVerticalPathTower

namespace NatCubical.Glue.Sections.SignatureNativePrefixDerivedPathArity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper comparison comparison_weak_right)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_test)
open SignatureNativePrefixVerticalPathTower (verticalMove)
open SignatureNativePathInputExactness (Vertical verticalEndpoint verticalEndpoint_over_at verticalConstant
  verticalConstant_endpoint verticalContraction verticalContraction_lower verticalContraction_upper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint constant)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)

universe u

noncomputable section

variable {A : Context.{u}}

abbrev Pair (L R : Object A) := R.project.pullback L.project

abbrev Ends (D : Object A) := Pair D D

/-- Both ends of a whole vertical line in their literal common fibre. -/
def observe (D : Object A) : Map (Vertical D.project) (Ends D) where
  apply point := ⟨((verticalEndpoint D.project false).apply point, (verticalEndpoint D.project true).apply point),
    (verticalEndpoint_over_at D.project point true).trans (verticalEndpoint_over_at D.project point false).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((verticalEndpoint D.project false).natural point sub)
    ((verticalEndpoint D.project true).natural point sub))

private def stationaryEnd (D : Object A) : Map (Ends D) (relativeEnds D.project) where
  apply point := ⟨A.restrict (D.project.apply point.val.1) CubeSub.weaken,
    fun side => if side then point.val.2 else point.val.1, fun side => by
      cases side
      · exact (restrict_weaken_close A (D.project.apply point.val.1) false).symm
      · exact point.property.trans (restrict_weaken_close A (D.project.apply point.val.1) true).symm⟩
  natural point sub := RelativeEnds.ext D.project
    ((restrict_weaken_lift A (D.project.apply point.val.1) sub).trans
      (congrArg (fun base => A.restrict base CubeSub.weaken) (D.project.natural point.val.1 sub)))
    (funext fun side => by cases side <;> rfl)

variable (D : Object A)

private abbrev M := (relativeEndsMap D.project).pullback (stationaryEnd D)

private def relativeChart : Iso (Vertical D.project) (M D) where
  forward := ⟨fun point => ⟨((observe D).apply point, point.val.2), RelativeEnds.ext D.project
    (point.property.trans (congrArg (fun base => A.restrict base CubeSub.weaken)
      (verticalEndpoint_over_at D.project point false)).symm)
    (funext fun side => by cases side <;> rfl)⟩,
    fun point sub => Subtype.ext (Prod.ext ((observe D).natural point sub) rfl)⟩
  backward := ⟨fun point => ⟨(D.project.apply point.val.1.val.1, point.val.2), congrArg RelativeEnds.named point.property⟩,
    fun point sub => Subtype.ext (Prod.ext (D.project.natural point.val.1.val.1 sub) rfl)⟩
  backward_forward point := Subtype.ext (Prod.ext (verticalEndpoint_over_at D.project point false) rfl)
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (congrArg (fun name => name.point false) point.property)
    (congrArg (fun name => name.point true) point.property))) rfl)

/-- The joint endpoint observation of a stationary path is a test
    fibration when its original index projection is a test fibration. -/
theorem observe_fibration {test : Tests.{u}} (lifting : TestLifting test) (proper : RightProper test)
    (fib : test.relative D.project) : test.relative (observe D) := by
  let chart := relativeChart D
  let projected := (relativeEndsMap D.project).pullbackProjection (stationaryEnd D)
  have testProjection : test.relative projected :=
    proper.baseFib _ _ (relativeEnds_test lifting D.project fib)
  apply (lifting.relative_iff _).mpr
  intro S T boundary mono weak specified goal square
  have same : (specified.thenMap chart.forward).thenMap projected = boundary.thenMap goal := square
  obtain ⟨found, onBorder, overBase⟩ :=
    (lifting.relative_iff projected).mp testProjection boundary mono weak (specified.thenMap chart.forward) goal same
  refine ⟨found.thenMap chart.backward, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg chart.backward.apply (congrArg (fun (map : Map S (M D)) => map.apply point) onBorder)).trans
        (chart.backward_forward (specified.apply point))
  · exact Map.equal_of_apply_eq fun point =>
      ((congrArg (fun p => p.val.1) (chart.forward_backward (found.apply point))).trans
        (congrArg (fun map => map.apply point) overBase))

private def pairMove {L R L' R' : Object A} (left : Move L L') (right : Move R R') :
    Map (Pair L R) (Pair L' R') :=
  comparison L.project R.project L'.project R'.project left.val right.val (Map.identityMap A)
    left.property.symm right.property.symm

private theorem observe_move {D D' : Object A} (common : Move D D') :
    (verticalMove common).thenMap (observe D') = (observe D).thenMap (pairMove common common) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (common.val.natural point.val.2 (CubeSub.close false)) (common.val.natural point.val.2 (CubeSub.close true)))

section Cospan

variable {L R D L' R' D' : Object A} (l : Move L D) (r : Move R D)

def request : Map (Pair L R) (Ends D) where
  apply point := ⟨(r.val.apply point.val.2, l.val.apply point.val.1),
    (congrArg (fun map => map.apply point.val.1) l.property).trans
      (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) r.property).symm)⟩
  natural point sub := Subtype.ext (Prod.ext (r.val.natural point.val.2 sub) (l.val.natural point.val.1 sub))

/-- The original two operand values and a complete common-coordinate
    line over the same fixed result index. -/
def WithPath : Context.{u} := (observe D).pullback (request l r)

def withPathObject : Object A :=
  ⟨WithPath l r, ((observe D).pullbackProjection (request l r)).thenMap
    ((R.project.pullbackProjection L.project).thenMap L.project)⟩

variable (l' : Move L' D') (r' : Move R' D')
  (moveL : Move L L') (moveR : Move R R') (moveD : Move D D')
  (left_eq : l.thenDo moveD = moveL.thenDo l') (right_eq : r.thenDo moveD = moveR.thenDo r')

include left_eq right_eq in
private theorem request_move :
    (request l r).thenMap (pairMove moveD moveD) = (pairMove moveL moveR).thenMap (request l' r') :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun arrow : Move R D' => arrow.val.apply point.val.2) right_eq)
    (congrArg (fun arrow : Move L D' => arrow.val.apply point.val.1) left_eq))

/-- Apply actual slice comparisons to both operands and the entire
    common line, without recomputing any chosen transport. -/
def map : Move (withPathObject l r) (withPathObject l' r') :=
  ⟨comparison (request l r) (observe D) (request l' r') (observe D') (pairMove moveL moveR) (verticalMove moveD)
    (pairMove moveD moveD) (request_move l r l' r' moveL moveR moveD left_eq right_eq) (observe_move moveD).symm,
    Map.equal_of_apply_eq fun point => congrArg (fun arrow => arrow.apply point.val.1.val.1) moveL.property⟩

open SignatureNativePrefixLoopPairLifting (Mono) in
/-- Moving the original pair and its complete path is monic when the
    three actual underlying carrier maps are monic. -/
theorem map_mono (leftMono : Mono moveL.val) (rightMono : Mono moveR.val) (commonMono : Mono moveD.val) :
    Mono (map l r l' r' moveL moveR moveD left_eq right_eq).val := by
  intro d first next same
  have left : first.val.1.val.1 = next.val.1.val.1 :=
    leftMono d (congrArg (fun read => read.val.1.val.1) same)
  have right : first.val.1.val.2 = next.val.1.val.2 :=
    rightMono d (congrArg (fun read => read.val.1.val.2) same)
  have base : first.val.2.val.1 = next.val.2.val.1 :=
    congrArg (fun read => read.val.2.val.1) same
  have line : first.val.2.val.2 = next.val.2.val.2 :=
    commonMono (d+1) (congrArg (fun read => read.val.2.val.2) same)
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left right)) (Subtype.ext (Prod.ext base line)))

section Test

variable {test : Tests.{u}} (homotopy : Laws test) (proper : RightProper test) (lifting : TestLifting test)

include homotopy in
theorem vertical_endpoint_weak (X : Object A) : test.weak (verticalEndpoint X.project false) :=
  homotopy.inverseWeak _ _ (
    (verticalContraction_lower X.project) ▸ (homotopy.sameCylinder (verticalContraction X.project)).mpr
      ((verticalContraction_upper X.project).symm ▸ homotopy.identity (Vertical X.project)))
    ((verticalConstant_endpoint X.project false).symm ▸ homotopy.identity X.total)

include homotopy proper in
theorem vertical_weak {X Y : Object A} (move : Move X Y) (weak : test.weak move.val) :
    test.weak (verticalMove move) := by
  have complete : (verticalMove move).thenMap (verticalEndpoint Y.project false) =
      (verticalEndpoint X.project false).thenMap move.val :=
    Map.equal_of_apply_eq fun point => move.val.natural point.val.2 (CubeSub.close false)
  exact proper.cancelRight _ _ (vertical_endpoint_weak homotopy Y)
    (complete.symm ▸ proper.compose _ _ (vertical_endpoint_weak homotopy X) weak)

include homotopy proper in
private theorem pair_weak {X Y X' Y' : Object A} (left : Move X X') (right : Move Y Y')
    (oldFib : test.relative Y.project) (newFib : test.relative Y'.project)
    (weakLeft : test.weak left.val) (weakRight : test.weak right.val) : test.weak (pairMove left right) :=
  comparison_weak_right homotopy proper X.project Y.project X'.project Y'.project left.val right.val (Map.identityMap A)
    left.property.symm right.property.symm oldFib newFib weakLeft weakRight (homotopy.identity A)

include homotopy proper lifting in
/-- The whole relative homotopy pullback is invariant under weak maps
    on the three actual inputs with right and common objects fibrant
    in their fixed slice. Neither endpoint expression must be fibrant. -/
theorem path_weak
    (rightOld : test.relative R.project) (rightNew : test.relative R'.project)
    (baseOld : test.relative D.project) (baseNew : test.relative D'.project)
    (weakLeft : test.weak moveL.val) (weakRight : test.weak moveR.val) (weakCommon : test.weak moveD.val) :
    test.weak (map l r l' r' moveL moveR moveD left_eq right_eq).val :=
  comparison_weak_right homotopy proper (request l r) (observe D) (request l' r') (observe D')
    (pairMove moveL moveR) (verticalMove moveD) (pairMove moveD moveD)
    (request_move l r l' r' moveL moveR moveD left_eq right_eq) (observe_move moveD).symm
    (observe_fibration D lifting proper baseOld) (observe_fibration D' lifting proper baseNew)
    (pair_weak homotopy proper moveL moveR rightOld rightNew weakLeft weakRight)
    (vertical_weak homotopy proper moveD weakCommon)
    (pair_weak homotopy proper moveD moveD baseOld baseNew weakCommon weakCommon)

end Test
end Cospan
end
end NatCubical.Glue.Sections.SignatureNativePrefixDerivedPathArity
