import CubicalSignatureNativeRecursiveEvaluationObstruction

namespace NatCubical.Glue.Sections.SignatureNativeDiagonalOperationLoops

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Signature Algebra)
open SignatureNativeRecursiveAlgebraMapSpaces (CarrierMaps OperationMaps StrictMaps sourceOperation targetOperation)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction CoherentMaps constantWitness guardRestriction
  source_guard request)
open SignatureNativeGuardRelativeStrictification (evaluatePair diagonal pathEnds verticalIdentity
  verticalIdentity_ends coherentChart)
open SignatureNativePrefixLoopPairLifting (LiftsMonos PairLifts restrictionLifts)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_liftsMonos)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixAttachmentTestMaps (contraction_weak pullback_lifts)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEndsMap)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (action : GuardedAction theory) (source target : Algebra theory)

abbrev Diagonal := ∀ {d : Nat} (cube : (CarrierMaps source target).At d),
  (sourceOperation source target).apply cube = (targetOperation action.input source target).apply cube

variable (agrees : Diagonal action source target)

/-- Guard-relative loops retain their original operation-map base
    and the entire original stationary guard along the loop. -/
abbrev Loops := (pathEnds source target).pullback (diagonal source target)

abbrev loopProjection : Map (Loops source target) (OperationMaps source target) :=
  (pathEnds source target).pullbackProjection (diagonal source target)

def identities : Map (OperationMaps source target) (Loops source target) :=
  ⟨fun point => ⟨(point, (verticalIdentity source target).apply point),
    congrArg (fun map => map.apply point) (verticalIdentity_ends source target)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((verticalIdentity source target).natural point sub))⟩

abbrev EvaluatedLoops := (loopProjection source target).pullback (sourceOperation source target)

abbrev evaluatedProjection : Map (EvaluatedLoops source target) (CarrierMaps source target) :=
  (loopProjection source target).pullbackProjection (sourceOperation source target)

def evaluatedIdentities : Map (CarrierMaps source target) (EvaluatedLoops source target) :=
  ⟨fun cube => ⟨(cube, (identities source target).apply ((sourceOperation source target).apply cube)), rfl⟩,
    fun cube sub => Subtype.ext (Prod.ext rfl (((identities source target).natural
      ((sourceOperation source target).apply cube) sub).trans
        (congrArg (identities source target).apply ((sourceOperation source target).natural cube sub))))⟩

def strictIso : Iso (StrictMaps action.input source target) (CarrierMaps source target) where
  forward := SignatureNativeRecursiveAlgebraMapSpaces.forget action.input source target
  backward := ⟨fun cube => ⟨cube, agrees cube⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

include agrees in
theorem evaluation_diagonal : evaluatePair action source target =
    (sourceOperation source target).thenMap (diagonal source target) :=
  Map.equal_of_apply_eq fun cube => Subtype.ext (Prod.ext rfl (agrees cube).symm)

private def throughDiagonal :
    Iso ((evaluatePair action source target).pullback (pathEnds source target)) (EvaluatedLoops source target) where
  forward := ⟨fun point => ⟨(point.val.2, ⟨((sourceOperation source target).apply point.val.2, point.val.1),
    point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (evaluation_diagonal action source target agrees))⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ((sourceOperation source target).natural point.val.2 sub) rfl)))⟩
  backward := ⟨fun point => ⟨(point.val.2.val.2, point.val.1),
    (congrArg (fun map => map.apply point.val.1) (evaluation_diagonal action source target agrees)).trans
      ((congrArg (diagonal source target).apply point.property).symm.trans point.val.2.property.symm)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))

/-- When the operation evaluations agree, the entire coherent space
    is the based vertical loop space pulled back along the actual
    evaluation of the shared carrier map. -/
def coherentIso : Iso (CoherentMaps action source target) (EvaluatedLoops source target) where
  forward := (coherentChart action source target).forward.thenMap (throughDiagonal action source target agrees).forward
  backward := (throughDiagonal action source target agrees).backward.thenMap (coherentChart action source target).backward
  backward_forward point := (congrArg (coherentChart action source target).backward.apply
    ((throughDiagonal action source target agrees).backward_forward _)).trans ((coherentChart action source target).backward_forward point)
  forward_backward point := (congrArg (throughDiagonal action source target agrees).forward.apply
    ((coherentChart action source target).forward_backward _)).trans ((throughDiagonal action source target agrees).forward_backward point)

theorem coherent_projection :
    (coherentIso action source target agrees).forward.thenMap (evaluatedProjection source target) =
      SignatureNativeGuardRelativeAlgebraMaps.projection action source target := rfl

/-- The comparison inserts the actual based identity loop. -/
theorem constant_witness :
    (constantWitness action source target).thenMap (coherentIso action source target agrees).forward =
      (strictIso action source target agrees).forward.thenMap (evaluatedIdentities source target) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext (source_guard source target point.val).symm rfl)))))

private theorem iso_weak {S T : Context.{u}} {test : Tests.{u}} (laws : Laws test) (iso : Iso S T) :
    test.weak iso.forward :=
  laws.inverseWeak iso.forward iso.backward
    ((show iso.forward.thenMap iso.backward = Map.identityMap S from Map.equal_of_apply_eq iso.backward_forward).symm ▸ laws.identity S)
    ((show iso.backward.thenMap iso.forward = Map.identityMap T from Map.equal_of_apply_eq iso.forward_backward).symm ▸ laws.identity T)

include agrees

theorem constantWitness_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (relativeLoopsWeak : test.weak (evaluatedProjection source target)) :
    test.weak (constantWitness action source target) := by
  have retracted : (evaluatedIdentities source target).thenMap (evaluatedProjection source target) =
      Map.identityMap (CarrierMaps source target) := rfl
  have identityWeak := proper.cancelRight _ _ relativeLoopsWeak (retracted.symm ▸ laws.identity _)
  have through := proper.compose _ _ (iso_weak laws (strictIso action source target agrees)) identityWeak
  have known := (constant_witness action source target agrees).symm ▸ through
  exact proper.cancelRight _ _ (iso_weak laws (coherentIso action source target agrees)) known

/-- The weakness condition concerns precisely the loop family over
    the actual evaluations, even if other operation fibres differ. -/
theorem constantWitness_weak_iff {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) (model : Model test) :
    test.weak (constantWitness action source target) ↔ test.weak (evaluatedProjection source target) := by
  refine ⟨fun weak => ?_, constantWitness_weak action source target agrees laws proper⟩
  have mapped := proper.compose _ _ weak (iso_weak laws (coherentIso action source target agrees))
  have composition :
      ((constantWitness action source target).thenMap (coherentIso action source target agrees).forward).thenMap
          (evaluatedProjection source target) = (strictIso action source target agrees).forward :=
    congrArg (fun map => map.thenMap (evaluatedProjection source target)) (constant_witness action source target agrees)
  exact model.cancelLeft _ _ mapped (composition.symm ▸ iso_weak laws (strictIso action source target agrees))

theorem constantWitness_weak_of_evaluatedContraction {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (contracted : ContractedFibres (evaluatedProjection source target)) :
    test.weak (constantWitness action source target) :=
  constantWitness_weak action source target agrees laws proper (contraction_weak laws _ contracted)

omit agrees in
theorem guardedProjection_lifts (targetLifts : LiftsMonos target.carrier.project) :
    LiftsMonos (SignatureNativeGuardRelativeAlgebraMaps.projection action source target) := by
  let g := theory.includeGuard source.carrier
  have guardLifts : LiftsMonos (guardRestriction source target) :=
    restrictionLifts (theory.guard.obj source.carrier).project (theory.input.obj source.carrier).project
      target.carrier.project g.val g.property (theory.guard_mono source.carrier)
        (PairLifts.ofMonoLifts _ _ _ targetLifts)
  have endpointLift := @pullback_lifts _ _ _ (relativeEndsMap (guardRestriction source target)) (request action source target)
    (relativeEnds_liftsMonos _ guardLifts)
  intro K L border mono specified goal fits
  exact @endpointLift K L border mono specified goal fits

/-- All-mono lifts of the actual target projection suffice in the
    diagonal case, even when the joint evaluation is not a fibration. -/
theorem constantWitness_weak_of_targetLifts {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (targetLifts : LiftsMonos target.carrier.project) :
    test.weak (constantWitness action source target) := by
  let projection := SignatureNativeGuardRelativeAlgebraMaps.projection action source target
  have projecting := contraction_weak laws projection
    (contractedOfLifts projection (guardedProjection_lifts action source target targetLifts))
  have read : (constantWitness action source target).thenMap projection = (strictIso action source target agrees).forward := rfl
  exact proper.cancelRight _ _ projecting (read.symm ▸ iso_weak laws (strictIso action source target agrees))

section EdgeLabelExample

omit agrees

open SignatureNativeRecursiveEvaluationObstruction (range range_fibrant evaluations_agree)

private def allMonoTest : Tests.{0} where
  weak _ := True
  relative := @LiftsMonos
  fibrant _ := True

private theorem allMonoLifting : TestLifting allMonoTest where
  relative_iff _ := ⟨fun lift {K L} map mono _ => lift (K := K) (L := L) map mono,
    fun lift {K L} map mono => lift (A := K) (B := L) map mono True.intro⟩
  interval_product _ _ _ := True.intro

/-- The edge-labelled target of the actual no-joint-fibration
    example still admits the strict-to-coherent weak comparison. -/
theorem edgeLabels_constantWitness_weak {test : Tests.{0}} (laws : Laws test) (proper : RightProper test) :
    test.weak (constantWitness SignatureNativeRecursiveEvaluationObstruction.action
      SignatureNativeRecursiveEvaluationObstruction.source SignatureNativeRecursiveEvaluationObstruction.target) :=
  constantWitness_weak_of_targetLifts _ _ _ (fun cube => evaluations_agree cube) laws proper
    (range_fibrant allMonoLifting)

end EdgeLabelExample
end
end NatCubical.Glue.Sections.SignatureNativeDiagonalOperationLoops
