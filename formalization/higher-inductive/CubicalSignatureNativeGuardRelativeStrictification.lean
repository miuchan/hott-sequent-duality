import CubicalSignatureNativeGuardRelativeAlgebraMaps
import CubicalSignatureNativePrefixDerivedArityBrown

namespace NatCubical.Glue.Sections.SignatureNativeGuardRelativeStrictification

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra)
open SignatureNativeRecursiveAlgebraMapSpaces (CarrierMaps OperationMaps StrictMaps sourceOperation targetOperation pairedOperations)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction GuardMaps guardRestriction boundaryEvaluation
  source_guard target_guard CoherentMaps coherent_guard coherent_end constantWitness)
open SignatureNativePathInputExactness (Vertical verticalEndpoint verticalEndpoint_over_at verticalConstant
  verticalConstant_endpoint verticalContraction verticalContraction_lower verticalContraction_upper)
open SignatureNativePrefixDerivedPathArity (Pair Ends observe)
open SignatureNativePrefixDerivedArityBrown (Brown graph graph_reads graph_weak right)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixTestArities (Tests)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (RelativeEnds)

universe u

noncomputable section

private theorem iso_weak {S T : Context.{u}} {test : Tests.{u}} (laws : Laws test) (chart : Iso S T) :
    test.weak chart.forward :=
  laws.inverseWeak chart.forward chart.backward
    ((show chart.forward.thenMap chart.backward = Map.identityMap S from
      Map.equal_of_apply_eq chart.backward_forward).symm ▸ laws.identity S)
    ((show chart.backward.thenMap chart.forward = Map.identityMap T from
      Map.equal_of_apply_eq chart.forward_backward).symm ▸ laws.identity T)

section Pullback

variable {C D S T : Context.{u}} (evaluate : Map C D) (old : Map S D) (new : Map T D) (translate : Map S T)
  (commutes : translate.thenMap new = old)

private abbrev overNew := evaluate.pullbackProjection new

private def liftGraph : Iso (evaluate.pullback old) ((overNew evaluate new).pullback translate) where
  forward := ⟨fun point => ⟨(point.val.1, ⟨(translate.apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) commutes).symm⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (translate.natural point.val.1 sub) rfl)))⟩
  backward := ⟨fun point => ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans
    ((congrArg new.apply point.property).trans (congrArg (fun map => map.apply point.val.1) commutes))⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))

/-- Change the specified second leg of a literal pullback and retain
    the very same carrier point. -/
def changedPullback : Map (evaluate.pullback old) (evaluate.pullback new) :=
  (liftGraph evaluate old new translate commutes).forward.thenMap ((overNew evaluate new).pullbackForget translate)

theorem changedPullback_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (fibration : test.relative evaluate) (weak : test.weak translate) :
    test.weak (changedPullback evaluate old new translate commutes) :=
  proper.compose _ _ (iso_weak laws (liftGraph evaluate old new translate commutes))
    (proper.baseWeak _ _ (proper.baseFib evaluate new fibration) weak)

end Pullback

section Algebra

variable {A : Context.{u}} {theory : Signature A} (action : GuardedAction theory) (source target : Algebra theory)

def operationObject : Object (GuardMaps source target) :=
  ⟨OperationMaps source target, guardRestriction source target⟩

/-- The two original evaluations are recorded together, over the
    common actual guard cube. -/
def evaluatePair : Map (CarrierMaps source target) (Ends (operationObject source target)) where
  apply cube := ⟨((sourceOperation source target).apply cube, (targetOperation action.input source target).apply cube),
    (target_guard action source target cube).trans (source_guard source target cube).symm⟩
  natural cube sub := Subtype.ext (Prod.ext ((sourceOperation source target).natural cube sub)
    ((targetOperation action.input source target).natural cube sub))

def diagonal : Map (OperationMaps source target) (Ends (operationObject source target)) :=
  ⟨fun point => ⟨(point, point), rfl⟩, fun _ _ => Subtype.ext rfl⟩

abbrev pathEnds := observe (operationObject source target)

abbrev verticalIdentity := verticalConstant (guardRestriction source target)

theorem verticalIdentity_ends :
    (verticalIdentity source target).thenMap (pathEnds source target) = diagonal source target :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (verticalConstant_endpoint (guardRestriction source target) false))
    (congrArg (fun map => map.apply point) (verticalConstant_endpoint (guardRestriction source target) true)))

theorem verticalIdentity_weak {test : Tests.{u}} (laws : Laws test) :
    test.weak (verticalIdentity source target) := by
  let over := guardRestriction source target
  exact laws.inverseWeak (verticalConstant over) (verticalEndpoint over false)
    ((verticalConstant_endpoint over false).symm ▸ laws.identity _)
    (verticalContraction_lower over ▸ ((laws.sameCylinder (verticalContraction over)).mpr
      (verticalContraction_upper over ▸ laws.identity _)))

/-- The strict equalizer is the literal pullback of the original
    two evaluations along their vertical diagonal. -/
def strictChart : Iso (StrictMaps action.input source target)
    ((evaluatePair action source target).pullback (diagonal source target)) where
  forward := ⟨fun point => ⟨((sourceOperation source target).apply point.val, point.val),
    Subtype.ext (Prod.ext rfl point.property.symm)⟩, fun point sub =>
      Subtype.ext (Prod.ext ((sourceOperation source target).natural point.val sub) rfl)⟩
  backward := ⟨fun point => ⟨point.val.2, (congrArg (fun out => out.val.1) point.property).trans
    (congrArg (fun out => out.val.2) point.property).symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (congrArg (fun out => out.val.1) point.property) rfl)

/-- This removes only the redundant guard name from the actual
    coherent packet, preserving the exhibited whole line and carrier. -/
def coherentChart : Iso (CoherentMaps action source target)
    ((evaluatePair action source target).pullback (pathEnds source target)) where
  forward := ⟨fun point =>
    let line : (Vertical (guardRestriction source target)).At _ :=
      ⟨((boundaryEvaluation source target).apply point.val.1, point.val.2), coherent_guard action source target point⟩
    ⟨(line, point.val.1), Subtype.ext (Prod.ext (coherent_end action source target point false).symm
      (coherent_end action source target point true).symm)⟩,
    fun point sub => Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext ((boundaryEvaluation source target).natural point.val.1 sub) rfl)) rfl)⟩
  backward := ⟨fun point =>
    let line := point.val.1
    let cube := point.val.2
    have projected : line.val.1 = (boundaryEvaluation source target).apply cube :=
      (verticalEndpoint_over_at (guardRestriction source target) line false).symm.trans
        ((congrArg (fun out => (guardRestriction source target).apply out.val.1) point.property).symm.trans
          (source_guard source target cube))
    ⟨(cube, line.val.2), RelativeEnds.ext _
      (line.property.trans (congrArg (fun point => (GuardMaps source target).restrict point CubeSub.weaken) projected))
      (funext fun side => by
        cases side
        · exact (congrArg (fun out => out.val.1) point.property).symm
        · exact (congrArg (fun out => out.val.2) point.property).symm)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    ((source_guard source target point.val.2).symm.trans
      ((congrArg (fun out => (guardRestriction source target).apply out.val.1) point.property).trans
        (verticalEndpoint_over_at (guardRestriction source target) point.val.1 false))) rfl)) rfl)

theorem constantWitness_chart :
    ((strictChart action source target).forward.thenMap (changedPullback (evaluatePair action source target)
      (diagonal source target) (pathEnds source target) (verticalIdentity source target) (verticalIdentity_ends source target))).thenMap
        (coherentChart action source target).backward =
      constantWitness action source target := rfl

/-- Joint fibrancy of the two actual evaluations suffices to replace
    the whole guarded operation witness by the strict equality, in the
    test model on these fixed source and target carriers. -/
theorem constantWitness_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (evaluationFib : test.relative (evaluatePair action source target)) :
    test.weak (constantWitness action source target) := by
  rw [← constantWitness_chart]
  exact proper.compose _ _ (proper.compose _ _ (iso_weak laws (strictChart action source target))
    (changedPullback_weak _ _ _ _ _ laws proper evaluationFib (verticalIdentity_weak source target laws)))
      (iso_weak laws (coherentChart action source target).symm)

section Controlled

/-- Control data supplies the right operation value. The control may
    itself be a rigid parameter or a whole map on a fixed seed. -/
structure RightControl where
  space : Context.{u}
  capture : Map (CarrierMaps source target) space
  supply : Map space (OperationMaps source target)
  reads : capture.thenMap supply = targetOperation action.input source target

namespace RightControl

variable {action source target} (control : RightControl action source target)

def controlObject : Object (GuardMaps source target) :=
  ⟨control.space, control.supply.thenMap (guardRestriction source target)⟩

def expected : Move control.controlObject (operationObject source target) :=
  ⟨control.supply, rfl⟩

private theorem reads_at {d : Nat} (cube : (CarrierMaps source target).At d) :
    control.supply.apply (control.capture.apply cube) = (targetOperation action.input source target).apply cube :=
  congrArg (fun map => map.apply cube) control.reads

def controlledEvaluation : Map (CarrierMaps source target) (Pair (operationObject source target) control.controlObject) where
  apply cube := ⟨((sourceOperation source target).apply cube, control.capture.apply cube),
    (congrArg (guardRestriction source target).apply (control.reads_at cube)).trans
      ((target_guard action source target cube).trans (source_guard source target cube).symm)⟩
  natural cube sub := Subtype.ext (Prod.ext ((sourceOperation source target).natural cube sub) (control.capture.natural cube sub))

def exactControl : Map control.space (Pair (operationObject source target) control.controlObject) :=
  ⟨fun point => ⟨(control.supply.apply point, point), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext (control.supply.natural point sub) rfl)⟩

def pathControl : Map (Brown control.expected) (Pair (operationObject source target) control.controlObject) where
  apply point := ⟨((right control.expected).apply point, point.val.1),
    (congrArg (guardRestriction source target).apply point.property).symm.trans
      ((verticalEndpoint_over_at (guardRestriction source target) point.val.2 false).trans
        (verticalEndpoint_over_at (guardRestriction source target) point.val.2 true).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((right control.expected).natural point sub) rfl)

theorem graphControl : (graph control.expected).thenMap control.pathControl = control.exactControl :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun arrow => arrow.apply point) (graph_reads control.expected)) rfl)

def strictControlledChart : Iso (StrictMaps action.input source target)
    (control.controlledEvaluation.pullback control.exactControl) where
  forward := ⟨fun point => ⟨(control.capture.apply point.val, point.val),
    Subtype.ext (Prod.ext (point.property.trans (control.reads_at point.val).symm) rfl)⟩,
    fun point sub => Subtype.ext (Prod.ext (control.capture.natural point.val sub) rfl)⟩
  backward := ⟨fun point => ⟨point.val.2, (congrArg (fun out => out.val.1) point.property).trans
    ((congrArg control.supply.apply (congrArg (fun out => out.val.2) point.property)).symm.trans
      (control.reads_at point.val.2))⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (congrArg (fun out => out.val.2) point.property) rfl)

private def flip {Q V : Context.{u}} (over : Map V Q) {d : Nat} (line : (Vertical over).At d) :
    (Vertical over).At d :=
  ⟨(line.val.1, V.restrict line.val.2 (reverseLineSub d)), by
    exact (over.natural line.val.2 (reverseLineSub d)).symm.trans
      ((congrArg (fun index => Q.restrict index (reverseLineSub d)) line.property).trans
        ((Q.compose line.val.1 CubeSub.weaken (reverseLineSub d)).trans
          (congrArg (Q.restrict line.val.1) (reverseLine_weaken d))))⟩

private theorem flip_natural {Q V : Context.{u}} (over : Map V Q) {d e : Nat} (line : (Vertical over).At d)
    (sub : CubeSub d e) :
    (Vertical over).restrict (flip over line) sub = flip over ((Vertical over).restrict line sub) :=
  Subtype.ext (Prod.ext rfl (restrict_reverseLine_lift V line.val.2 sub))

private theorem flip_end {Q V : Context.{u}} (over : Map V Q) {d : Nat} (line : (Vertical over).At d) (side : Bool) :
    (verticalEndpoint over side).apply (flip over line) = (verticalEndpoint over (!side)).apply line :=
  (V.compose line.val.2 (reverseLineSub d) (CubeSub.close side)).trans
    (congrArg (V.restrict line.val.2) (reverseLine_close d side))

private theorem flip_flip {Q V : Context.{u}} (over : Map V Q) {d : Nat} (line : (Vertical over).At d) :
    flip over (flip over line) = line :=
  Subtype.ext (Prod.ext rfl ((V.compose line.val.2 (reverseLineSub d) (reverseLineSub d)).trans
    ((congrArg (V.restrict line.val.2) (reverseLine_involutive d)).trans (V.identity line.val.2))))

private theorem flip_constant {Q V : Context.{u}} (over : Map V Q) {d : Nat} (point : V.At d) :
    flip over ((verticalConstant over).apply point) = (verticalConstant over).apply point :=
  Subtype.ext (Prod.ext rfl ((V.compose point CubeSub.weaken (reverseLineSub d)).trans
    (congrArg (V.restrict point) (reverseLine_weaken d))))

private def rawControl
    (point : ((evaluatePair action source target).pullback (pathEnds source target)).At d) :
    (control.controlledEvaluation.pullback control.pathControl).At d :=
  let over := guardRestriction source target
  let reversed := flip over point.val.1
  let cube := point.val.2
  let chosen : (Brown control.expected).At d := ⟨(control.capture.apply cube, reversed),
    (flip_end over point.val.1 false).trans ((congrArg (fun pair => pair.val.2) point.property).symm.trans
      (control.reads_at cube).symm)⟩
  ⟨(chosen, cube), Subtype.ext (Prod.ext ((congrArg (fun pair => pair.val.1) point.property).trans
    (flip_end over point.val.1 true).symm) rfl)⟩

private def rawControlBack
    (point : (control.controlledEvaluation.pullback control.pathControl).At d) :
    ((evaluatePair action source target).pullback (pathEnds source target)).At d :=
  let over := guardRestriction source target
  let line := point.val.1.val.2
  let cube := point.val.2
  have sameControl : control.capture.apply cube = point.val.1.val.1 :=
    congrArg (fun pair => pair.val.2) point.property
  ⟨(flip over line, cube), Subtype.ext (Prod.ext
    ((congrArg (fun pair => pair.val.1) point.property).trans (flip_end over line false).symm)
    ((control.reads_at cube).symm.trans ((congrArg control.supply.apply sameControl).trans
      (point.val.1.property.symm.trans (flip_end over line true).symm))))⟩

def pathControlledChart : Iso ((evaluatePair action source target).pullback (pathEnds source target))
    (control.controlledEvaluation.pullback control.pathControl) where
  forward := ⟨rawControl control, fun point sub => Subtype.ext (Prod.ext (Subtype.ext
    (Prod.ext (control.capture.natural point.val.2 sub) (flip_natural (guardRestriction source target) point.val.1 sub))) rfl)⟩
  backward := ⟨rawControlBack control, fun point sub => Subtype.ext
    (Prod.ext (flip_natural (guardRestriction source target) point.val.1.val.2 sub) rfl)⟩
  backward_forward point := Subtype.ext (Prod.ext (flip_flip (guardRestriction source target) point.val.1) rfl)
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext
    (Prod.ext (congrArg (fun pair => pair.val.2) point.property) (flip_flip (guardRestriction source target) point.val.1.val.2))) rfl)

theorem controlledWitness_chart :
    ((control.strictControlledChart.forward.thenMap (changedPullback control.controlledEvaluation control.exactControl
      control.pathControl (graph control.expected) control.graphControl)).thenMap control.pathControlledChart.backward).thenMap
        (coherentChart action source target).backward =
      constantWitness action source target := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (congrArg (fun value => value.val.2) (flip_constant (guardRestriction source target)
    (control.supply.apply (control.capture.apply point.val)))).trans
      (congrArg (fun evaluation => (OperationMaps source target).restrict evaluation CubeSub.weaken)
        ((control.reads_at point.val).trans point.property.symm))

/-- Joint test fibrancy is only needed against the right evaluation's
    control, which can be strictly smaller than the entire right
    operation mapping space. -/
theorem controlledWitness_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (evaluationFib : test.relative control.controlledEvaluation) :
    test.weak (constantWitness action source target) := by
  rw [← control.controlledWitness_chart]
  exact proper.compose _ _ (proper.compose _ _ (proper.compose _ _ (iso_weak laws control.strictControlledChart)
    (changedPullback_weak _ _ _ _ _ laws proper evaluationFib (graph_weak control.expected laws)))
      (iso_weak laws control.pathControlledChart.symm)) (iso_weak laws (coherentChart action source target).symm)

end RightControl
end Controlled
end Algebra
end
end NatCubical.Glue.Sections.SignatureNativeGuardRelativeStrictification
