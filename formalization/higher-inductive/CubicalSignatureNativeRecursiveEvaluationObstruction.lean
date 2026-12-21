import CubicalSignatureNativeGuardRelativeStrictification
import CubicalSignatureNativeAttachmentCylinder

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveEvaluationObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters time)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixVerticalPathTower (Input Guard rawAlgebra)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativePointedChoiceFilling (Cube)
open SignatureNativePathInputRule (Clock clockGuard evaluateCube)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativeAttachmentCylinder (clockEnd)
open SignatureNativeRecursiveAlgebraMapSpaces (CarrierMaps OperationMaps sourceOperation targetOperation constantCube)
open SignatureNativeGuardRelativeAlgebraMaps (pathInputGuardedAction guardRestriction)
open SignatureNativeGuardRelativeStrictification (evaluatePair operationObject)
open SignatureNativePrefixDerivedPathArity (Ends)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open RelativeMapHomotopy (endPosition)

noncomputable section

/-- Observe Boolean labels on all rank-one probes, including the
    nondegenerate probes whose two faces are already named. -/
def edgeLabels : Context.{0} where
  At d := ULift.{1,0} ((representable d).At 1 → Bool)
  restrict value sub := ⟨fun probe => value.down ((cubeMap sub).apply probe)⟩
  identity value := ULift.ext (funext fun probe =>
    congrArg value.down (congrArg (fun move => move.apply probe) (cubeMap_identity _)))
  compose value first next := ULift.ext (funext fun probe =>
    congrArg value.down (congrArg (fun move => move.apply probe) (cubeMap_compose first next)).symm)
  congruent := fun {_ _} value {_ _} same => ULift.ext (funext fun probe =>
    congrArg value.down (congrArg (fun move => move.apply probe) (cubeMap_congruent same)))

def label {X : Context.{0}} (observe : X.At 1 → Bool) : Map X edgeLabels where
  apply point := ⟨fun probe => observe ((nameMap point).apply probe)⟩
  natural point sub := ULift.ext (funext fun probe =>
    congrArg observe (congrArg (fun move => move.apply probe) (nameMap_restrict point sub)).symm)

def read {X : Context.{0}} (map : Map X edgeLabels) (point : X.At 1) : Bool :=
  (map.apply point).down (genericCube 1)

theorem label_read {X : Context.{0}} (map : Map X edgeLabels) : label (read map) = map := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ULift.ext
  funext probe
  induction probe using Quot.ind with
  | mk sub =>
    exact (congrArg (fun output : edgeLabels.At 1 => output.down (genericCube 1)) (map.natural point sub)).symm.trans
      (congrArg (map.apply point).down (nameMap_generic (context := representable d) (Quot.mk _ sub)))

theorem read_label {X : Context.{0}} (observe : X.At 1 → Bool) : read (label observe) = observe :=
  funext fun point => congrArg observe (nameMap_generic point)

theorem label_precompose {X Y : Context.{0}} (move : Map X Y) (observe : Y.At 1 → Bool) :
    move.thenMap (label observe) = label (fun point => observe (move.apply point)) := by
  rw [← label_read (move.thenMap (label observe))]
  exact congrArg label (funext fun point => congrArg (fun f => f (move.apply point)) (read_label observe))

abbrev base : Context.{0} := onePoint.{1}

def toBase (X : Context.{0}) : Map X base := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

def domain : Object base := ⟨base, Map.identityMap base⟩

def range : Object base := ⟨edgeLabels, toBase edgeLabels⟩

/-- Cofree edge labelling is already test fibrant. At rank one, extend
    the labels from the included edges and use false on the others. -/
theorem range_fibrant {test : Tests.{0}} (lifting : TestLifting test) : test.relative range.project := by
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak specified goal square
  classical
  let bits (edge : L.At 1) : Bool :=
    if found : ∃ before : K.At 1, border.apply before = edge then read specified (Classical.choose found) else false
  have source : (fun point : K.At 1 => bits (border.apply point)) = read specified := by
    funext point
    have before : ∃ prior : K.At 1, border.apply prior = border.apply point := ⟨point, rfl⟩
    unfold bits
    rw [dite_eq_left before]
    exact congrArg (read specified) (mono 1 (Classical.choose_spec before))
  refine ⟨label bits, (label_precompose border bits).trans ((congrArg label source).trans (label_read specified)), ?_⟩
  apply Map.equal_of_apply_eq
  intro d point
  cases goal.apply point
  rfl

theorem domain_fibrant {test : Tests.{0}} (lifting : TestLifting test) : test.relative domain.project :=
  (lifting.relative_iff _).mpr fun _ _ _ _prescribed goal square => ⟨goal, square.symm, rfl⟩

abbrev source := rawAlgebra domain
abbrev target := rawAlgebra range
abbrev action := pathInputGuardedAction base

/-- The evaluated-path algebra operation commutes with every whole
    carrier map. When specializing the inner path, the other clock
    is weakened and then returned unchanged. -/
theorem evaluations_agree {A : Context.{0}} {X Y : Object A} {d : Nat} (cube : (Space X.project Y.project).At d) :
    (sourceOperation (rawAlgebra X) (rawAlgebra Y)).apply cube =
      (targetOperation (pathInputGuardedAction A).input (rawAlgebra X) (rawAlgebra Y)).apply cube := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e point
  let input := point.1.1.val.2
  let exterior := point.2
  change cube.val.apply (evaluateCube X.total input point.1.2.down, exterior) =
    evaluateCube Y.total (cube.val.apply (input, (representable d).restrict exterior CubeSub.weaken)) point.1.2.down
  generalize point.1.2.down = tick
  induction tick using Quot.ind with
  | mk names =>
    let change := FibreAxes.specialize (names 0)
    have unchanged : (representable d).restrict ((representable d).restrict exterior CubeSub.weaken) change = exterior :=
      ((representable d).compose exterior CubeSub.weaken change).trans
        ((congrArg ((representable d).restrict exterior) (FibreAxes.weaken_specialize (names 0))).trans
          ((representable d).identity exterior))
    have adjust : (Parameters X.total d).restrict (input, (representable d).restrict exterior CubeSub.weaken) change =
        (X.total.restrict input change, exterior) := Prod.ext rfl unchanged
    exact ((cube.val.natural (input, (representable d).restrict exterior CubeSub.weaken) change).trans
      (congrArg cube.val.apply adjust)).symm

private def BooleanRead {d : Nat} (value : Bool) : (representable 1).At d → Bool :=
  Quot.lift (fun sub : CubeSub 1 d => (sub 0).erase.eval (fun _ => value))
    (fun _ _ same => same 0 _)

private theorem generic_ne_signed (side : Bool) : genericCube 1 ≠ endPosition (e := 1) side := by
  intro same
  cases side
  · have impossible : true = false := congrArg (BooleanRead true) same
    cases impossible
  · have impossible : false = true := congrArg (BooleanRead false) same
    cases impossible

private def overPoint {X : Context.{0}} (overX : Map X base) {d : Nat}
    (cube : Cube X edgeLabels d) : (Space overX range.project).At d :=
  ⟨cube, Map.equal_of_apply_eq fun point => by cases overX.apply point.1; rfl⟩

def zeroMove : Move domain range :=
  ⟨label (fun _ => false), Map.equal_of_apply_eq fun point => by cases point; rfl⟩

private def zero {d : Nat} : (OperationMaps source target).At d :=
  overPoint (Input domain).project (label (fun _ => false))

private noncomputable def distinguish (point : (Parameters (Input domain).total 1).At 1) : Bool := by
  classical
  exact if point.1.2.down = genericCube 1 then readSign point.2 else false

def moving : (OperationMaps source target).At 1 :=
  overPoint (Input domain).project (label distinguish)

private def canonicalInput : (Input domain).total.At 1 :=
  (⟨(PUnit.unit, PUnit.unit), rfl⟩, ⟨genericCube 1⟩)

private def probe0 : (representable 0).At 1 := Quot.mk _ (fun name => name.elim0)

private theorem clockMove {d : Nat} (side : Bool) (probe : (representable 0).At d) :
    (cubeMap (CubeSub.close side : CubeSub 1 0)).apply probe = endPosition side := by
  induction probe using Quot.ind with
  | mk sub =>
    exact congrArg (Quot.mk _) (funext fun axis =>
      Fin.cases (by cases side <;> rfl) (fun impossible => impossible.elim0) axis)

private theorem distinguish_close (side : Bool) (point : (Parameters (Input domain).total 0).At 1)
    (generic : point.1.2.down = genericCube 1) :
    distinguish ((time (Input domain).total (CubeSub.close side)).apply point) = side := by
  exact (ite_eq_left generic).trans ((congrArg readSign (clockMove side point.2)).trans (readSign_end side))

private theorem moving_lower : (OperationMaps source target).restrict moving (CubeSub.close false) = zero := by
  apply Subtype.ext
  change ((time (Input domain).total (CubeSub.close false)).thenMap (label distinguish)) = label (fun _ => false)
  refine (label_precompose _ _).trans (congrArg label (funext fun point => ?_))
  classical
  by_cases generic : point.1.2.down = genericCube 1
  · exact distinguish_close false point generic
  · exact ite_eq_right generic

private theorem moving_upper_ne : (OperationMaps source target).restrict moving (CubeSub.close true) ≠ zero := by
  intro same
  let point : (Parameters (Input domain).total 0).At 1 := (canonicalInput, probe0)
  have previous : read ((OperationMaps source target).restrict moving (CubeSub.close true)).val point = true :=
    (congrArg (fun arrow => read arrow point) (label_precompose (time (Input domain).total (CubeSub.close true)) distinguish)).trans
      ((congrArg (fun value => value point) (read_label _)).trans (distinguish_close true point rfl))
  have fixed : read (zero (d := 0)).val point = false :=
    congrArg (fun value => value point) (read_label (fun _ => false))
  have equal : true = false := previous.symm.trans ((congrArg (fun cube => read cube.val point) same).trans fixed)
  cases equal

private theorem moving_guard :
    (guardRestriction source target).apply moving = (guardRestriction source target).apply (zero (d := 1)) := by
  apply Subtype.ext
  let originalGuard := (SignatureNativePrefixVerticalPathTower.includeGuard domain).val
  let guarded := SignatureNativePrefixRelativeMapSpaces.parameterInclusion originalGuard 1
  have same (point : (Parameters (Guard domain).total 1).At 1) : distinguish (guarded.apply point) = false := by
    obtain ⟨side, named⟩ := (clockGuard_iff.{0} point.1.2.val.down).mp point.1.2.property
    have unequal : point.1.2.val.down ≠ genericCube 1 := fun equal => generic_ne_signed side (equal.symm.trans named)
    exact ite_eq_right unequal
  exact (label_precompose guarded distinguish).trans
    ((congrArg label (funext same)).trans (label_precompose guarded (fun _ => false)).symm)

abbrev PairSpace := Ends (operationObject source target)

/-- An actual pair of operation families starts at identical
    evaluations and moves only one of them. The whole original
    signed guard agrees throughout the line. -/
def pairLine : PairSpace.At 1 := ⟨(zero, moving), moving_guard⟩

private def lowVertex : (CarrierMaps source target).At 0 := constantCube 0 zeroMove

private theorem zero_close (side : Bool) : (OperationMaps source target).restrict (zero (d := 1)) (CubeSub.close side) = zero := rfl

private theorem pair_lower : PairSpace.restrict pairLine (CubeSub.close false) =
    (evaluatePair action source target).apply lowVertex := by
  have actual : (sourceOperation source target).apply lowVertex = zero := rfl
  exact Subtype.ext (Prod.ext ((zero_close false).trans actual.symm)
    (moving_lower.trans (actual.symm.trans (evaluations_agree lowVertex))))

/-- No actual carrier vertex can have the two unequal upper
    operation values even though they agree on the entire guard. -/
theorem upper_not_in_image (cube : (CarrierMaps source target).At 0) :
    (evaluatePair action source target).apply cube ≠ PairSpace.restrict pairLine (CubeSub.close true) := by
  intro same
  have first : (sourceOperation source target).apply cube = zero :=
    (congrArg (fun pair => pair.val.1) same).trans (zero_close true)
  have second : (targetOperation action.input source target).apply cube =
      (OperationMaps source target).restrict moving (CubeSub.close true) :=
    congrArg (fun pair => pair.val.2) same
  exact moving_upper_ne (second.symm.trans ((evaluations_agree cube).symm.trans first))

private def lifted {d e : Nat} (sub : CubeSub d e) : Map (cubeParameters.{1} e) (cubeParameters.{1} d) :=
  ⟨fun point => ⟨(cubeMap sub).apply point.down⟩, fun point after =>
    congrArg ULift.up ((cubeMap sub).natural point.down after)⟩

abbrev lowerIn := lifted (CubeSub.close false : CubeSub 1 0)

private theorem lowerIn_mono : Mono lowerIn := by
  intro d first next _same
  apply ULift.ext
  induction first.down using Quot.ind with
  | mk a =>
    induction next.down using Quot.ind with
    | mk b => exact congrArg (Quot.mk _) (funext fun name => name.elim0)

private def nameLift {T : Context.{0}} {d : Nat} (point : T.At d) : Map (cubeParameters.{1} d) T :=
  ⟨fun x => (nameMap point).apply x.down, fun x sub => (nameMap point).natural x.down sub⟩

private theorem nameLift_map {S T : Context.{0}} {d : Nat} (point : S.At d) (move : Map S T) :
    (nameLift point).thenMap move = nameLift (move.apply point) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨probe⟩
  induction probe using Quot.ind with
  | mk sub => exact (move.natural point sub).symm

private theorem nameLift_restrict {T : Context.{0}} {d e : Nat} (point : T.At d) (sub : CubeSub d e) :
    nameLift (T.restrict point sub) = (lifted sub).thenMap (nameLift point) :=
  congrArg (fun move : Map (representable e) T => (⟨ULift.down, fun _ _ => rfl⟩ : Map (cubeParameters.{1} e)
    (representable e)).thenMap move) (nameMap_restrict point sub)

/-- The ordinary signed-point test fails for joint evaluation in an
    actual recursive path-input signature with fibrant carriers. -/
theorem joint_not_fibration {test : Tests.{0}} (lifting : TestLifting test) (lowerWeak : test.weak lowerIn) :
    ¬ test.relative (evaluatePair action source target) := by
  intro fibrant
  let request := nameLift pairLine
  let given := nameLift lowVertex
  have agrees : given.thenMap (evaluatePair action source target) = lowerIn.thenMap request :=
    (nameLift_map lowVertex (evaluatePair action source target)).trans
      ((congrArg nameLift pair_lower).symm.trans (nameLift_restrict pairLine _))
  obtain ⟨complete, _, over⟩ := (lifting.relative_iff _).mp fibrant lowerIn lowerIn_mono lowerWeak given request agrees
  let top : Clock.{0}.At 0 := ⟨endPosition true⟩
  have named : request.apply top = PairSpace.restrict pairLine (CubeSub.close true) :=
    (congrArg (nameMap pairLine).apply (clockMove true (genericCube 0)).symm).trans
      ((congrArg (fun map => map.apply (genericCube 0)) (nameMap_restrict pairLine (CubeSub.close true))).symm.trans
        (nameMap_generic _))
  have found : (evaluatePair action source target).apply (complete.apply top) =
      PairSpace.restrict pairLine (CubeSub.close true) :=
    (congrArg (fun map : Map Clock.{0} PairSpace => map.apply top) over).trans named
  exact upper_not_in_image (complete.apply top) found

private theorem zeroName_unique {d : Nat} (first next : (cubeParameters.{1} 0).At d) : first = next := by
  apply ULift.ext
  induction first.down using Quot.ind with
  | mk a =>
    induction next.down using Quot.ind with
    | mk b => exact congrArg (Quot.mk _) (funext fun name => name.elim0)

/-- The obstruction uses exactly the ordinary signed point inclusion
    of the test interval, up to the literal rank-zero chart. -/
theorem joint_not_fibration_of_clockEnd {test : Tests.{0}} (lifting : TestLifting test) (laws : Laws test)
    (proper : RightProper test) (lowerWeak : test.weak (clockEnd.{0} false)) :
    ¬ test.relative (evaluatePair action source target) := by
  let toPoint := toBase (cubeParameters.{1} 0)
  let fromPoint : Map onePoint.{1} (cubeParameters.{1} 0) :=
    ⟨fun _ => ⟨Quot.mk _ (fun coordinate => coordinate.elim0)⟩, fun _ _ => zeroName_unique _ _⟩
  have undo : toPoint.thenMap fromPoint = Map.identityMap _ :=
    Map.equal_of_apply_eq fun point => zeroName_unique _ point
  have redo : fromPoint.thenMap toPoint = Map.identityMap _ :=
    Map.equal_of_apply_eq fun point => by cases point; rfl
  have weakPoint := laws.inverseWeak toPoint fromPoint (undo.symm ▸ laws.identity _) (redo.symm ▸ laws.identity _)
  have endpoint : lowerIn = toPoint.thenMap (clockEnd.{0} false) :=
    Map.equal_of_apply_eq fun point => congrArg ULift.up (clockMove false point.down)
  exact joint_not_fibration lifting (endpoint.symm ▸ proper.compose _ _ weakPoint lowerWeak)

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveEvaluationObstruction
