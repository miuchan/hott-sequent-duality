import CubicalSignatureNativePrefixRawArityMonos
import CubicalSignatureNativePrefixRecursiveCellUniversality
import CubicalSignatureNativeGuardedCellMappingFibresKan
import CubicalSignatureNativePrefixAttachmentHomotopyPullback
import CubicalSignatureNativePrefixBinaryRawTable

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveAlgebraMapSpaces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra Preserves)
open SignatureNativePrefixRelativeMapSpaces (Space Product atZero atZero_fromZero fromZero_atZero restrict)

universe u

noncomputable section

variable {A : Context.{u}} {X Y Z : Object A}

/-- Compose two whole maps at the same original clock. Every
    generalized probe uses its actual shared clock for both maps. -/
def composeCube {d : Nat} (first : (Space X.project Y.project).At d) (next : (Space Y.project Z.project).At d) :
    (Space X.project Z.project).At d where
  val := {
    apply point := next.val.apply (first.val.apply point, point.2)
    natural point sub := (next.val.natural (first.val.apply point, point.2) sub).trans
      (congrArg next.val.apply (Prod.ext (first.val.natural point sub) rfl)) }
  property := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (first.val.apply point, point.2)) next.property).trans
      (congrArg (fun map => map.apply point) first.property)

def constantCube (d : Nat) (move : Move X Y) : (Space X.project Y.project).At d :=
  ⟨(SignatureAlgebraMapCubes.forget X.total d).thenMap move.val,
    congrArg (SignatureAlgebraMapCubes.forget X.total d).thenMap move.property⟩

theorem composeCube_restrict {d e : Nat} (first : (Space X.project Y.project).At d)
    (next : (Space Y.project Z.project).At d) (sub : CubeSub d e) :
    (Space X.project Z.project).restrict (composeCube first next) sub =
      composeCube ((Space X.project Y.project).restrict first sub) ((Space Y.project Z.project).restrict next sub) :=
  Subtype.ext rfl

/-- A raw arity's action on whole parameterized maps is additional
    structure on its ordinary slice endofunctor. -/
structure ArityAction (arity : Endofunctor A) where
  apply : ∀ {X Y : Object A}, Map (Space X.project Y.project) (Space (arity.obj X).project (arity.obj Y).project)
  constant : ∀ {X Y : Object A} (d : Nat) (move : Move X Y),
    apply.apply (constantCube d move) = constantCube d (arity.map move)
  compose : ∀ {X Y Z : Object A} {d : Nat} (first : (Space X.project Y.project).At d)
    (next : (Space Y.project Z.project).At d),
    apply.apply (composeCube first next) = composeCube (apply.apply first) (apply.apply next)

def post (move : Move Y Z) : Map (Space X.project Y.project) (Space X.project Z.project) where
  apply cube := ⟨cube.val.thenMap move.val, (congrArg cube.val.thenMap move.property).trans cube.property⟩
  natural _ _ := Subtype.ext rfl

section Equalizer

variable {theory : Signature A} (action : ArityAction theory.input) (source target : Algebra theory)

abbrev CarrierMaps := Space source.carrier.project target.carrier.project
abbrev OperationMaps := Space (theory.input.obj source.carrier).project target.carrier.project

def sourceOperation : Map (CarrierMaps source target) (OperationMaps source target) :=
  restrict (theory.input.obj source.carrier).project target.carrier.project source.carrier.project
    source.operation.val source.operation.property

def targetOperation : Map (CarrierMaps source target) (OperationMaps source target) :=
  action.apply.thenMap (post target.operation)

/-- At each entire parameter cube the two actual evaluation maps must
    coincide on all generalized original arity probes. -/
abbrev At (d : Nat) := {cube : (CarrierMaps source target).At d //
  (sourceOperation source target).apply cube = (targetOperation action source target).apply cube}

def StrictMaps : Context.{u} where
  At := At action source target
  restrict point sub := ⟨(CarrierMaps source target).restrict point.val sub,
    ((sourceOperation source target).natural point.val sub).symm.trans
      ((congrArg (fun value => (OperationMaps source target).restrict value sub) point.property).trans
        ((targetOperation action source target).natural point.val sub))⟩
  identity point := Subtype.ext ((CarrierMaps source target).identity point.val)
  compose point first next := Subtype.ext ((CarrierMaps source target).compose point.val first next)
  congruent := fun {_ _} point {_ _} same => Subtype.ext ((CarrierMaps source target).congruent point.val same)

def forget : Map (StrictMaps action source target) (CarrierMaps source target) :=
  ⟨Subtype.val, fun _ _ => rfl⟩

theorem constant_preserves_iff {d : Nat} (move : Move source.carrier target.carrier) :
    (sourceOperation source target).apply (constantCube d move) =
      (targetOperation action source target).apply (constantCube d move) ↔ Preserves theory source target move := by
  have old : (sourceOperation source target).apply (constantCube d move) =
      constantCube d (source.operation.thenDo move) := rfl
  have new : (targetOperation action source target).apply (constantCube d move) =
      constantCube d (target.evaluate move) :=
    congrArg (post target.operation).apply (action.constant d move)
  rw [old, new]
  refine ⟨fun same => ?_, fun same => congrArg (constantCube d) (Subtype.ext same)⟩
  apply Map.equal_of_apply_eq
  intro e point
  let tick : (representable d).At e := Quot.mk _ (fun _ => .bottom)
  exact congrArg (fun cube => cube.val.apply (point, tick)) same

abbrev Arrow := {move : Move source.carrier target.carrier // Preserves theory source target move}

def nameConstant (d : Nat) (move : Arrow source target) : (StrictMaps action source target).At d :=
  ⟨constantCube d move.val, (constant_preserves_iff action source target move.val).mpr move.property⟩

def readZero (cube : (StrictMaps action source target).At 0) : Arrow source target :=
  let move := atZero source.carrier.project target.carrier.project cube.val
  ⟨move, (constant_preserves_iff action source target move).mp
    ((congrArg (sourceOperation source target).apply (fromZero_atZero _ _ cube.val)).trans
      (cube.property.trans (congrArg (targetOperation action source target).apply (fromZero_atZero _ _ cube.val)).symm))⟩

theorem readZero_name (move : Arrow source target) : readZero action source target (nameConstant action source target 0 move) = move :=
  Subtype.ext (atZero_fromZero _ _ move.val)

theorem nameZero_read (cube : (StrictMaps action source target).At 0) :
    nameConstant action source target 0 (readZero action source target cube) = cube :=
  Subtype.ext (fromZero_atZero _ _ cube.val)

theorem readZero_bijective :
    Function.Injective (readZero action source target) ∧ Function.Surjective (readZero action source target) :=
  ⟨fun _ _ same =>
    (nameZero_read action source target _).symm.trans
      ((congrArg (nameConstant action source target 0) same).trans (nameZero_read action source target _)),
    fun move => ⟨nameConstant action source target 0 move, readZero_name action source target move⟩⟩

variable {W : Context.{u}} (candidate : Map W (CarrierMaps source target))
  (same : candidate.thenMap (sourceOperation source target) = candidate.thenMap (targetOperation action source target))

/-- The strict factor through the actual pointwise equalizer. -/
def factor : Map W (StrictMaps action source target) where
  apply point := ⟨candidate.apply point, congrArg (fun map => map.apply point) same⟩
  natural point sub := Subtype.ext (candidate.natural point sub)

theorem factor_reads : (factor action source target candidate same).thenMap (forget action source target) = candidate := rfl

theorem factor_unique (named : Map W (StrictMaps action source target))
    (reads : named.thenMap (forget action source target) = candidate) :
    named = factor action source target candidate same :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point) reads)

variable {source target} {middle : Algebra theory}

/-- Strict whole cubes compose at one unchanged clock. Both original
    operation equalities are used on the actual generalized input. -/
def compose {d : Nat} (first : (StrictMaps action source middle).At d)
    (next : (StrictMaps action middle target).At d) : (StrictMaps action source target).At d where
  val := composeCube first.val next.val
  property := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro n point
    let mapped := (action.apply.apply first.val).val.apply point
    have left :
        first.val.val.apply (source.operation.val.apply point.1, point.2) = middle.operation.val.apply mapped :=
      congrArg (fun cube : (OperationMaps source middle).At d => cube.val.apply point) first.property
    have right :
        next.val.val.apply (middle.operation.val.apply mapped, point.2) =
          target.operation.val.apply ((action.apply.apply next.val).val.apply (mapped, point.2)) :=
      congrArg (fun cube : (OperationMaps middle target).At d => cube.val.apply (mapped, point.2)) next.property
    have input :
        (action.apply.apply (composeCube first.val next.val)).val.apply point =
          (action.apply.apply next.val).val.apply (mapped, point.2) :=
      congrArg (fun cube => cube.val.apply point) (action.compose first.val next.val)
    exact (congrArg (fun value => next.val.val.apply (value, point.2)) left).trans
      (right.trans (congrArg target.operation.val.apply input).symm)

theorem compose_restrict {d e : Nat} (first : (StrictMaps action source middle).At d)
    (next : (StrictMaps action middle target).At d) (sub : CubeSub d e) :
    (StrictMaps action source target).restrict (compose action first next) sub =
      compose action ((StrictMaps action source middle).restrict first sub) ((StrictMaps action middle target).restrict next sub) :=
  Subtype.ext (composeCube_restrict first.val next.val sub)

def identity (algebra : Algebra theory) (d : Nat) : (StrictMaps action algebra algebra).At d :=
  nameConstant action algebra algebra d ⟨Move.id algebra.carrier, Preserves.identity algebra⟩

theorem identity_compose {d : Nat} (cube : (StrictMaps action source target).At d) :
    compose action (identity action source d) cube = cube := rfl

theorem compose_identity {d : Nat} (cube : (StrictMaps action source target).At d) :
    compose action cube (identity action target d) = cube := rfl

theorem compose_assoc {last : Algebra theory} {d : Nat} (first : (StrictMaps action source middle).At d)
    (next : (StrictMaps action middle target).At d) (finish : (StrictMaps action target last).At d) :
    compose action (compose action first next) finish = compose action first (compose action next finish) := rfl

theorem compose_zero {first : (StrictMaps action source middle).At 0}
    {next : (StrictMaps action middle target).At 0} :
    (readZero action source target (compose action first next)).val =
      (readZero action source middle first).val.thenDo (readZero action middle target next).val := rfl

end Equalizer

section CoherentEqualizer

open SignatureNativeGuardedCellModels (two endRead nameEnds nameEnds_read)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_test)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixAttachmentHomotopyPullback (toPoint space_fibrant)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant constant_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEndsMap RelativeEnds)

variable {theory : Signature A} (action : ArityAction theory.input) (source target : Algebra theory)

def pairedOperations : Map (CarrierMaps source target) (two (OperationMaps source target)) where
  apply cube side := if side then (targetOperation action source target).apply cube else (sourceOperation source target).apply cube
  natural cube sub := funext fun side => by
    cases side
    · exact (sourceOperation source target).natural cube sub
    · exact (targetOperation action source target).natural cube sub

/-- The original carrier cube and a whole comparison path between its
    source and target operation evaluations. -/
abbrev CoherentMaps := (endRead (OperationMaps source target)).pullback (pairedOperations action source target)

abbrev coherentProjection : Map (CoherentMaps action source target) (CarrierMaps source target) :=
  (endRead (OperationMaps source target)).pullbackProjection (pairedOperations action source target)

theorem coherent_end {d : Nat} (data : (CoherentMaps action source target).At d) (side : Bool) :
    (endpoint (OperationMaps source target) side).apply data.val.2 =
      (pairedOperations action source target).apply data.val.1 side :=
  congrFun data.property side

/-- A strict algebra cube names its stationary operation witness. -/
def constantWitness : Map (StrictMaps action source target) (CoherentMaps action source target) where
  apply point := ⟨(point.val, (constant (OperationMaps source target)).apply ((sourceOperation source target).apply point.val)), by
    funext side
    have closed := congrArg (fun map => map.apply ((sourceOperation source target).apply point.val))
      (constant_endpoint (OperationMaps source target) side)
    cases side
    · exact closed
    · exact closed.trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    (((constant (OperationMaps source target)).natural ((sourceOperation source target).apply point.val) sub).trans
      (congrArg (constant (OperationMaps source target)).apply ((sourceOperation source target).natural point.val sub))))

theorem constantWitness_projection :
    (constantWitness action source target).thenMap (coherentProjection action source target) = forget action source target := rfl

private def contractPath (V : Context.{u}) : RelativeMapHomotopy (toPoint (paths V)) (toPoint (paths V)) where
  line {d} path := V.restrict path (Connection.diagonal d)
  lineAt _ := rfl
  natural {d e} path sub :=
    (V.compose path (Connection.diagonal d) sub.lift.lift).trans
      ((congrArg (V.restrict path) (Connection.diagonal_lift sub)).trans
        (V.compose path sub.lift (Connection.diagonal e)).symm)

private theorem contractPath_lower (V : Context.{u}) :
    ((contractPath V).atEnd false).value = (endpoint V false).thenMap (constant V) := by
  apply Map.equal_of_apply_eq
  intro d path
  have substitution : CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
    intro axis valuation
    refine Fin.cases ?_ (fun _ => rfl) axis
    exact Bool.and_false _
  exact (V.compose path (Connection.diagonal d) (CubeSub.close false).lift).trans
    ((V.congruent path substitution).trans (V.compose path (CubeSub.close false) CubeSub.weaken).symm)

private theorem contractPath_upper (V : Context.{u}) :
    ((contractPath V).atEnd true).value = Map.identityMap (paths V) :=
  Map.equal_of_apply_eq fun path =>
    (V.compose path (Connection.diagonal _) (CubeSub.close true).lift).trans
      ((V.congruent path Connection.diagonal_close_lift_upper).trans (V.identity path))

theorem constant_weak {test : Tests.{u}} (laws : Laws test) (V : Context.{u}) : test.weak (constant V) :=
  laws.inverseWeak (constant V) (endpoint V false) ((constant_endpoint V false).symm ▸ laws.identity _)
    (contractPath_lower V ▸ ((laws.sameCylinder (contractPath V)).mpr (contractPath_upper V ▸ laws.identity _)))

theorem endpoints_fibration {test : Tests.{u}} (lifting : TestLifting test) {V : Context.{u}}
    (fibrant : test.relative (toPoint V)) : test.relative (endRead V) := by
  let over := toPoint V
  let named := nameEnds over
  have isFib := relativeEnds_test lifting over fibrant
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak given goal fits
  have fitsRelative : given.thenMap (relativeEndsMap over) = border.thenMap (goal.thenMap named) :=
    (congrArg given.thenMap (nameEnds_read over)).symm.trans (congrArg (fun map => map.thenMap named) fits)
  obtain ⟨complete, onBorder, onGoal⟩ := (lifting.relative_iff _).mp isFib
    border mono weak given (goal.thenMap named) fitsRelative
  exact ⟨complete, onBorder, Map.equal_of_apply_eq fun point => congrArg RelativeEnds.point
    (congrArg (fun map => map.apply point) onGoal)⟩

/-- In the test model, the whole endpoint comparison is a path
    object and its pullback over the two evaluations is the coherent
    algebra-map relation. The coherent relation projects fibrantly to
    original carrier-map cubes. -/
theorem coherentProjection_fibration {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (proper : RightProper test) (fibrant : test.relative target.carrier.project) :
    test.relative (coherentProjection action source target) :=
  proper.baseFib _ _ (endpoints_fibration lifting (space_fibrant lifting cartesian
    (theory.input.obj source.carrier).project target.carrier.project fibrant))

end CoherentEqualizer

section RealArities

open SignatureNativePrefixRawArityMonos (variableArity vertical parameterArity)
open SignatureNativePathInputExactness (Vertical)

def variableAction : ArityAction (variableArity A) where
  apply := Map.identityMap _
  constant _ _ := rfl
  compose _ _ := rfl

abbrev verticalObject (X : Object A) := (vertical (A := A)).obj X

/-- The arity path uses the entire parameterized map on its existing
    whole line. Its independent exterior clock is weakened along that line. -/
def verticalCube {d : Nat} (map : (Space X.project Y.project).At d) :
    (Space (verticalObject X).project (verticalObject Y).project).At d where
  val := {
    apply point := ⟨(point.1.val.1, map.val.apply (point.1.val.2, (representable d).restrict point.2 CubeSub.weaken)),
      (congrArg (fun arrow => arrow.apply (point.1.val.2, (representable d).restrict point.2 CubeSub.weaken))
        map.property).trans point.1.property⟩
    natural point sub := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (map.val.natural (point.1.val.2, (representable d).restrict point.2 CubeSub.weaken) sub.lift).trans
        (congrArg map.val.apply (Prod.ext rfl (restrict_weaken_lift (representable d) point.2 sub))) }
  property := rfl

theorem verticalCube_restrict {d e : Nat} (map : (Space X.project Y.project).At d) (sub : CubeSub d e) :
    (Space (verticalObject X).project (verticalObject Y).project).restrict (verticalCube map) sub =
      verticalCube ((Space X.project Y.project).restrict map sub) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro n point
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg (fun tick => map.val.apply (point.1.val.2, tick))
    ((cubeMap sub).natural point.2 CubeSub.weaken)

def verticalAction : ArityAction (vertical (A := A)) where
  apply := ⟨verticalCube, verticalCube_restrict⟩
  constant _ _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)
  compose _ _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

section Parameter

variable {arity : Endofunctor A} (action : ArityAction arity) (Q : Context.{u})

def parameterCube {d : Nat} (map : (Space X.project Y.project).At d) :
    (Space ((parameterArity arity Q).obj X).project ((parameterArity arity Q).obj Y).project).At d where
  val := {
    apply point := ((action.apply.apply map).val.apply (point.1.1, point.2), point.1.2)
    natural point sub := Prod.ext ((action.apply.apply map).val.natural (point.1.1, point.2) sub) rfl }
  property := Map.equal_of_apply_eq fun point =>
    congrArg (fun arrow => arrow.apply (point.1.1, point.2)) (action.apply.apply map).property

def parameterAction : ArityAction (parameterArity arity Q) where
  apply := ⟨parameterCube action Q, fun map sub => Subtype.ext (Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun cube => cube.val.apply (point.1.1, point.2)) (action.apply.natural map sub)) rfl)⟩
  constant d move := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun cube => cube.val.apply (point.1.1, point.2)) (action.constant d move)) rfl)
  compose first next := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun cube => cube.val.apply (point.1.1, point.2)) (action.compose first next)) rfl)

end Parameter

/-- The literal vertical path-input signature used by the recursive
    tower inherits its whole strict algebra-map cubes. -/
def pathInputAction : ArityAction (SignatureNativePrefixVerticalPathTower.signature A).input :=
  parameterAction verticalAction SignatureNativePathInputRule.Clock

end RealArities

section BinaryTable

open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixBinaryRawTable (theory arityIso arityIso_change)

private abbrev terminal : Context.{u} := onePoint.{u+1}

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  {X Y Z : Object terminal.{u}}

private abbrev chart (X : Object terminal.{u}) := Product (Product X.total X.total) K

private abbrev namedInput (X : Object terminal.{u}) := (theory face).input.obj X

private def bothAt {d : Nat} (cube : (Space X.project Y.project).At d) :
    Map (Parameters (chart (K := K) X) d) (chart (K := K) Y) where
  apply point := ((cube.val.apply (point.1.1.1, point.2), cube.val.apply (point.1.1.2, point.2)), point.1.2)
  natural point sub := Prod.ext (Prod.ext (cube.val.natural (point.1.1.1, point.2) sub)
    (cube.val.natural (point.1.1.2, point.2) sub)) rfl

/-- Transport the two whole argument values through the literal table
    chart. The original external clock is kept unchanged. -/
def binaryCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (namedInput face X).project (namedInput face Y).project).At d where
  val := ((SignatureNativePrefixRelativeMapSpaces.parameterInclusion (arityIso face X).forward d).thenMap
    (bothAt (K := K) cube)).thenMap (arityIso face Y).backward
  property := Map.equal_of_apply_eq fun point => by
    cases (namedInput face X).project.apply point.1
    cases (namedInput face Y).project.apply
      ((arityIso face Y).backward.apply ((bothAt (K := K) cube).apply ((arityIso face X).forward.apply point.1, point.2)))
    rfl

theorem binaryCube_reads {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (namedInput face X).total d).At e) :
    (arityIso face Y).forward.apply ((binaryCube face cube).val.apply point) =
      (bothAt (K := K) cube).apply ((arityIso face X).forward.apply point.1, point.2) :=
  (arityIso face Y).forward_backward _

def binaryTableAction : ArityAction (theory face).input where
  apply := ⟨binaryCube face, fun _ _ => Subtype.ext rfl⟩
  constant d move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have along := congrArg (fun map => map.apply point.1) (arityIso_change face move)
    exact (congrArg (arityIso face _).backward.apply along.symm).trans
      ((arityIso face _).backward_forward _)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun checked => (arityIso face _).backward.apply
      ((bothAt (K := K) next).apply (checked, point.2))) (binaryCube_reads face first point).symm

end BinaryTable
end
end NatCubical.Glue.Sections.SignatureNativeRecursiveAlgebraMapSpaces
