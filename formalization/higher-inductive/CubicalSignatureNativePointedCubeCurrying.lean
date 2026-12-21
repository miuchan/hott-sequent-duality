import CubicalSignatureNativePointedCubeCalculus
import CubicalSignatureNativePointedCotensors

namespace NatCubical.Glue.Sections.SignatureNativePointedCubeCurrying

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model)
open SignatureNativePointedCubeCalculus (Cube pointImage pointConstant)
open SignatureNativeUniverseCotensors (cotensor readFamily nameFamily pullCube read_name name_read name_precompose)
open SignatureAlgebraMapCubes (Parameters forget)

universe u

noncomputable section

section Line

variable {S T B : Context.{u}} {over : Map S B} {target : Map T B}

abbrev LineMap (over : Map S B) (target : Map T B) :=
  FamilyMap ((forget S 1).thenMap over) target (Map.identityMap B)

private theorem line_ext {first next : RelativeMapHomotopy over target}
    (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

private def includeLineTime (line : RelativeMapHomotopy over target) :
    Map (Parameters S 1) (RelativeMapHomotopy.parameterPresheaf over target) where
  apply point := ⟨point.1, (line.atEnd false).value.apply point.1, ((line.atEnd false).over point.1).symm, point.2⟩
  natural point sub := RelativeMapHomotopy.Parameters.eq_fields rfl ((line.atEnd false).value.natural point.1 sub) rfl

def nameLine (line : RelativeMapHomotopy over target) : LineMap over target where
  value := (includeLineTime line).thenMap line.atTime
  over point := (line.atTime_parameter ((includeLineTime line).apply point)).trans ((line.atEnd false).over point.1)

private def freshTime (degree : Nat) : (representable 1).At (degree+1) := Quot.mk _ (fun _ => .literal 0 true)

def readLine (map : LineMap over target) : RelativeMapHomotopy over target where
  line {d} point := map.value.apply (S.restrict point CubeSub.weaken, freshTime d)
  lineAt point := (map.over _).trans (over.natural point CubeSub.weaken).symm
  natural point sub := (map.value.natural _ sub.lift).trans
    (congrArg map.value.apply (Prod.ext (restrict_weaken_lift S point sub) rfl))

theorem read_nameLine (line : RelativeMapHomotopy over target) : readLine (nameLine line) = line := by
  apply line_ext
  funext d point
  change T.restrict (line.line (S.restrict point CubeSub.weaken)) (substituteNewest (.literal 0 true)) = _
  rw [← line.natural, T.compose, substituteNewest_lift_weaken, T.identity]

theorem name_readLine (map : LineMap over target) : nameLine (readLine map) = map := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk clock =>
    change T.restrict (map.value.apply (S.restrict point CubeSub.weaken, freshTime d)) (substituteNewest (clock 0)) = _
    refine (map.value.natural _ _).trans (congrArg map.value.apply (Prod.ext ?_ ?_))
    · change S.restrict (S.restrict point CubeSub.weaken) (substituteNewest (clock 0)) = point
      rw [S.compose]
      exact S.identity point
    · apply congrArg (Quot.mk _)
      funext axis
      have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
      subst axis
      rfl

private def atEnd (over : Map S B) (side : Bool) : FamilyMap over ((forget S 1).thenMap over) (Map.identityMap B) :=
  ⟨RelativeMapHomotopy.intervalEnd S side, fun _ => rfl⟩

theorem nameLine_end (line : RelativeMapHomotopy over target) (side : Bool) :
    (atEnd over side).thenFamily (nameLine line) = line.atEnd side := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact line.atTime_end point ((line.atEnd false).value.apply point) ((line.atEnd false).over point).symm side

theorem readLine_end (map : LineMap over target) (side : Bool) :
    (readLine map).atEnd side = (atEnd over side).thenFamily map :=
  (nameLine_end (readLine map) side).symm.trans (congrArg (atEnd over side).thenFamily (name_readLine map))

end Line

section Currying

variable {B : Context.{u}} (target : Model B) (rank : Nat)

private def exchange (first next : Nat) : Map (Parameters (Parameters B first) next) (Parameters (Parameters B next) first) where
  apply point := ((point.1.1, point.2), point.1.2)
  natural _ _ := rfl

private def swapForName (map : LineMap (forget B rank) target.family.family.projection) :
    SignatureNativeUniverseCotensors.Cube ((forget B 1).thenMap (Map.identityMap B)) target.family rank :=
  ⟨(exchange 1 rank).thenMap map.value, fun probe => map.over ((exchange 1 rank).apply probe)⟩

private def swapForRead (map : SignatureNativeUniverseCotensors.Cube ((forget B 1).thenMap (Map.identityMap B)) target.family rank) :
    LineMap (forget B rank) target.family.family.projection :=
  ⟨(exchange rank 1).thenMap map.value, fun probe => map.over ((exchange rank 1).apply probe)⟩

/-- Name the whole pointed path in the literal small cotensor, retaining the newest path axis. -/
def curryPath (line : RelativeMapHomotopy (forget B rank) target.family.family.projection) :
    RelativeMapHomotopy (Map.identityMap B) (cotensor target.family rank).family.projection :=
  readLine (nameFamily target.family rank (swapForName target rank (nameLine line)))

def uncurryPath (line : RelativeMapHomotopy (Map.identityMap B) (cotensor target.family rank).family.projection) :
    RelativeMapHomotopy (forget B rank) target.family.family.projection :=
  readLine (swapForRead target rank (readFamily target.family rank (nameLine line)))

theorem uncurry_curryPath (line : RelativeMapHomotopy (forget B rank) target.family.family.projection) :
    uncurryPath target rank (curryPath target rank line) = line := by
  unfold uncurryPath curryPath
  rw (config := {transparency := .default}) [name_readLine, read_name]
  exact (congrArg readLine (FamilyMap.equal_of_value_eq fun _ => rfl)).trans (read_nameLine line)

theorem curry_uncurryPath (line : RelativeMapHomotopy (Map.identityMap B) (cotensor target.family rank).family.projection) :
    curryPath target rank (uncurryPath target rank line) = line := by
  unfold curryPath uncurryPath
  rw (config := {transparency := .default}) [name_readLine]
  refine (congrArg readLine ((congrArg (nameFamily target.family rank) ?_).trans (name_read target.family rank _))).trans
    (read_nameLine line)
  exact FamilyMap.equal_of_value_eq fun _ => rfl

theorem curryPath_end (line : RelativeMapHomotopy (forget B rank) target.family.family.projection) (side : Bool) :
    (curryPath target rank line).atEnd side = nameFamily target.family rank (over := Map.identityMap B) (line.atEnd side) := by
  refine (readLine_end _ side).trans ?_
  refine (name_precompose target.family rank (atEnd (Map.identityMap B) side) (swapForName target rank (nameLine line))).symm.trans ?_
  apply congrArg (nameFamily target.family rank)
  apply FamilyMap.equal_of_value_eq
  intro d probe
  exact congrArg (fun map => map.value.apply probe) (nameLine_end line side)

theorem uncurryPath_end (line : RelativeMapHomotopy (Map.identityMap B) (cotensor target.family rank).family.projection) (side : Bool) :
    (uncurryPath target rank line).atEnd side = readFamily target.family rank (line.atEnd side) := by
  have reads := congrArg (fun line => line.atEnd side) (curry_uncurryPath target rank line)
  have ends := (curryPath_end target rank (uncurryPath target rank line) side).symm.trans reads
  exact (read_name target.family rank _).symm.trans (congrArg (readFamily target.family rank) ends)

end Currying

section PointedCubes

open SignatureNativePointedCotensors (model pointFamily pointCube model_point_read point_read_precompose)

variable {B : Context.{u}} {A C : Model B} {rank : Nat}

private theorem curry_lower (cube : Cube A C rank) :
    ((curryPath C rank cube.pointPath).atEnd false).value = A.point.thenMap (nameFamily C.family rank cube.value).value := by
  have pointed : cube.pointPath.atEnd false = pullCube C.family rank (pointFamily A) cube.value :=
    FamilyMap.equal_of_value_eq fun probe => congrArg (fun map => map.apply probe) cube.atFalse
  exact congrArg FamilyMap.value ((curryPath_end C rank cube.pointPath false).trans
    ((congrArg (nameFamily C.family rank (over := Map.identityMap B)) pointed).trans
      (name_precompose C.family rank (pointFamily A) cube.value)))

private theorem curry_upper (cube : Cube A C rank) : ((curryPath C rank cube.pointPath).atEnd true).value = (model C rank).point := by
  have pointed : cube.pointPath.atEnd true = pointCube C rank :=
    FamilyMap.equal_of_value_eq fun probe => congrArg (fun map => map.apply probe) cube.atTrue
  exact congrArg FamilyMap.value ((curryPath_end C rank cube.pointPath true).trans
    (congrArg (nameFamily C.family rank (over := Map.identityMap B)) pointed))

/-- A whole pointed exterior cube is a rank-zero coherent pointed map into the literal cotensor. -/
def curry (cube : Cube A C rank) : Cube A (model C rank) 0 :=
  Cube.ofZero (nameFamily C.family rank cube.value) (curryPath C rank cube.pointPath) (curry_lower cube) (curry_upper cube)

theorem curry_reads_arrow (cube : Cube A C rank) : (curry cube).value.atZero = nameFamily C.family rank cube.value :=
  (Cube.ofZero_reads _ _ (curry_lower cube) (curry_upper cube)).1

theorem curry_reads_path (cube : Cube A C rank) : (curry cube).zeroPath = curryPath C rank cube.pointPath :=
  (Cube.ofZero_reads _ _ (curry_lower cube) (curry_upper cube)).2

def uncurry (cube : Cube A (model C rank) 0) : Cube A C rank where
  value := readFamily C.family rank cube.value.atZero
  pointPath := uncurryPath C rank cube.zeroPath
  atFalse := by
    have exactPoint : cube.zeroPath.atEnd false = (pointFamily A).thenFamily cube.value.atZero :=
      FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) cube.zeroPath_lower
    exact (congrArg FamilyMap.value ((uncurryPath_end C rank cube.zeroPath false).trans
      (congrArg (readFamily C.family rank) exactPoint))).trans (point_read_precompose cube.value.atZero)
  atTrue := by
    have exactPoint : cube.zeroPath.atEnd true = pointFamily (model C rank) :=
      FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) cube.zeroPath_upper
    exact congrArg FamilyMap.value ((uncurryPath_end C rank cube.zeroPath true).trans
      ((congrArg (readFamily C.family rank) exactPoint).trans (model_point_read C rank)))

theorem uncurry_curry (cube : Cube A C rank) : uncurry (curry cube) = cube := by
  apply Cube.ext
  · exact (congrArg (readFamily C.family rank) (curry_reads_arrow cube)).trans (read_name C.family rank cube.value)
  · exact congrArg (fun path => @path.line) ((congrArg (uncurryPath C rank) (curry_reads_path cube)).trans
      (uncurry_curryPath C rank cube.pointPath))

theorem curry_uncurry (cube : Cube A (model C rank) 0) : curry (uncurry cube) = cube := by
  refine Eq.trans ?_ (Cube.ofZero_reconstructs cube)
  apply Cube.ext
  · exact congrArg (fun arrow : SignatureNativeUniverseRoofs.Arrow A.family (model C rank).family =>
      SignatureNativeUniverseEnrichedRoofs.Cube.constant (rank := 0) arrow) (name_read C.family rank cube.value.atZero)
  · exact congrArg (fun path => @(path.precompose (forget B 0)).line) (curry_uncurryPath C rank cube.zeroPath)

theorem curry_bijective : Function.Injective (curry (A := A) (C := C) (rank := rank)) ∧
    Function.Surjective (curry (A := A) (C := C) (rank := rank)) :=
  ⟨fun {first next} same => (uncurry_curry first).symm.trans ((congrArg uncurry same).trans (uncurry_curry next)),
    fun cube => ⟨uncurry cube, curry_uncurry cube⟩⟩

end PointedCubes

section StrictAction

open SignatureNativePointedRoofs (Arrow)
open SignatureNativePointedCotensors (StrictCube model)

variable {B : Context.{u}} {A C D E : Model B} {rank : Nat}

/-- Precomposition by a strictly pointed cube leaves the right map's point path exactly as given. -/
def precomposeStrictCube (before : StrictCube A C rank) (after : Cube C D rank) : Cube A D rank where
  value := before.value.thenMap after.value
  pointPath := after.pointPath
  atFalse := after.atFalse.trans (Map.equal_of_apply_eq fun probe =>
    congrArg (fun member => after.value.value.apply (member, probe.2))
      (congrArg (fun name => name.apply probe) before.point_eq).symm)
  atTrue := after.atTrue

def precomposeStrict (before : Arrow A C) (after : Cube C D rank) : Cube A D rank :=
  precomposeStrictCube (StrictCube.constant before rank) after

theorem precomposeStrict_id (after : Cube A D rank) : precomposeStrict (Arrow.id A) after = after :=
  Cube.ext rfl rfl

theorem precomposeStrictCube_then (first : StrictCube A C rank) (next : StrictCube C D rank) (after : Cube D E rank) :
    precomposeStrictCube (first.thenMap next) after = precomposeStrictCube first (precomposeStrictCube next after) :=
  Cube.ext (first.value.thenMap_assoc next.value after.value) rfl

theorem precomposeStrictCube_restrict (before : StrictCube A C rank) (after : Cube C D rank) {degree : Nat}
    (sub : CubeSub rank degree) :
    (precomposeStrictCube before after).restrict sub = precomposeStrictCube (before.restrict sub) (after.restrict sub) :=
  Cube.ext (before.value.thenMap_restrict after.value sub) rfl

theorem precomposeStrict_restrict (before : Arrow A C) (after : Cube C D rank) {degree : Nat}
    (sub : CubeSub rank degree) : (precomposeStrict before after).restrict sub = precomposeStrict before (after.restrict sub) :=
  Cube.ext (SignatureNativeUniverseEnrichedRoofs.Cube.thenMap_restrict
    (SignatureNativeUniverseEnrichedRoofs.Cube.constant before.value) after.value sub) rfl

theorem curry_precomposeStrict (before : Arrow A C) (after : Cube C D rank) :
    curry (precomposeStrict before after) = precomposeStrict before (curry after) := by
  apply Cube.ext
  · exact congrArg (fun arrow : SignatureNativeUniverseRoofs.Arrow A.family (model D rank).family =>
        SignatureNativeUniverseEnrichedRoofs.Cube.constant (rank := 0) arrow)
      (name_precompose D.family rank before.value after.value)
  · rfl

theorem uncurry_precomposeStrict (before : Arrow A C) (after : Cube C (model D rank) 0) :
    uncurry (precomposeStrict before after) = precomposeStrict before (uncurry after) := by
  apply (curry_bijective (A := A) (C := D) (rank := rank)).1
  rw [curry_uncurry, curry_precomposeStrict, curry_uncurry]

end StrictAction

end
end NatCubical.Glue.Sections.SignatureNativePointedCubeCurrying
