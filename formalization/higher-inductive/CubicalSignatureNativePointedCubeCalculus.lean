import CubicalSignatureNativePointedRoofs
import CubicalSignatureNativeUniverseEnrichedRoofs
import CubicalSignatureAlgebraMapPathComposition
import CubicalSignatureDecodedFieldCubes

namespace NatCubical.Glue.Sections.SignatureNativePointedCubeCalculus

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Arrow)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureDecodedFieldCubes (keepTime)

universe u

noncomputable section

variable {B : Context.{u}} {A C D : Model B} {rank : Nat}

abbrev NativeCube (A C : Model B) (rank : Nat) :=
  SignatureNativeUniverseEnrichedRoofs.Cube A.family C.family rank

def pointImage (value : NativeCube A C rank) : Map (Parameters B rank) C.family.family.total :=
  (keepTime A.point rank).thenMap value.value

def pointConstant (C : Model B) (rank : Nat) : Map (Parameters B rank) C.family.family.total :=
  (forget B rank).thenMap C.point

theorem pointImage_over (value : NativeCube A C rank) {d : Nat} (probe : (Parameters B rank).At d) :
    C.family.family.projection.apply ((pointImage value).apply probe) = probe.1 :=
  (value.over (A.point.apply probe.1, probe.2)).trans (A.sectionAt probe.1)

private theorem relativeLine_ext {first next : RelativeMapHomotopy (forget B rank) C.family.family.projection}
    (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- An actual pointed map cube retains the full relative point path at all generalized
    exterior parameters, with its two signed endpoint names. -/
structure Cube (A C : Model B) (rank : Nat) where
  value : NativeCube A C rank
  pointPath : RelativeMapHomotopy (forget B rank) C.family.family.projection
  atFalse : (pointPath.atEnd false).value = pointImage value
  atTrue : (pointPath.atEnd true).value = pointConstant C rank

namespace Cube

theorem ext {first next : Cube A C rank} (values : first.value = next.value)
    (lines : @first.pointPath.line = @next.pointPath.line) : first = next := by
  cases first with
  | mk value one lower upper =>
    cases next with
    | mk value' two lower' upper' =>
      cases values
      cases one
      cases two
      cases lines
      rfl

variable (cube : Cube A C rank)

theorem path_end {d : Nat} (probe : (Parameters B rank).At d) (side : Bool) :
    C.family.family.total.restrict (cube.pointPath.line probe) (CubeSub.close side) =
      if side then (pointConstant C rank).apply probe else (pointImage cube.value).apply probe := by
  cases side
  · exact congrArg (fun name => name.apply probe) cube.atFalse
  · exact congrArg (fun name => name.apply probe) cube.atTrue

def restrict {degree : Nat} (sub : CubeSub rank degree) : Cube A C degree where
  value := cube.value.restrict sub
  pointPath := cube.pointPath.precompose (time B sub)
  atFalse := congrArg (time B sub).thenMap cube.atFalse
  atTrue := congrArg (time B sub).thenMap cube.atTrue

theorem restrict_value {degree : Nat} (sub : CubeSub rank degree) : (cube.restrict sub).value = cube.value.restrict sub := rfl

theorem restrict_path {degree : Nat} (sub : CubeSub rank degree) :
    (cube.restrict sub).pointPath = cube.pointPath.precompose (time B sub) := rfl

theorem restrict_id : cube.restrict CubeSub.identity = cube := by
  apply ext cube.value.restrict_id
  funext d probe
  exact congrArg cube.pointPath.line (Prod.ext rfl
    (congrArg (fun name => name.apply probe.2) (cubeMap_identity rank)))

theorem restrict_compose {degree further : Nat} (one : CubeSub rank degree) (two : CubeSub degree further) :
    (cube.restrict one).restrict two = cube.restrict (one.thenDo two) := by
  apply ext (cube.value.restrict_compose one two)
  funext d probe
  exact congrArg cube.pointPath.line (Prod.ext rfl
    (congrArg (fun name => name.apply probe.2) (cubeMap_compose one two)).symm)

theorem restrict_congruent {degree : Nat} {one two : CubeSub rank degree} (same : CubeEquivalent one two) :
    cube.restrict one = cube.restrict two := by
  apply ext (cube.value.restrict_congruent same)
  funext d probe
  exact congrArg cube.pointPath.line (Prod.ext rfl (congrArg (fun name => name.apply probe.2) (cubeMap_congruent same)))

def presheaf (A C : Model B) : Presheaf.{u+1} where
  At := Cube A C
  restrict value sub := value.restrict sub
  identity value := value.restrict_id
  compose value one two := value.restrict_compose one two
  congruent := by
    intro d e value one two same
    exact value.restrict_congruent same

def forgetPoint (A C : Model B) : Map (presheaf A C) (SignatureNativeUniverseEnrichedRoofs.Cube.presheaf A.family C.family) where
  apply value := value.value
  natural _ _ := rfl

section Zero

private def zeroProbe (B : Context.{u}) : Map B (Parameters B 0) where
  apply point := (point, (SignatureInferredResultRealization.pointParameter B).apply point)
  natural point sub := Prod.ext rfl ((SignatureInferredResultRealization.pointParameter B).natural point sub)

def zeroPath (cube : Cube A C 0) : RelativeMapHomotopy (Map.identityMap B) C.family.family.projection :=
  cube.pointPath.precompose (zeroProbe B)

theorem zeroPath_lower (cube : Cube A C 0) : (cube.zeroPath.atEnd false).value = A.point.thenMap cube.value.atZero.value :=
  congrArg (zeroProbe B).thenMap cube.atFalse

theorem zeroPath_upper (cube : Cube A C 0) : (cube.zeroPath.atEnd true).value = C.point :=
  congrArg (zeroProbe B).thenMap cube.atTrue

def ofZero (arrow : SignatureNativeUniverseRoofs.Arrow A.family C.family)
    (line : RelativeMapHomotopy (Map.identityMap B) C.family.family.projection)
    (lower : (line.atEnd false).value = A.point.thenMap arrow.value) (upper : (line.atEnd true).value = C.point) : Cube A C 0 where
  value := SignatureNativeUniverseEnrichedRoofs.Cube.constant arrow
  pointPath := line.precompose (forget B 0)
  atFalse := congrArg (forget B 0).thenMap lower
  atTrue := congrArg (forget B 0).thenMap upper

theorem ofZero_reads (arrow : SignatureNativeUniverseRoofs.Arrow A.family C.family)
    (line : RelativeMapHomotopy (Map.identityMap B) C.family.family.projection)
    (lower : (line.atEnd false).value = A.point.thenMap arrow.value) (upper : (line.atEnd true).value = C.point) :
    (ofZero arrow line lower upper).value.atZero = arrow ∧ (ofZero arrow line lower upper).zeroPath = line :=
  ⟨SignatureNativeUniverseEnrichedRoofs.Cube.atZero_constant arrow, rfl⟩

theorem ofZero_reconstructs (cube : Cube A C 0) :
    ofZero cube.value.atZero cube.zeroPath cube.zeroPath_lower cube.zeroPath_upper = cube := by
  apply ext (SignatureNativeUniverseEnrichedRoofs.Cube.constant_atZero cube.value)
  funext d probe
  apply congrArg cube.pointPath.line
  obtain ⟨point, clock⟩ := probe
  change (point, (SignatureInferredResultRealization.pointParameter B).apply point) = (point, clock)
  refine Prod.ext rfl ?_
  induction clock using Quot.ind with
  | mk clock =>
    exact congrArg (Quot.mk _) (funext fun axis => axis.elim0)

end Zero

section SmallPath

/-- The relative line is a section of the small native path family between the
    transported source point and the target's actual point. -/
def pathLine : PathLine (Parameters B rank) C.family.family.projection where
  line probe := B.restrict probe.1 CubeSub.weaken
  natural probe sub := restrict_weaken_lift B probe.1 sub
  endpoint side := if side then pointConstant C rank else pointImage cube.value
  endpoint_at side probe := by
    cases side
    · exact (pointImage_over cube.value probe).trans (restrict_weaken_close B probe.1 false).symm
    · exact (C.sectionAt probe.1).trans (restrict_weaken_close B probe.1 true).symm

def pathMember {d : Nat} (probe : (Parameters B rank).At d) : cube.pathLine.Member probe :=
  ⟨cube.pointPath.line probe, cube.pointPath.lineAt probe, fun side => by cases side <;> exact cube.path_end probe _⟩

private def ambientPath : Map (Parameters B rank) cube.pathLine.displayed.total where
  apply probe := ⟨probe, cube.pathMember probe⟩
  natural probe sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (cube.pointPath.natural probe sub))

def smallPath : Map (Parameters B rank) (SmallDisplayedPaths.displayed C.family cube.pathLine).total :=
  cube.ambientPath.thenMap (SmallDisplayedPaths.decodeMap C.family cube.pathLine)

theorem smallPath_reads {d : Nat} (probe : (Parameters B rank).At d) :
    ((SmallDisplayedPaths.encodeMap C.family cube.pathLine).apply (cube.smallPath.apply probe)).2.value =
      cube.pointPath.line probe :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := C.family) (cube.pathMember probe))

end SmallPath

private def pointFamily (C : Model B) (rank : Nat) :
    FamilyMap (forget B rank) C.family.family.projection (Map.identityMap B) :=
  ⟨pointConstant C rank, fun probe => C.sectionAt probe.1⟩

/-- A strictly point-preserving arrow gives constant maps and a stationary point path. -/
def constant (arrow : Arrow A C) (rank : Nat) : Cube A C rank where
  value := SignatureNativeUniverseEnrichedRoofs.Cube.constant arrow.value
  pointPath := RelativeMapHomotopy.stationary (pointFamily C rank)
  atFalse := (congrArg FamilyMap.value (RelativeMapHomotopy.stationary_end (pointFamily C rank) false)).trans
    (congrArg (forget B rank).thenMap arrow.point_eq).symm
  atTrue := congrArg FamilyMap.value (RelativeMapHomotopy.stationary_end (pointFamily C rank) true)

theorem constant_restrict (arrow : Arrow A C) {degree : Nat} (sub : CubeSub rank degree) :
    (constant arrow rank).restrict sub = constant arrow degree := by
  apply ext rfl
  rfl

section Composition

/-- Apply the next underlying map cube to the whole relative point line at the same exterior
    parameter. The path direction is independent of the exterior clock. -/
def postPath (line : RelativeMapHomotopy (forget B rank) C.family.family.projection) (next : NativeCube C D rank) :
    RelativeMapHomotopy (forget B rank) D.family.family.projection where
  line probe := next.value.apply (line.line probe, (representable rank).restrict probe.2 CubeSub.weaken)
  lineAt probe := (next.over _).trans (line.lineAt probe)
  natural probe sub := (next.value.natural _ sub.lift).trans (congrArg next.value.apply
    (Prod.ext (line.natural probe sub) (restrict_weaken_lift (representable rank) probe.2 sub)))

theorem postPath_end (line : RelativeMapHomotopy (forget B rank) C.family.family.projection) (next : NativeCube C D rank)
    (side : Bool) {d : Nat} (probe : (Parameters B rank).At d) :
    ((postPath line next).atEnd side).value.apply probe = next.value.apply ((line.atEnd side).value.apply probe, probe.2) :=
  (next.value.natural (line.line probe, (representable rank).restrict probe.2 CubeSub.weaken) (CubeSub.close side)).trans
    (congrArg next.value.apply (Prod.ext rfl (restrict_weaken_close (representable rank) probe.2 side)))

theorem postPath_restrict (line : RelativeMapHomotopy (forget B rank) C.family.family.projection) (next : NativeCube C D rank)
    {degree : Nat} (sub : CubeSub rank degree) :
    (postPath line next).precompose (time B sub) = postPath (line.precompose (time B sub)) (next.restrict sub) := by
  apply relativeLine_ext
  funext d probe
  exact congrArg next.value.apply (Prod.ext rfl ((cubeMap sub).natural probe.2 CubeSub.weaken))

variable (next : Cube C D rank)

private theorem joinPointPath : (postPath cube.pointPath next.value).atEnd true = next.pointPath.atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d probe
  exact (postPath_end cube.pointPath next.value true probe).trans
    ((congrArg (fun point => next.value.value.apply (point, probe.2)) (congrArg (fun name => name.apply probe) cube.atTrue)).trans
      (congrArg (fun name => name.apply probe) next.atFalse).symm)

/-- Compose the two whole point paths, using the chosen Kan operation only in the final family. -/
def thenMap : Cube A D rank where
  value := cube.value.thenMap next.value
  pointPath := RelativeMapHomotopy.concatenate D.family.kan (postPath cube.pointPath next.value) next.pointPath
    (joinPointPath cube next)
  atFalse := by
    refine (congrArg FamilyMap.value (RelativeMapHomotopy.concatenate_left D.family.kan _ _ _)).trans ?_
    apply Map.equal_of_apply_eq
    intro d probe
    exact (postPath_end cube.pointPath next.value false probe).trans
      (congrArg (fun point => next.value.value.apply (point, probe.2)) (congrArg (fun name => name.apply probe) cube.atFalse))
  atTrue := (congrArg FamilyMap.value (RelativeMapHomotopy.concatenate_right D.family.kan _ _ _)).trans next.atTrue

theorem thenMap_value : (cube.thenMap next).value = cube.value.thenMap next.value := rfl

private theorem concatenate_congr {degree : Nat}
    {first first' rest rest' : RelativeMapHomotopy (forget B degree) D.family.family.projection}
    (same : first = first') (follows : rest = rest')
    (joins : first.atEnd true = rest.atEnd false) (nextJoins : first'.atEnd true = rest'.atEnd false) :
    RelativeMapHomotopy.concatenate D.family.kan first rest joins =
      RelativeMapHomotopy.concatenate D.family.kan first' rest' nextJoins := by
  cases same
  cases follows
  rfl

theorem thenMap_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (cube.thenMap next).restrict sub = (cube.restrict sub).thenMap (next.restrict sub) := by
  apply ext (cube.value.thenMap_restrict next.value sub)
  have paths := (RelativeMapHomotopy.concatenate_precompose D.family.kan (postPath cube.pointPath next.value)
    next.pointPath (joinPointPath cube next) (time B sub)).trans
      (concatenate_congr (postPath_restrict cube.pointPath next.value sub) rfl _
        (joinPointPath (cube.restrict sub) (next.restrict sub)))
  exact congrArg (fun (path : RelativeMapHomotopy (forget B degree) D.family.family.projection) => @path.line) paths

end Composition

section UnitCoherence

private theorem postSourceIdentity :
    postPath (constant (Arrow.id A) rank).pointPath cube.value = RelativeMapHomotopy.stationary (cube.pointPath.atEnd false) := by
  apply relativeLine_ext
  funext degree probe
  exact (cube.value.value.natural (A.point.apply probe.1, probe.2) CubeSub.weaken).symm.trans
    (congrArg (fun point => C.family.family.total.restrict point CubeSub.weaken)
      (congrArg (fun name => name.apply probe) cube.atFalse).symm)

private theorem postTargetIdentity : postPath cube.pointPath (constant (Arrow.id C) rank).value = cube.pointPath := by
  apply relativeLine_ext
  rfl

private theorem targetAtEnd : cube.pointPath.atEnd true = pointFamily C rank :=
  FamilyMap.equal_of_value_eq fun probe => congrArg (fun name => name.apply probe) cube.atTrue

/-- The new square witnesses the unit homotopies of the whole point paths, with both point
    endpoints fixed. The underlying two composites are the original family-map cube. -/
def unitSquare (right : Bool) : RelativeMapHomotopy.CoherenceSquare (forget B rank) C.family.family.projection :=
  RelativeMapHomotopy.unitCoherence C.family.kan cube.pointPath right

theorem unitSquare_on (right : Bool) : (cube.unitSquare right).atEnd true = cube.pointPath :=
  RelativeMapHomotopy.unitCoherence_one C.family.kan cube.pointPath right

theorem unitSquare_left : (cube.unitSquare false).atEnd false = ((constant (Arrow.id A) rank).thenMap cube).pointPath := by
  refine (RelativeMapHomotopy.unitCoherence_zero C.family.kan cube.pointPath false).trans ?_
  exact concatenate_congr (cube.postSourceIdentity).symm rfl (RelativeMapHomotopy.stationary_end _ true)
    (joinPointPath (constant (Arrow.id A) rank) cube)

theorem unitSquare_right : (cube.unitSquare true).atEnd false = (cube.thenMap (constant (Arrow.id C) rank)).pointPath := by
  refine (RelativeMapHomotopy.unitCoherence_zero C.family.kan cube.pointPath true).trans ?_
  exact concatenate_congr (cube.postTargetIdentity).symm (congrArg RelativeMapHomotopy.stationary cube.targetAtEnd)
    (RelativeMapHomotopy.stationary_end _ false).symm (joinPointPath cube (constant (Arrow.id C) rank))

theorem unitSquare_fixed (right side : Bool) {degree : Nat} (probe : (Parameters B rank).At degree) :
    C.family.family.total.restrict ((cube.unitSquare right).square probe) (SquareAxes.closeJ degree side) =
      C.family.family.total.restrict ((cube.pointPath.atEnd side).value.apply probe) CubeSub.weaken :=
  RelativeMapHomotopy.unitCoherence_fixed C.family.kan cube.pointPath right side probe

end UnitCoherence

end Cube

end
end NatCubical.Glue.Sections.SignatureNativePointedCubeCalculus
