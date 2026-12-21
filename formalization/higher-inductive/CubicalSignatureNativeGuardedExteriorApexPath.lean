import CubicalSignatureNativePrefixGuardedEndpointRoofChoices
import CubicalSignatureNativePrefixEndpointPathNames
import CubicalSignatureNativePathInputRule

namespace NatCubical.Glue.Sections.SignatureNativeGuardedExteriorApexPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof GuardedRoof Choices category
  jointMap jointRequest joint_wall choiceApex zeroClock)
open SignatureNativeGuardedCellCorners (choice_whole choice_guard fixedRequest)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRuleCompilation (guardMotion)
open SignatureNativePathInputRule (newestClock)
open SignatureAlgebraMapCubes (Parameters time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} {roof : EarlierRoof source target}
  (exterior : (Choices source target roof).At 1)

private abbrev index := roof.apex
private abbrev identity := old.models.id (index (roof := roof))
private abbrev earlierPath := old.paths (identity (roof := roof))
private abbrev pathInput := rule.input.space (earlierPath (roof := roof)).apex
private abbrev input := rule.input.space (index (roof := roof))
private abbrev output := (entry.family (index (roof := roof))).family.total
private abbrev face := rule.originalArity.face (index (roof := roof))
private abbrev condition := fixedRequest (face (roof := roof)) (jointMap source target roof) (jointRequest source target roof)
  (rule.boundary.map (index (roof := roof))) (joint_wall source target roof)
private abbrev cube := exterior.val.2

private theorem cube_over {d : Nat} (point : (Parameters (input (roof := roof)) 1).At d) :
    (entry.family (index (roof := roof))).family.projection.apply ((cube exterior).apply point) =
      (rule.result.map (index (roof := roof))).apply point.1 :=
  congrArg (fun map => (map.apply point).val.1.val.2) (choice_whole (face (roof := roof)) (jointMap source target roof)
    (condition (roof := roof)) exterior)

private theorem cube_guard {d : Nat} (point : (faceContext (face (roof := roof))).At d)
    (clock : (representable 1).At d) : (cube exterior).apply (point.val, clock) = (rule.boundary.map (index (roof := roof))).apply point :=
  congrArg (fun map => map.apply (point, clock)) (choice_guard (face (roof := roof)) (jointMap source target roof)
    (condition (roof := roof)) exterior)

private def leg (roof : EarlierRoof source target) : Bool → old.models.Hom (earlierPath (roof := roof)).apex roof.apex
  | false => (earlierPath (roof := roof)).left
  | true => (earlierPath (roof := roof)).right

/-- Evaluate the exterior choice at an actual signed vertex, without
    changing its original two earlier legs. -/
def vertex (side : Bool) : Model rule := ((choiceApex source target roof).forward
  ((Choices source target roof).restrict exterior (CubeSub.close side))).model

private theorem vertex_reads (side : Bool) {d : Nat} (point : (input (roof := roof)).At d) :
    (vertex exterior side).value.apply point = (cube exterior).apply (point, RelativeMapHomotopy.endPosition side) := by
  change (cube exterior).apply ((time (input (roof := roof)) (CubeSub.close side)).apply
    ((zeroClock (input (roof := roof))).apply point)) = _
  apply congrArg (cube exterior).apply
  refine Prod.ext rfl ?_
  apply congrArg (Quot.mk _)
  funext axis
  have same : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  cases same
  cases side <;> rfl

private abbrev arityMove := rule.input.motion (identity (roof := roof))

/-- The original exterior cube evaluated along the complete actual
    arity motion, with its exterior clock set to the live path coordinate. -/
def full : Map (pathInput (roof := roof)) (paths (output (roof := roof))) where
  apply {d} point := (cube exterior).apply ((arityMove (roof := roof)).apply point, newestClock d)
  natural point sub := ((cube exterior).natural _ sub.lift).trans
    (congrArg (cube exterior).apply (Prod.ext ((arityMove (roof := roof)).natural point sub) rfl))

private theorem arity_end (side : Bool) :
    (arityMove (roof := roof)).thenMap (endpoint (input (roof := roof)) side) = rule.input.change (leg roof side) := by
  cases side with
  | false =>
    exact (rule.input.motion_lower (identity (roof := roof))).trans
      (congrArg (rule.input.change (earlierPath (roof := roof)).left).thenMap (rule.input.change_id roof.apex))
  | true => exact rule.input.motion_upper (identity (roof := roof))

theorem full_end (side : Bool) : (full exterior).thenMap (endpoint (output (roof := roof)) side) =
    (rule.input.change (leg roof side)).thenMap (vertex exterior side).value :=
  Map.equal_of_apply_eq fun {d} point => ((cube exterior).natural _ (CubeSub.close side)).trans
    ((congrArg (cube exterior).apply (Prod.ext (congrArg (fun map => map.apply point) (arity_end (roof := roof) side)) (by
      cases side <;> rfl))).trans (vertex_reads exterior side _).symm)

theorem full_over : (full exterior).thenMap (applyPaths (entry.family roof.apex).family.projection) =
    (rule.result.map (earlierPath (roof := roof)).apex).thenMap (D.motion (identity (roof := roof))) :=
  Map.equal_of_apply_eq fun point => (cube_over exterior _).trans
    (congrArg (fun arrow => arrow.apply point) (rule.result.preserves (identity (roof := roof)))).symm

theorem full_guard : (rule.includeGuard.map (earlierPath (roof := roof)).apex).thenMap (full exterior) =
    (rule.boundary.map (earlierPath (roof := roof)).apex).thenMap (motion.value (identity (roof := roof))) :=
  Map.equal_of_apply_eq fun {d} point =>
    (cube_guard exterior ((guardMotion rule.input rule.parameter rule.face (identity (roof := roof))).apply point)
      (newestClock d)).trans
      (congrArg (fun arrow => arrow.apply point) (rule.boundary.preserves (identity (roof := roof)))).symm

private def request : Request entry (identity (roof := roof)) (pathInput (roof := roof)) where
  base := rule.result.map (earlierPath (roof := roof)).apex
  cap := (rule.input.change (leg roof false)).thenMap (vertex exterior false).value
  full := full exterior
  cap_over := (congrArg (rule.input.change (leg roof false)).thenMap (vertex exterior false).over).trans
    (rule.result.natural (leg roof false)).symm
  full_over := full_over exterior
  starts := (full_end exterior false).trans
    (congrArg ((rule.input.change (leg roof false)).thenMap (vertex exterior false).value).thenMap (entry.map_id roof.apex)).symm

variable (names : Naming entry motion)

private abbrev named := names.value (identity (roof := roof)) (request exterior)

private theorem named_guard : (rule.includeGuard.map (earlierPath (roof := roof)).apex).thenMap (named exterior names) =
    rule.boundary.map (earlierPath (roof := roof)).apex := by
  apply Map.equal_of_apply_eq
  intro d point
  let faceProbe := (rule.includeGuard.map (earlierPath (roof := roof)).apex).apply point
  apply names.ext (identity (roof := roof))
  · exact (congrArg (fun map => map.apply faceProbe) (names.atBase (identity (roof := roof)) (request exterior))).trans
      (congrArg (fun map => map.map (earlierPath (roof := roof)).apex |>.apply point) rule.describes).symm
  · have boundary := SignatureNativePrefixGuardedEndpoints.pulled_guard (vertex exterior false) (leg roof false)
    exact (congrArg (fun map => map.apply faceProbe) (names.atCap (identity (roof := roof)) (request exterior))).trans
      (congrArg (fun map => map.apply point) boundary).symm
  · exact (congrArg (fun map => map.apply faceProbe) (names.atFull (identity (roof := roof)) (request exterior))).trans
      (congrArg (fun map => map.apply point) (full_guard exterior))

/-- A rank-one exterior choice names a genuine guarded field on the
    actual earlier mapping path, keeping its original guard exactly. -/
def apex : Model rule := ⟨(earlierPath (roof := roof)).apex, named exterior names,
  names.atBase (identity (roof := roof)) (request exterior), named_guard exterior names⟩

def lower : Arrow (apex exterior names) (vertex exterior false) :=
  ⟨leg roof false, names.atCap (identity (roof := roof)) (request exterior)⟩

def upper : Arrow (apex exterior names) (vertex exterior true) :=
  ⟨leg roof true,
    (congrArg (named exterior names).thenMap (motion.upper (identity (roof := roof)))).symm.trans
      ((congrArg (fun arrow => arrow.thenMap (endpoint (output (roof := roof)) true))
        (names.atFull (identity (roof := roof)) (request exterior))).trans (full_end exterior true))⟩

theorem lower_marked : old.Marked (lower exterior names).old := old.leftMarked (identity (roof := roof))

theorem full_graph {d : Nat} (point : (input (roof := roof)).At d) :
    (full exterior).apply ((rule.input.change (earlierPath (roof := roof)).graph).apply point) =
      (cube exterior).apply ((input (roof := roof)).restrict point CubeSub.weaken, newestClock d) := by
  apply congrArg (cube exterior).apply
  refine Prod.ext ?_ rfl
  exact (congrArg (fun map => map.apply point) (rule.input.motion_graph (identity (roof := roof)))).trans
    (congrArg ((input (roof := roof)).restrict · CubeSub.weaken)
      (congrArg (fun map => map.apply point) (rule.input.change_id roof.apex)))

section Roof

def vertexRoof (side : Bool) : GuardedRoof source target := ((choiceApex source target roof).forward
  ((Choices source target roof).restrict exterior (CubeSub.close side))).strictRoof

/-- Use the actual first marked evaluation to turn the exterior path
    apex into an original strict roof. -/
def bridgeRoof : GuardedRoof source target :=
  ⟨apex exterior names,
    (lower exterior names).thenMap (vertexRoof exterior false).left,
    (lower exterior names).thenMap (vertexRoof exterior false).right,
    old.composeMarked (lower_marked exterior names) roof.cover⟩

abbrev mark {X Y : Model rule} (move : Arrow X Y) := old.Marked move.old

def bridgeLower : Cocycle.Refinement (D := category rule) mark (bridgeRoof exterior names) (vertexRoof exterior false) :=
  ⟨lower exterior names, rfl, rfl⟩

/-- The upper evaluation is a strict roof refinement when the earlier
    path evaluations commute with both old legs of the roof. -/
def bridgeUpper
    (left : old.models.thenDo (leg roof true) roof.left = old.models.thenDo (leg roof false) roof.left)
    (right : old.models.thenDo (leg roof true) roof.right = old.models.thenDo (leg roof false) roof.right) :
    Cocycle.Refinement (D := category rule) mark (bridgeRoof exterior names) (vertexRoof exterior true) :=
  ⟨upper exterior names, Arrow.ext left, Arrow.ext right⟩

private theorem homToTerminal {X Y : old.models.Obj} (terminal : Y = old.terminal.obj)
    (f g : old.models.Hom X Y) : f = g := by
  subst Y
  exact (old.terminal.unique f).trans (old.terminal.unique g).symm

/-- In particular, when both earlier endpoints are the chosen terminal
    object, every exterior edge gives a zigzag of original strict roofs. -/
def terminalBridgeUpper (left : source.old = old.terminal.obj) (right : target.old = old.terminal.obj) :
    Cocycle.Refinement (D := category rule) mark (bridgeRoof exterior names) (vertexRoof exterior true) :=
  bridgeUpper exterior names (homToTerminal left _ _) (homToTerminal right _ _)

end Roof

end
end NatCubical.Glue.Sections.SignatureNativeGuardedExteriorApexPath
