import CubicalSignatureNativeCheckedTorusPrefix
import CubicalSignatureNativeDeclaredLoopRead

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoops

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixMemberIdentitySemantics (evaluatedTotal)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (admitted installed universeRead universe_endpoint pointData pointRead loopCode
  retainedPoint retainedPoint_at pointValue_at)
open SignatureNativeCheckedLoopArrows (read_change read_projects)
open SignatureNativeCheckedPointedDisplays (point point_over chosenFamily retag_comp)
open SignatureNativeCheckedLoopDisplays (displayed reads_point readAttachment arrow_reads)
open SignatureNativePrefixGuardedFieldReference (retained_exact retained_family selected_value)
open SignatureNativePrefixLoopAttachment (Loop names mapAlong mapAlong_line maps_iff)
open SignatureNativeCodeLineGeometry (cylinderMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u

noncomputable section

set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev firstPrefix := SignatureNativeCheckedPointedLoop.installed site host (admitted site host converts)
private abbrev FirstModel := SignatureNativePrefixGuardedEndpoints.Model
  (SignatureNativeCheckedPointedLoop.boundary site host (admitted site host converts)).rule
private abbrev Model := SignatureNativePrefixGuardedEndpoints.Model
  (SignatureNativeCheckedTorusPrefix.boundary site host converts).rule
private abbrev firstSite := SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)
private abbrev arity := (firstSite site host converts).input
private abbrev motion := (pointData site host converts).motions
private abbrev selected := pointRead site host converts
private abbrev underlying (Y : FirstModel site host converts) :=
  SignatureNativeCheckedLoopDisplays.underlying site host (admitted site host converts) Y

private def parameter (Y : FirstModel site host converts) :
    Map (site.input.space (underlying site host converts Y).old) ((arity site host converts).space Y) :=
  ⟨fun probe => probe, fun _ _ => rfl⟩

variable (X : Model site host converts)

abbrev display := underlying site host converts X.old

private abbrev checkedBoundary := SignatureNativeCheckedTorusPrefix.boundary site host converts

private abbrev whole := SignatureNativeDeclaredLoopRead.whole (boundary := checkedBoundary site host converts)
  (universeRead site host converts) (motion site host converts) (selected site host converts) X

private def rawPoint : Map ((arity site host converts).space X.old)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old) :=
  (selected site host converts).value.map X.old

private abbrev whole_end := SignatureNativeDeclaredLoopRead.whole_end (boundary := checkedBoundary site host converts)
  (universeRead site host converts) (motion site host converts) (selected site host converts) X

private abbrev whole_projects := SignatureNativeDeclaredLoopRead.whole_projects (boundary := checkedBoundary site host converts)
  (universeRead site host converts) (motion site host converts) (selected site host converts) X

private theorem sharedFamily (Y : FirstModel site host converts) :
    (universeRead site host converts).endpoint.family Y =
      (SignatureNativeCheckedLoopDisplays.underlying site host (admitted site host converts) Y).family :=
  (congrArg (fun entry : Endpoint (arity site host converts) => entry.family Y)
    (universe_endpoint site host converts)).trans (displayed site host Y.old)

private def out (Y : FirstModel site host converts) :
    Map ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
      (underlying site host converts Y).total :=
  readSame (sharedFamily site host converts Y).symm

private theorem mapAt {A E : Context.{u}} {first next : Map A E} (agree : first = next)
    {d : Nat} (probe : A.At d) : first.apply probe = next.apply probe :=
  congrArg (fun map : Map A E => map.apply probe) agree

private theorem normalizePointAt {A : Context.{u}} {F G H K : Fibrant.{u+1,u} A}
    (chosen : G = F) (retained : H = G) (reached : K = H) {d : Nat}
    (previous : G.family.total.At d) (middle : H.family.total.At d) (current : K.family.total.At d)
    (previousRead : middle = (readSame retained).apply previous)
    (currentRead : current = (readSame reached).apply middle) :
    (readSame ((reached.trans retained).trans chosen).symm).apply current =
      (readSame chosen.symm).apply previous := by
  cases retained
  cases reached
  exact congrArg (readSame chosen.symm).apply (currentRead.trans previousRead)

private def secondPoint : Map (site.input.space (display site host converts X).old) (display site host converts X).total :=
  ((parameter site host converts X.old).thenMap (rawPoint site host converts X)).thenMap (out site host converts X.old)

/-- Both fourth-field endpoints read the very same original point. -/
theorem shared_point : secondPoint site host converts X = point site host X.old.old := by
  apply Map.equal_of_apply_eq
  intro d probe
  let argument := (parameter site host converts X.old).apply probe
  let codeEq := congrArg (fun entry : Endpoint (arity site host converts) => entry.family X.old)
    (universe_endpoint site host converts)
  let firstPoint := SignatureNativeCheckedPointedUniverse.declaration site host
  let chosen := chosenFamily site host X.old.old.old
  let retained := retained_family firstPoint X.old.old
  let earlier := X.old.old.value.apply probe
  let middle := (retainedPoint site host converts X.old).apply argument
  let current := (rawPoint site host converts X).apply argument
  have prior : middle = (readSame retained).apply earlier :=
    (retainedPoint_at site host converts X.old argument).trans
      (mapAt (selected_value firstPoint (admitted site host converts) X.old.old) probe)
  exact normalizePointAt chosen retained codeEq earlier middle current prior (pointValue_at site host converts X.old argument)

/-- The first loop is named by the original third declared field. -/
def firstLoop : Loop (display site host converts X).projection :=
  Loop.read (readAttachment site host (admitted site host converts) X.old)

theorem firstLoop_point : (firstLoop site host converts X).point = point site host X.old.old :=
  reads_point site host (admitted site host converts) X.old

private def splicePath {A B E F : Context.{u}} (input : Map A B) (line : Map B (paths E)) (move : Map E F) :
    Map A (paths F) := (input.thenMap line).thenMap (applyPaths move)

private theorem splice_end {A B E F : Context.{u}} (input : Map A B) (line : Map B (paths E)) (move : Map E F)
    (side : Bool) : (splicePath input line move).thenMap (endpoint F side) =
      (input.thenMap (line.thenMap (endpoint E side))).thenMap move :=
  Map.equal_of_apply_eq fun probe => move.natural (line.apply (input.apply probe)) (CubeSub.close side)

private theorem splice_projects {A B E F : Context.{u}} (input : Map A B) (back : Map B A)
    (line : Map B (paths E)) (move : Map E F) (oldOver : Map E B) (over : Map F A)
    (projected : line.thenMap (applyPaths oldOver) = constant B)
    (commutes : move.thenMap over = oldOver.thenMap back)
    (stays : input.thenMap back = Map.identityMap A) :
    (splicePath input line move).thenMap (applyPaths over) = constant A := by
  have mappedConstant : (constant B).thenMap (applyPaths back) = back.thenMap (constant A) :=
    Map.equal_of_apply_eq fun probe => (back.natural probe CubeSub.weaken).symm
  exact (congrArg (fun q => (input.thenMap line).thenMap (applyPaths q)) commutes).trans
    ((congrArg (fun q => (input.thenMap q).thenMap (applyPaths back)) projected).trans
      ((congrArg input.thenMap mappedConstant).trans (congrArg (fun q => q.thenMap (constant A)) stays)))

private theorem splice_natural {A B E F A' B' E' F' : Context.{u}}
    (input : Map A B) (line : Map B (paths E)) (out : Map E F)
    (input' : Map A' B') (line' : Map B' (paths E')) (out' : Map E' F')
    (base : Map A A') (rawBase : Map B B') (rawMove : Map E E') (move : Map F F')
    (parameterEq : base.thenMap input' = input.thenMap rawBase)
    (lineEq : line.thenMap (applyPaths rawMove) = rawBase.thenMap line')
    (outEq : rawMove.thenMap out' = out.thenMap move) :
    (splicePath input line out).thenMap (applyPaths move) = base.thenMap (splicePath input' line' out') := by
  exact (congrArg (fun map => (input.thenMap line).thenMap (applyPaths map)) outEq.symm).trans
    ((congrArg (fun map => (input.thenMap map).thenMap (applyPaths out')) lineEq).trans
      (congrArg (fun map => (map.thenMap line').thenMap (applyPaths out')) parameterEq.symm))

/-- Read the complete fourth-field line in the original shared display. -/
def secondPath : Map (site.input.space (display site host converts X).old) (paths (display site host converts X).total) :=
  @splicePath (site.input.space (display site host converts X).old) ((arity site host converts).space X.old)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old)
    (display site host converts X).total (parameter site host converts X.old) (whole site host converts X)
    (out site host converts X.old)

private theorem splice_end_fixed {A B E F : Context.{u}} (input : Map A B) (line : Map B (paths E)) (move : Map E F)
    (side : Bool) (oldPoint : Map B E) (point : Map A F) (ends : line.thenMap (endpoint E side) = oldPoint)
    (retained : (input.thenMap oldPoint).thenMap move = point) :
    (splicePath input line move).thenMap (endpoint F side) = point :=
  (splice_end input line move side).trans
    ((congrArg (fun map => (input.thenMap map).thenMap move) ends).trans retained)

private theorem raw_ends (side : Bool) :
    (whole site host converts X).thenMap
      (endpoint ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old) side) =
      rawPoint site host converts X :=
  whole_end site host converts X side

theorem secondPath_end (side : Bool) :
    (secondPath site host converts X).thenMap (endpoint (display site host converts X).total side) = point site host X.old.old :=
  @splice_end_fixed (site.input.space (display site host converts X).old) ((arity site host converts).space X.old)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old)
    (display site host converts X).total (parameter site host converts X.old) (whole site host converts X)
    (out site host converts X.old) side (rawPoint site host converts X) (point site host X.old.old)
    (raw_ends site host converts X side) (shared_point site host converts X)

private def returnParameter (Y : FirstModel site host converts) :
    Map ((arity site host converts).space Y) (site.input.space (underlying site host converts Y).old) :=
  ⟨fun probe => probe, fun _ _ => rfl⟩

private def rawProjection (Y : FirstModel site host converts) :
    Map ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) ((arity site host converts).space Y) :=
  ((universeRead site host converts).endpoint.family Y).family.projection

private theorem retag_projection_at {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    {d : Nat} (probe : G.family.total.At d) :
    F.family.projection.apply ((readSame same).apply probe) = G.family.projection.apply probe := by
  cases same
  rfl

private theorem out_projects : (out site host converts X.old).thenMap (display site host converts X).projection =
    (rawProjection site host converts X.old).thenMap (returnParameter site host converts X.old) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact @retag_projection_at ((arity site host converts).space X.old) (display site host converts X).family
    ((universeRead site host converts).endpoint.family X.old) (sharedFamily site host converts X.old).symm d probe

private theorem raw_projects :
    (whole site host converts X).thenMap (applyPaths (rawProjection site host converts X.old)) =
      constant ((arity site host converts).space X.old) :=
  whole_projects site host converts X

theorem secondPath_projects : (secondPath site host converts X).thenMap (applyPaths (display site host converts X).projection) =
    constant (site.input.space (display site host converts X).old) :=
  @splice_projects (site.input.space (display site host converts X).old) ((arity site host converts).space X.old)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old)
    (display site host converts X).total (parameter site host converts X.old) (returnParameter site host converts X.old)
    (whole site host converts X) (out site host converts X.old) (rawProjection site host converts X.old)
    (display site host converts X).projection (raw_projects site host converts X) (out_projects site host converts X) rfl

private def secondRelative : RelativeMapHomotopy (Map.identityMap _) (display site host converts X).projection where
  line := (secondPath site host converts X).apply
  lineAt point := congrArg (fun map => map.apply point) (secondPath_projects site host converts X)
  natural point sub := (secondPath site host converts X).natural point sub

def secondLoop : Loop (display site host converts X).projection :=
  Loop.ofRelative (secondRelative site host converts X) (point site host X.old.old) (point_over site host X.old.old)
    (secondPath_end site host converts X)

theorem secondLoop_point : (secondLoop site host converts X).point = point site host X.old.old := rfl

theorem secondLoop_path : (secondLoop site host converts X).pathMap = secondPath site host converts X := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact congrArg (fun hom => hom.line probe)
    (Loop.asRelative_ofRelative (secondRelative site host converts X) (point site host X.old.old) (point_over site host X.old.old)
      (secondPath_end site host converts X))

section Maps

/-- The earlier ordinary display map underlying a strict four-field map. -/
abbrev familyArrow {X Y : Model site host converts}
    (f : SignatureNativePrefixGuardedEndpoints.Arrow X Y) :
    SignatureNativePrefixUniverseModels.Arrow (display site host converts X) (display site host converts Y) :=
  f.old.old.old

private theorem change_label {B : Context.{u}} {C : PrincipalMatching.SortCategory}
    {carrier : PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization.Functor
      C (SignatureNativeDependentSorts.category B)}
    {P : SignatureNativePrefixPaths.Paths carrier} {S : SignatureNativePrefixExpressions.Shape P}
    {L R : Endpoint S} (same : L = R) {outputs : ∀ X, Fibrant.{u+1,u} (S.space X)}
    (label : ∀ X, R.family X = outputs X) {X Y : C.Obj} (f : C.Hom X Y)
    (map : Map (outputs X).family.total (outputs Y).family.total)
    (commutes : (R.change f).value.thenMap (readSame (label Y).symm) =
      (readSame (label X).symm).thenMap map) :
    (L.change f).value.thenMap (readSame ((congrArg (fun entry : Endpoint S => entry.family Y) same).trans (label Y)).symm) =
      (readSame ((congrArg (fun entry : Endpoint S => entry.family X) same).trans (label X)).symm).thenMap map := by
  cases same
  exact commutes

private theorem prior_change {X Y : (pointed site host).models.Obj} (f : (pointed site host).models.Hom X Y) :
    (((SignatureNativeCheckedPointedLoop.code site host).endpoint.change f).value).thenMap
        (readSame (displayed site host Y).symm) =
      (readSame (displayed site host X).symm).thenMap f.old.value.value :=
  change_label (retained_exact (SignatureNativeCheckedPointedUniverse.declaration site host))
    (fun model => chosenFamily site host model.old) f f.old.value.value
    (SignatureNativeCheckedPointedDisplays.out_change site host f.old)

private def rawMove {X Y : FirstModel site host converts} (f : SignatureNativePrefixGuardedEndpoints.Arrow X Y) :
    Map ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) :=
  ((universeRead site host converts).endpoint.change f).value

private theorem out_change {X Y : FirstModel site host converts} (f : SignatureNativePrefixGuardedEndpoints.Arrow X Y) :
    (rawMove site host converts f).thenMap (out site host converts Y) =
      (out site host converts X).thenMap f.old.old.value.value :=
  change_label (universe_endpoint site host converts) (fun model => displayed site host model.old) f
    f.old.old.value.value (prior_change site host f.old)

private theorem parameter_natural {X Y : FirstModel site host converts}
    (f : SignatureNativePrefixGuardedEndpoints.Arrow X Y) :
    (site.input.change f.old.old.old).thenMap (parameter site host converts Y) =
      (parameter site host converts X).thenMap ((arity site host converts).change f) := rfl

variable {X Y : Model site host converts} (f : SignatureNativePrefixGuardedEndpoints.Arrow X Y)

theorem secondPath_natural : (secondPath site host converts X).thenMap (applyPaths (familyArrow site host converts f).value.value) =
    (site.input.change (familyArrow site host converts f).old).thenMap (secondPath site host converts Y) :=
  splice_natural (parameter site host converts X.old) (whole site host converts X) (out site host converts X.old)
    (parameter site host converts Y.old) (whole site host converts Y) (out site host converts Y.old)
    (site.input.change (familyArrow site host converts f).old) ((arity site host converts).change f.old)
    (rawMove site host converts f.old) (familyArrow site host converts f).value.value
    (parameter_natural site host converts f.old)
    (SignatureNativeDeclaredLoopRead.whole_natural (boundary := checkedBoundary site host converts)
      (universeRead site host converts) (motion site host converts) (selected site host converts) X f)
    (out_change site host converts f.old)

theorem point_natural : (point site host X.old.old).thenMap (familyArrow site host converts f).value.value =
    (site.input.change (familyArrow site host converts f).old).thenMap (point site host Y.old.old) :=
  SignatureNativeCheckedPointedDisplays.readArrow site host f.old.old

theorem firstLoop_natural : (firstLoop site host converts X).line.thenMap (familyArrow site host converts f).value.value =
    (cylinderMap (site.input.change (familyArrow site host converts f).old)).thenMap (firstLoop site host converts Y).line :=
  (congrArg (names (site.input.space (display site host converts X).old)).thenMap
    (arrow_reads site host (admitted site host converts) f.old)).trans
      (congrArg (fun map => map.thenMap (readAttachment site host (admitted site host converts) Y.old).value)
        (mapAlong_line (site.input.change (familyArrow site host converts f).old)))

theorem secondLoop_natural : (secondLoop site host converts X).line.thenMap (familyArrow site host converts f).value.value =
    (cylinderMap (site.input.change (familyArrow site host converts f).old)).thenMap (secondLoop site host converts Y).line := by
  let old := secondLoop site host converts X
  let next := secondLoop site host converts Y
  let arityMap := site.input.change (familyArrow site host converts f).old
  let familyMap := (familyArrow site host converts f).value.value
  have pathsAgree : old.pathMap.thenMap (applyPaths familyMap) = arityMap.thenMap next.pathMap :=
    (congrArg (fun map => map.thenMap (applyPaths familyMap)) (secondLoop_path site host converts X)).trans
      ((secondPath_natural site host converts f).trans (congrArg arityMap.thenMap (secondLoop_path site host converts Y)).symm)
  have square := (maps_iff arityMap familyMap old next).2 pathsAgree
  exact (congrArg (names _).thenMap square).trans
    (congrArg (fun map => map.thenMap next.name.value) (mapAlong_line arityMap))

end Maps

section Reverse

private theorem undo_splice {A B E F : Context.{u}}
    (input : Map A B) (back : Map B A) (move : Map E F) (inverse : Map F E)
    (line : Map B (paths E)) (base : back.thenMap input = Map.identityMap B)
    (family : move.thenMap inverse = Map.identityMap E) :
    splicePath back (splicePath input line move) inverse = line := by
  change (((back.thenMap input).thenMap line).thenMap (applyPaths (move.thenMap inverse))) = line
  rw [base, family]
  rfl

private theorem retag_cancel {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap G.family.total := by
  cases same
  rfl

private theorem retag_cancel_at {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    {d : Nat} (probe : F.family.total.At d) :
    (readSame same).apply ((readSame same.symm).apply probe) = probe := by
  cases same
  rfl

private abbrev backFamily (Y : FirstModel site host converts) :=
  readSame (sharedFamily site host converts Y)

private theorem backFamily_projects (Y : FirstModel site host converts) :
    (backFamily site host converts Y).thenMap (rawProjection site host converts Y) =
      ((underlying site host converts Y).projection).thenMap (parameter site host converts Y) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact retag_projection_at (sharedFamily site host converts Y) (d := d) probe

private def reflexiveModel (Y : FirstModel site host converts) : Model site host converts :=
  SignatureNativeDeclaredLoopRead.write (naming := (pointData site host converts).naming)
    (universeRead site host converts) (motion site host converts) (selected site host converts) Y
    (SignatureNativeDeclaredLoopRead.reflexiveLine
      (universeRead site host converts) (motion site host converts) (selected site host converts) Y)

private def backPointMap (Y : FirstModel site host converts) :
    Map ((arity site host converts).space Y)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) :=
  @Map.thenMap ((arity site host converts).space Y) (underlying site host converts Y).total
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
    ((returnParameter site host converts Y).thenMap (point site host Y.old)) (backFamily site host converts Y)

private def rawPointAt (Y : FirstModel site host converts) :
    Map ((arity site host converts).space Y)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) :=
  (selected site host converts).value.map Y

private def normalizedPointAt (Y : FirstModel site host converts) :
    Map (site.input.space (underlying site host converts Y).old) (underlying site host converts Y).total :=
  ((parameter site host converts Y).thenMap (rawPointAt site host converts Y)).thenMap (out site host converts Y)

private theorem normalizedPoint_reads (Y : FirstModel site host converts) :
    normalizedPointAt site host converts Y = point site host Y.old :=
  shared_point site host converts (reflexiveModel site host converts Y)

private theorem undo_point {A B E F : Context.{u}}
    (input : Map A B) (back : Map B A) (move : Map E F) (inverse : Map F E)
    (before : Map B E) (after : Map A F) (reads : (input.thenMap before).thenMap move = after)
    (base : back.thenMap input = Map.identityMap B) (family : move.thenMap inverse = Map.identityMap E) :
    (back.thenMap after).thenMap inverse = before := by
  rw [← reads]
  change (((back.thenMap input).thenMap before).thenMap (move.thenMap inverse)) = before
  rw [base, family]
  rfl

private theorem parameter_cancel (Y : FirstModel site host converts) :
    (returnParameter site host converts Y).thenMap (parameter site host converts Y) =
      Map.identityMap ((arity site host converts).space Y) := rfl

private theorem parameter_cancel_other (Y : FirstModel site host converts) :
    (parameter site host converts Y).thenMap (returnParameter site host converts Y) =
      Map.identityMap (site.input.space (underlying site host converts Y).old) := rfl

private theorem family_cancel (Y : FirstModel site host converts) :
    (out site host converts Y).thenMap (backFamily site host converts Y) =
      Map.identityMap ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact @retag_cancel_at ((arity site host converts).space Y) ((universeRead site host converts).endpoint.family Y)
    (underlying site host converts Y).family (sharedFamily site host converts Y) d probe

private theorem family_cancel_other (Y : FirstModel site host converts) :
    (backFamily site host converts Y).thenMap (out site host converts Y) =
      Map.identityMap (underlying site host converts Y).total :=
  @retag_cancel ((arity site host converts).space Y) ((universeRead site host converts).endpoint.family Y)
    (underlying site host converts Y).family (sharedFamily site host converts Y)

private theorem backPoint (Y : FirstModel site host converts) :
    backPointMap site host converts Y = rawPointAt site host converts Y :=
  @undo_point (site.input.space (underlying site host converts Y).old) ((arity site host converts).space Y)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
    (underlying site host converts Y).total
    (parameter site host converts Y) (returnParameter site host converts Y)
    (out site host converts Y) (backFamily site host converts Y)
    (rawPointAt site host converts Y) (point site host Y.old)
    (normalizedPoint_reads site host converts Y) (parameter_cancel site host converts Y) (family_cancel site host converts Y)

variable (Y : FirstModel site host converts) (line : Loop (underlying site host converts Y).projection)
  (fixes : line.point = point site host Y.old)

private def backPath : Map ((arity site host converts).space Y)
    (paths ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)) :=
  @splicePath ((arity site host converts).space Y) (site.input.space (underlying site host converts Y).old)
    (underlying site host converts Y).total ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
    (returnParameter site host converts Y) line.pathMap (backFamily site host converts Y)

private theorem reverse_end {A B E F : Context.{u}} (input : Map B A) (line : Map A (paths F))
    (move : Map F E) (side : Bool) (point : Map A F) (oldPoint : Map B E)
    (ends : line.thenMap (endpoint F side) = point) (stored : (input.thenMap point).thenMap move = oldPoint) :
    (splicePath input line move).thenMap (endpoint E side) = oldPoint :=
  splice_end_fixed input line move side point oldPoint ends stored

private theorem reverse_projects {A B E F : Context.{u}} (input : Map B A) (forward : Map A B)
    (line : Map A (paths F)) (move : Map F E) (newOver : Map F A) (oldOver : Map E B)
    (oldIndex : line.thenMap (applyPaths newOver) = constant A)
    (projected : move.thenMap oldOver = newOver.thenMap forward)
    (inverse : input.thenMap forward = Map.identityMap B) :
    (splicePath input line move).thenMap (applyPaths oldOver) = constant B :=
  splice_projects input forward line move newOver oldOver oldIndex projected inverse

private theorem loopPath_projects {A F : Context.{u}} {projection : Map F A} (line : Loop projection) :
    line.pathMap.thenMap (applyPaths projection) = constant A :=
  Map.equal_of_apply_eq fun probe => line.asRelative.lineAt probe

include fixes in
private theorem backPath_signed (side : Bool) :
    (backPath site host converts Y line).thenMap
        (endpoint ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) side) =
      rawPointAt site host converts Y :=
  @reverse_end (site.input.space (underlying site host converts Y).old) ((arity site host converts).space Y)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
    (underlying site host converts Y).total
    (returnParameter site host converts Y) line.pathMap (backFamily site host converts Y) side
    (point site host Y.old) (rawPointAt site host converts Y)
    ((line.relative_end side).trans fixes) (backPoint site host converts Y)

private theorem backPath_projects :
    (backPath site host converts Y line).thenMap (applyPaths (rawProjection site host converts Y)) =
      constant ((arity site host converts).space Y) :=
  @reverse_projects (site.input.space (underlying site host converts Y).old) ((arity site host converts).space Y)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
    (underlying site host converts Y).total
    (returnParameter site host converts Y) (parameter site host converts Y) line.pathMap
    (backFamily site host converts Y) (underlying site host converts Y).projection (rawProjection site host converts Y)
    (loopPath_projects line) (backFamily_projects site host converts Y) rfl

private def storedLine : SignatureNativeDeclaredLoopRead.LinesAt
    (universeRead site host converts) (motion site host converts) (selected site host converts) Y := by
  refine SignatureNativeDeclaredLoopRead.linesOf (universeRead site host converts) (motion site host converts)
    (selected site host converts) Y (backPath site host converts Y line) ?_ ?_
  · intro side
    exact backPath_signed site host converts Y line fixes side
  · exact backPath_projects site host converts Y line

/-- Name the second loop as a field of the actual native four-declaration
    context, over the original first loop and the same chosen universe. -/
def ofSecondLoop : Model site host converts :=
  SignatureNativeDeclaredLoopRead.write (naming := (pointData site host converts).naming)
    (universeRead site host converts) (motion site host converts) (selected site host converts) Y
    (storedLine site host converts Y line fixes)

theorem ofSecondLoop_old : (ofSecondLoop site host converts Y line fixes).old = Y := rfl

private theorem pathMap_injective {A E : Context.{u}} {projection : Map E A} {first next : Loop projection}
    (same : first.pathMap = next.pathMap) : first = next := by
  have exactName : first.name = next.name := FamilyMap.equal_of_value_eq fun probe =>
    mapAt ((maps_iff (Map.identityMap A) (Map.identityMap E) first next).2 same) probe
  exact first.read_name.symm.trans ((congrArg Loop.read exactName).trans next.read_name)

private theorem ofSecondLoop_whole : whole site host converts (ofSecondLoop site host converts Y line fixes) =
    backPath site host converts Y line :=
  SignatureNativeDeclaredLoopRead.write_whole (naming := (pointData site host converts).naming)
    (universeRead site host converts) (motion site host converts) (selected site host converts) Y
    (storedLine site host converts Y line fixes)

theorem read_ofSecondLoop : secondLoop site host converts (ofSecondLoop site host converts Y line fixes) = line := by
  apply pathMap_injective
  exact (secondLoop_path site host converts (ofSecondLoop site host converts Y line fixes)).trans
    ((congrArg (fun map => splicePath (parameter site host converts Y) map (out site host converts Y))
      (ofSecondLoop_whole site host converts Y line fixes)).trans
      (@undo_splice ((arity site host converts).space Y) (site.input.space (underlying site host converts Y).old)
        (underlying site host converts Y).total ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y)
        (returnParameter site host converts Y) (parameter site host converts Y)
        (backFamily site host converts Y) (out site host converts Y) line.pathMap (parameter_cancel_other site host converts Y)
        (family_cancel_other site host converts Y)))

end Reverse

private theorem undo_splice_after {A B E F : Context.{u}}
    (input : Map A B) (back : Map B A) (move : Map E F) (inverse : Map F E)
    (line : Map B (paths E)) (read : Map A (paths F)) (same : read = splicePath input line move)
    (base : back.thenMap input = Map.identityMap B) (family : move.thenMap inverse = Map.identityMap E) :
    splicePath back read inverse = line :=
  (congrArg (fun map => splicePath back map inverse) same).trans
    (undo_splice input back move inverse line base family)

private theorem backPath_read (X : Model site host converts) :
    backPath site host converts X.old (secondLoop site host converts X) = whole site host converts X :=
  @undo_splice_after (site.input.space (display site host converts X).old) ((arity site host converts).space X.old)
    ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old) (display site host converts X).total
    (parameter site host converts X.old) (returnParameter site host converts X.old)
    (out site host converts X.old) (backFamily site host converts X.old) (whole site host converts X)
    (secondLoop site host converts X).pathMap (secondLoop_path site host converts X)
    (parameter_cancel site host converts X.old) (family_cancel site host converts X.old)

private theorem reinstall_reads (X : Model site host converts) :
    whole site host converts
      (ofSecondLoop site host converts X.old (secondLoop site host converts X) (secondLoop_point site host converts X)) =
      whole site host converts X :=
  (ofSecondLoop_whole site host converts X.old (secondLoop site host converts X)
    (secondLoop_point site host converts X)).trans (backPath_read site host converts X)

theorem ofSecondLoop_read (X : Model site host converts) :
    ofSecondLoop site host converts X.old (secondLoop site host converts X) (secondLoop_point site host converts X) = X := by
  let rebuilt := ofSecondLoop site host converts X.old (secondLoop site host converts X) (secondLoop_point site host converts X)
  refine SignatureNativeDeclaredLoopRead.model_ext (site := firstSite site host converts)
    (naming := (pointData site host converts).naming) (boundary := checkedBoundary site host converts)
    (universeRead site host converts) (motion site host converts) (selected site host converts) rebuilt (Y := X) ?_ ?_
  · rfl
  · exact heq_of_eq (reinstall_reads site host converts X)

theorem ofSecondLoop_congr {Y Z : FirstModel site host converts} (same : Y = Z)
    {first : Loop (underlying site host converts Y).projection}
    {next : Loop (underlying site host converts Z).projection}
    (lines : HEq first next)
    (firstPoint : first.point = point site host Y.old) (nextPoint : next.point = point site host Z.old) :
    ofSecondLoop site host converts Y first firstPoint = ofSecondLoop site host converts Z next nextPoint := by
  cases same
  cases lines
  rfl

private theorem splice_reflect {A B E F A' B' E' F' : Context.{u}}
    (input : Map A B) (back : Map B A) (line : Map B (paths E)) (out : Map E F)
    (input' : Map A' B') (line' : Map B' (paths E')) (out' : Map E' F') (back' : Map F' E')
    (base : Map A A') (rawBase : Map B B') (rawMove : Map E E') (move : Map F F')
    (parameterEq : base.thenMap input' = input.thenMap rawBase)
    (outEq : rawMove.thenMap out' = out.thenMap move)
    (baseInverse : back.thenMap input = Map.identityMap B)
    (displayInverse : out'.thenMap back' = Map.identityMap E')
    (normalized : (splicePath input line out).thenMap (applyPaths move) = base.thenMap (splicePath input' line' out')) :
    line.thenMap (applyPaths rawMove) = rawBase.thenMap line' := by
  have left : splicePath input (line.thenMap (applyPaths rawMove)) out' =
      (splicePath input line out).thenMap (applyPaths move) :=
    congrArg (fun map => (input.thenMap line).thenMap (applyPaths map)) outEq
  have right : base.thenMap (splicePath input' line' out') = splicePath input (rawBase.thenMap line') out' :=
    congrArg (fun map => (map.thenMap line').thenMap (applyPaths out')) parameterEq
  have same := congrArg (fun map => splicePath back map back') (left.trans (normalized.trans right))
  exact (undo_splice input back out' back' (line.thenMap (applyPaths rawMove)) baseInverse displayInverse).symm.trans
    (same.trans (undo_splice input back out' back' (rawBase.thenMap line') baseInverse displayInverse))

private abbrev reverseMove {X Y : (firstPrefix site host converts).models.Obj}
    (f : (firstPrefix site host converts).models.Hom X Y) :
    Map ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y) :=
  SignatureNativeDeclaredLoopRead.earlierMove (universeRead site host converts) (motion site host converts) (X := X) (Y := Y) f

private theorem rawArrow_preserves {X Y : Model site host converts}
    (f : SignatureNativePrefixGuardedEndpoints.Arrow X.old Y.old)
    (commutes : (secondPath site host converts X).thenMap (applyPaths f.old.old.value.value) =
      (site.input.change f.old.old.old).thenMap (secondPath site host converts Y)) :
    (whole site host converts X).thenMap (applyPaths (reverseMove site host converts (X := X.old) (Y := Y.old) f)) =
      ((arity site host converts).change f).thenMap (whole site host converts Y) :=
  @splice_reflect (site.input.space (display site host converts X).old) ((arity site host converts).space X.old)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space X.old)
      (display site host converts X).total
      (site.input.space (display site host converts Y).old) ((arity site host converts).space Y.old)
      ((evaluatedTotal (universeRead site host converts) (motion site host converts)).space Y.old)
      (display site host converts Y).total
      (parameter site host converts X.old) (returnParameter site host converts X.old)
      (whole site host converts X) (out site host converts X.old)
      (parameter site host converts Y.old) (whole site host converts Y) (out site host converts Y.old)
      (backFamily site host converts Y.old)
      (site.input.change f.old.old.old) ((arity site host converts).change f)
      (reverseMove site host converts (X := X.old) (Y := Y.old) f) f.old.old.value.value
      (parameter_natural site host converts f) (out_change site host converts f) (parameter_cancel site host converts X.old)
      (family_cancel site host converts Y.old) commutes

/-- A strict earlier arrow that preserves the normalized second loop
    lifts to an arrow of the actual four-field telescope. -/
def ofSecondLoopArrow {X Y : Model site host converts} (f : SignatureNativePrefixGuardedEndpoints.Arrow X.old Y.old)
    (commutes : (secondPath site host converts X).thenMap (applyPaths f.old.old.value.value) =
      (site.input.change f.old.old.old).thenMap (secondPath site host converts Y)) :
    SignatureNativePrefixGuardedEndpoints.Arrow X Y :=
  @SignatureNativeDeclaredLoopRead.arrowOfLines B (firstPrefix site host converts) _ host (firstSite site host converts)
    (.variable 2) (.variable 1) (universeRead site host converts) (motion site host converts) (selected site host converts)
    (pointData site host converts).naming (checkedBoundary site host converts) X Y f
    (rawArrow_preserves site host converts (X := X) (Y := Y) f commutes)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoops
