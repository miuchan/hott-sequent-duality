import CubicalSignatureNativeGuardedStationaryFieldPaths
import CubicalSignatureNativeGuardedChoiceNerve

namespace NatCubical.Glue.Sections.SignatureNativeGuardedWholeFieldPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof Choices jointMap jointRequest joint_wall)
open SignatureNativeGuardedStationaryFieldPaths (Field model)
open SignatureNativeGuardedChoiceNerve (Object readRoof restrict)
open SignatureNativeGuardedCellCorners (fixedRequest choice_whole choice_guard)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureAlgebraMapCubes (forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {X : old.models.Obj}

private abbrev input := rule.input.space X
private abbrev result := (entry.family X).family.total
private abbrev projection := (entry.family X).family.projection
private abbrev guard := rule.guard.space X

/-- A whole exterior field path has both actual ends, result index,
    and the literal original guard along the whole clock. -/
structure Whole (first next : Field rule X) where
  value : Map (Cylinder (input (rule := rule) (X := X))) (result (entry := entry) (X := X))
  index : value.thenMap (projection (entry := entry) (X := X)) = (forget _ 1).thenMap (rule.result.map X)
  boundary : ∀ {d} (point : (guard (rule := rule) (X := X)).At d) (clock : (representable 1).At d),
      value.apply ((rule.includeGuard.map X).apply point, clock) = (rule.boundary.map X).apply point
  lower : (endpointMap _ false).thenMap value = first.value
  upper : (endpointMap _ true).thenMap value = next.value

private abbrev variableClock (degree : Nat) : (representable 1).At (degree + 1) :=
  Quot.mk _ (fun _ => .literal 0 true)

/-- Evaluate at the very same newest dimension as the actual moving
    arity, with no evaluation at an exterior vertex. -/
def variableClockMap (A : Context.{u}) : Map (paths A) (paths (Cylinder A)) where
  apply {d} value := (value, variableClock d)
  natural _ _ := Prod.ext rfl rfl

theorem variableClock_end (A : Context.{u}) (side : Bool) :
    (variableClockMap A).thenMap (endpoint (Cylinder A) side) = (endpoint A side).thenMap (endpointMap A side) :=
  Map.equal_of_apply_eq fun _ => Prod.ext rfl (by cases side <;> rfl)

theorem applyPaths_end {A E : Context.{u}} (f : Map A E) (side : Bool) :
    (applyPaths f).thenMap (endpoint E side) = (endpoint A side).thenMap f :=
  Map.equal_of_apply_eq fun point => f.natural point (CubeSub.close side)

variable {first next : Field rule X} (whole : Whole first next) (names : Naming entry motion)

private abbrev identity := old.models.id X
private abbrev path := old.paths (identity (old := old) (X := X))
private abbrev site := rule.input.space (path (old := old) (X := X)).apex

def trajectory : Map (site (rule := rule) (X := X)) (paths (result (entry := entry) (X := X))) :=
  ((rule.input.motion (identity (X := X))).thenMap (variableClockMap (input (rule := rule) (X := X)))).thenMap (applyPaths whole.value)

private theorem trajectory_base :
    (trajectory whole).thenMap (applyPaths (projection (entry := entry) (X := X))) =
      (rule.result.map (path (X := X)).apex).thenMap (D.motion (identity (X := X))) :=
  (congrArg (fun map => ((rule.input.motion (identity (X := X))).thenMap (variableClockMap (input (rule := rule) (X := X)))).thenMap
    (applyPaths map)) whole.index).trans (rule.result.preserves (identity (X := X))).symm

private theorem trajectory_end (side : Bool) : (trajectory whole).thenMap (endpoint _ side) =
    (if side then rule.input.change (path (X := X)).right else rule.input.change (path (X := X)).left).thenMap
      (if side then next.value else first.value) := by
  have through := congrArg (((rule.input.motion (identity (X := X))).thenMap (variableClockMap (input (rule := rule) (X := X)))).thenMap)
    (applyPaths_end whole.value side)
  have independent := congrArg (fun map => ((rule.input.motion (identity (X := X))).thenMap map).thenMap whole.value)
    (variableClock_end (input (rule := rule) (X := X)) side)
  have actual : (rule.input.motion (identity (X := X))).thenMap (endpoint _ side) =
      if side then rule.input.change (path (X := X)).right else rule.input.change (path (X := X)).left := by
    cases side
    · exact (rule.input.motion_lower (identity (X := X))).trans (congrArg (rule.input.change (path (X := X)).left).thenMap (rule.input.change_id X))
    · exact rule.input.motion_upper (identity (X := X))
  have chosen : (endpointMap _ side).thenMap whole.value = if side then next.value else first.value := by
    cases side
    · exact whole.lower
    · exact whole.upper
  exact through.trans (independent.trans ((congrArg (fun map => map.thenMap ((endpointMap _ side).thenMap whole.value)) actual).trans
    (congrArg (if side then rule.input.change (path (X := X)).right else rule.input.change (path (X := X)).left).thenMap chosen)))

private theorem whole_boundary {d : Nat} (p : (guard (rule := rule) (X := X)).At d) (clock : (representable 1).At d) :
    whole.value.apply ((rule.includeGuard.map X).apply p, clock) = (rule.boundary.map X).apply p :=
  whole.boundary p clock

private theorem trajectory_guard :
    (rule.includeGuard.map (path (X := X)).apex).thenMap (trajectory whole) = (rule.boundary.map (path (X := X)).apex).thenMap (motion.value (identity (X := X))) := by
  apply Map.equal_of_apply_eq
  intro d point
  let map := rule.guard.motion (identity (X := X))
  have arityReads := congrArg (fun map => map.apply point) (rule.includeGuard.preserves (identity (X := X)))
  have boundaryReads := congrArg (fun map => map.apply point) (rule.boundary.preserves (identity (X := X)))
  exact (congrArg (fun value => whole.value.apply (value, variableClock d)) arityReads).trans
    ((whole_boundary whole (map.apply point) (variableClock d)).trans boundaryReads.symm)

private def request : Request entry (identity (X := X)) (site (rule := rule) (X := X)) where
  base := rule.result.map (path (X := X)).apex
  cap := (rule.input.change (path (X := X)).left).thenMap first.value
  full := trajectory whole
  cap_over := (congrArg (rule.input.change (path (X := X)).left).thenMap first.atIndex).trans (rule.result.natural (path (X := X)).left).symm
  full_over := trajectory_base whole
  starts := (trajectory_end whole false).trans
    (congrArg ((rule.input.change (path (X := X)).left).thenMap first.value).thenMap (entry.map_id X)).symm

private abbrev named := names.value (identity (X := X)) (request whole)

private theorem named_guard :
    (rule.includeGuard.map (path (X := X)).apex).thenMap (named whole names) = rule.boundary.map (path (X := X)).apex := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := (rule.includeGuard.map (path (X := X)).apex).apply point
  apply names.ext (identity (X := X))
  · exact (congrArg (fun map => map.apply p) (names.atBase (identity (X := X)) (request whole))).trans
      (congrArg (fun arrow => (arrow.map (path (X := X)).apex).apply point) rule.describes).symm
  · let earlier := (rule.guard.change (path (X := X)).left).apply point
    have keep := congrArg (fun map => map.apply point) (rule.includeGuard.natural (path (X := X)).left)
    exact (congrArg (fun map => map.apply p) (names.atCap (identity (X := X)) (request whole))).trans
      ((congrArg first.value.apply keep.symm).trans
        ((congrArg (fun map => map.apply earlier) first.atGuard).trans
          (congrArg (fun map => map.apply point) (rule.boundary.natural (path (X := X)).left)).symm))
  · exact (congrArg (fun map => map.apply p) (names.atFull (identity (X := X)) (request whole))).trans
      (congrArg (fun map => map.apply point) (trajectory_guard whole))

/-- A prescribed whole exterior field path is realized as an actual
    guarded model over the native old identity mapping path. -/
def realize : Model rule :=
  ⟨(path (X := X)).apex, named whole names, names.atBase (identity (X := X)) (request whole), named_guard whole names⟩

def left : Arrow (realize whole names) (model first) :=
  ⟨(path (X := X)).left, names.atCap (identity (X := X)) (request whole)⟩

def right : Arrow (realize whole names) (model next) :=
  ⟨(path (X := X)).right, (congrArg (named whole names).thenMap (motion.upper (identity (X := X)))).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint _ true)) (names.atFull (identity (X := X)) (request whole))).trans
      (trajectory_end whole true))⟩

theorem realized_trajectory : (realize whole names).value.thenMap (motion.value (identity (X := X))) = trajectory whole :=
  names.atFull (identity (X := X)) (request whole)

section Choices

variable {source target : Model rule} (chosen : Object source target 1)

/-- Read an actual signed vertex as an original strict guarded roof. -/
def atEnd (side : Bool) : GuardedRoof source target :=
  readRoof ((restrict (CubeSub.close side)).obj chosen)

def ofModel (M : Model rule) : Field rule M.old := ⟨M.value, M.over, M.onBoundary⟩

private abbrev condition := fixedRequest (rule.originalArity.face chosen.1.apex) (jointMap source target chosen.1)
  (jointRequest source target chosen.1) (rule.boundary.map chosen.1.apex) (joint_wall source target chosen.1)

/-- The strict signed readback evaluates the full exterior field at the
    specified literal clock endpoint. -/
theorem exterior_end (side : Bool) : (atEnd chosen side).apex.value =
    (endpointMap (rule.input.space chosen.1.apex) side).thenMap chosen.2.val.2 := by
  apply Map.equal_of_apply_eq
  intro degree point
  apply congrArg chosen.2.val.2.apply
  change (point, Quot.mk CubeEquivalent ((CubeSub.close side : CubeSub 1 0).thenDo (Fin.elim0 : CubeSub 0 degree))) =
    (point, RelativeMapHomotopy.endPosition side)
  apply congrArg (Prod.mk point)
  apply congrArg (Quot.mk _)
  funext axis
  have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  subst axis
  cases side <;> rfl

/-- The literal exterior edge over an old roof gives a whole path, with
    its two actual strict read-backs through the original rank-zero chart. -/
def ofChoice : Whole (ofModel (atEnd chosen false).apex) (ofModel (atEnd chosen true).apex) where
  value := chosen.2.val.2
  index := Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1.val.2)
    (choice_whole (rule.originalArity.face chosen.1.apex) _ (condition chosen) chosen.2)
  boundary point clock := congrArg (fun map => map.apply (point, clock))
    (choice_guard (rule.originalArity.face chosen.1.apex) _ (condition chosen) chosen.2)
  lower := (exterior_end chosen false).symm
  upper := (exterior_end chosen true).symm

theorem choice_left {d : Nat} (point : (Cylinder (rule.input.space chosen.1.apex)).At d) :
    (entry.change chosen.1.left).value.apply (chosen.2.val.2.apply point) =
      source.value.apply ((rule.input.change chosen.1.left).apply point.1) :=
  congrArg (fun map => (map.apply point).val.1.val.1)
    (choice_whole (rule.originalArity.face chosen.1.apex) _ (condition chosen) chosen.2)

theorem choice_right {d : Nat} (point : (Cylinder (rule.input.space chosen.1.apex)).At d) :
    (entry.change chosen.1.right).value.apply (chosen.2.val.2.apply point) =
      target.value.apply ((rule.input.change chosen.1.right).apply point.1) :=
  congrArg (fun map => (map.apply point).val.2.val.1)
    (choice_whole (rule.originalArity.face chosen.1.apex) _ (condition chosen) chosen.2)

end Choices

end
end NatCubical.Glue.Sections.SignatureNativeGuardedWholeFieldPaths
