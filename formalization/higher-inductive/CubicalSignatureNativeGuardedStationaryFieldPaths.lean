import CubicalSignatureNativeGuardedStationaryUniquenessLimit
import CubicalSignatureNativePrefixGuardedMappingSections
import CubicalSignatureNativeGuardedEndpointRoofLifting

namespace NatCubical.Glue.Sections.SignatureNativeGuardedStationaryFieldPaths

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof)
open SignatureNativePrefixGuardedMappingSections (Section)
open SignatureNativeGuardedEndpointRoofLifting (FieldRoof)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

abbrev Field (X : old.models.Obj) := Section (rule.originalArity.face X) (rule.result.map X)
  (entry.family X).family.projection (rule.boundary.map X)

variable {rule} {X : old.models.Obj}

def model (sectionValue : Field rule X) : Model rule :=
  ⟨X, sectionValue.value, sectionValue.atIndex, sectionValue.atGuard⟩

variable (first next : Field rule X) (names : Naming entry motion)

private abbrev identity (_first : Field rule X) := old.models.id X
private abbrev path (_first : Field rule X) := old.paths (old.models.id X)
private abbrev S (first : Field rule X) := rule.input.space (path first).apex
private abbrev E (_first : Field rule X) := (entry.family X).family.total
private abbrev projection (_first : Field rule X) := (entry.family X).family.projection
private abbrev idx (first : Field rule X) := rule.result.map (path first).apex
private abbrev face (first : Field rule X) := rule.originalArity.face (path first).apex

private def leg (first : Field rule X) : Bool → old.models.Hom (path first).apex X
  | false => (path first).left
  | true => (path first).right

private def endValue : Bool → Map (S first) (E first)
  | false => (rule.input.change (leg first false)).thenMap first.value
  | true => (rule.input.change (leg first true)).thenMap next.value

private theorem endIndex (side : Bool) : (endValue first next side).thenMap (projection first) =
    (idx first).thenMap (D.change (leg first side)) := by
  cases side with
  | false =>
    exact (congrArg (rule.input.change (leg first false)).thenMap first.atIndex).trans
      (rule.result.natural (leg first false)).symm
  | true =>
    exact (congrArg (rule.input.change (leg first true)).thenMap next.atIndex).trans
      (rule.result.natural (leg first true)).symm

private theorem baseRead (side : Bool) :
    (D.motion (identity first)).thenMap (endpoint (D.space X) side) = D.change (leg first side) := by
  cases side with
  | false =>
    exact (D.motion_lower (identity first)).trans
      (congrArg (D.change (path first).left).thenMap (D.change_id X))
  | true => exact D.motion_upper (identity first)

private def request : Map (S first) (relativeEnds (projection first)) where
  apply point := ⟨((idx first).thenMap (D.motion (identity first))).apply point,
    fun side => (endValue first next side).apply point,
    fun side => (congrArg (fun map => map.apply point) (endIndex first next side)).trans
      (congrArg (fun map => map.apply ((idx first).apply point)) (baseRead first side)).symm⟩
  natural point sub := RelativeEnds.ext (projection first) (((idx first).thenMap (D.motion (identity first))).natural point sub)
    (funext fun side => (endValue first next side).natural point sub)

private abbrev guard (first : Field rule X) := rule.includeGuard.map (path first).apex
private abbrev onFace (first : Field rule X) := rule.boundary.map (path first).apex
private abbrev wall (first : Field rule X) := (onFace first).thenMap (motion.value (identity first))

private theorem onFace_end (side : Bool) :
    ((onFace first).thenMap (entry.change (leg first side)).value) = (guard first).thenMap (endValue first next side) := by
  have moves := rule.boundary.natural (leg first side)
  cases side with
  | false =>
    exact moves.trans
      ((congrArg (rule.guard.change (leg first false)).thenMap first.atGuard.symm).trans
        (congrArg (fun map => map.thenMap first.value) (rule.includeGuard.natural (leg first false)).symm))
  | true =>
    exact moves.trans
      ((congrArg (rule.guard.change (leg first true)).thenMap next.atGuard.symm).trans
        (congrArg (fun map => map.thenMap next.value) (rule.includeGuard.natural (leg first true)).symm))

private theorem wall_read (side : Bool) : (wall first).thenMap (endpoint (E first) side) =
    (guard first).thenMap (endValue first next side) := by
  have each : (motion.value (identity first)).thenMap (endpoint (E first) side) = (entry.change (leg first side)).value := by
    cases side with
    | false =>
      exact (motion.lower (identity first)).trans
        (congrArg (entry.change (path first).left).value.thenMap (entry.map_id X))
    | true => exact motion.upper (identity first)
  exact (congrArg (onFace first).thenMap each).trans (onFace_end first next side)

private theorem wall_fits : (wall first).thenMap (relativeEndsMap (projection first)) = (guard first).thenMap (request first next) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine RelativeEnds.ext (projection first) ?_ (funext fun side => ?_)
  · have project := (congrArg (onFace first).thenMap (motion.projects (identity first))).trans
        (congrArg (fun map => map.thenMap (D.motion (identity first)))
          (congrArg (fun arrow => arrow.map (path first).apex) rule.describes))
    exact congrArg (fun map => map.apply point) project
  · exact congrArg (fun map => map.apply point) (wall_read first next side)

variable (uniform : UniformFillers (over := projection first) Cofibrations.original)

private abbrev filling := relativeEndsUniform (projection first) uniform

private def trajectory : Map (S first) (paths (E first)) :=
  extend (face first) (filling first uniform) (request first next) (wall first) (wall_fits first next)

private theorem trajectory_reads : (trajectory first next uniform).thenMap (relativeEndsMap (projection first)) = request first next :=
  extend_over (face first) (filling first uniform) (request first next) (wall first) (wall_fits first next)

private theorem trajectory_end (side : Bool) : (trajectory first next uniform).thenMap (endpoint (E first) side) = endValue first next side :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => value.point side) (congrArg (fun map => map.apply point) (trajectory_reads first next uniform))

private theorem trajectory_over : (trajectory first next uniform).thenMap (applyPaths (projection first)) =
    (idx first).thenMap (D.motion (identity first)) :=
  Map.equal_of_apply_eq fun point => congrArg RelativeEnds.named (congrArg (fun map => map.apply point) (trajectory_reads first next uniform))

private theorem trajectory_guard : (guard first).thenMap (trajectory first next uniform) = wall first :=
  extend_on_face (face first) (filling first uniform) (request first next) (wall first) (wall_fits first next)

private def nameRequest : Request entry (identity first) (S first) where
  base := idx first
  cap := endValue first next false
  full := trajectory first next uniform
  cap_over := endIndex first next false
  full_over := trajectory_over first next uniform
  starts := (trajectory_end first next uniform false).trans (congrArg (endValue first next false).thenMap (entry.map_id X)).symm

private def named : Map (S first) (entry.family (path first).apex).family.total :=
  names.value (identity first) (nameRequest first next uniform)

private theorem named_guard : (guard first).thenMap (named first next names uniform) = onFace first := by
  let reads := nameRequest first next uniform
  apply Map.equal_of_apply_eq
  intro d point
  apply names.ext (identity first)
  · exact (congrArg (fun map => map.apply ((guard first).apply point)) (names.atBase (identity first) reads)).trans
      (congrArg (fun arrow => (arrow.map (path first).apex).apply point) rule.describes).symm
  · exact (congrArg (fun map => map.apply ((guard first).apply point)) (names.atCap (identity first) reads)).trans
      (congrArg (fun map => map.apply point) (onFace_end first next false)).symm
  · exact (congrArg (fun map => map.apply ((guard first).apply point)) (names.atFull (identity first) reads)).trans
      (congrArg (fun map => map.apply point) (trajectory_guard first next uniform))

/-- The original right path over the identity acquires a genuine
    guarded field with the two prescribed endpoints. Its guard is
    exactly the checked boundary on the whole earlier path. -/
def pathField : Model rule := ⟨(path first).apex, named first next names uniform,
  names.atBase (identity first) (nameRequest first next uniform), named_guard first next names uniform⟩

def left : Arrow (pathField first next names uniform) (model first) :=
  ⟨leg first false, names.atCap (identity first) (nameRequest first next uniform)⟩

def right : Arrow (pathField first next names uniform) (model next) :=
  ⟨leg first true, (congrArg (named first next names uniform).thenMap (motion.upper (identity first))).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint (E first) true)) (names.atFull (identity first) (nameRequest first next uniform))).trans
      (trajectory_end first next uniform true))⟩

def pathRoof : FieldRoof rule (model first) (model next) :=
  ⟨pathField first next names uniform, left first next names uniform, right first next names uniform, old.leftMarked (identity first)⟩

/-- Keeping just the common lower endpoint gives two guarded roofs
    over the same literal older roof when the other field varies. -/
def lowerRoof : FieldRoof rule (model first) (model first) :=
  ⟨pathField first next names uniform, left first next names uniform, left first next names uniform, old.leftMarked (identity first)⟩

theorem rightValue_diff (distinct : first.value ≠ next.value) :
    (lowerRoof first first names uniform).apex.value ≠ (lowerRoof first next names uniform).apex.value := by
  intro apices
  have values : (rule.input.change (leg first true)).thenMap first.value =
      (rule.input.change (leg first true)).thenMap next.value :=
    (right first first names uniform).preserves.symm.trans
      ((congrArg (fun map => map.thenMap (entry.change (leg first true)).value) apices).trans
        (right first next names uniform).preserves)
  have graph : (rule.input.change (path first).graph).thenMap (rule.input.change (leg first true)) = Map.identityMap _ :=
    (rule.input.change_comp _ _).symm.trans ((congrArg (fun f => rule.input.change f) (path first).graph_right).trans (rule.input.change_id X))
  exact distinct ((congrArg (fun map => map.thenMap first.value) graph).symm.trans
    ((congrArg (rule.input.change (path first).graph).thenMap values).trans (congrArg (fun map => map.thenMap next.value) graph)))

/-- Two different guarded apex values above the same old apex cannot
    refine a single roof along the same split older arrow. In particular,
    a normalization depending only on the older roof cannot compare
    both lower roofs by the fixed split reflexivity graph. -/
theorem no_common_split_refinement (distinct : first.value ≠ next.value)
    (after : FieldRoof rule (model first) (model first))
    (one : Cocycle.Refinement (D := SignatureNativePrefixGuardedEndpoints.category rule)
      (fun {_ _} move => old.Marked move.old) (lowerRoof first first names uniform) after)
    (two : Cocycle.Refinement (D := SignatureNativePrefixGuardedEndpoints.category rule)
      (fun {_ _} move => old.Marked move.old) (lowerRoof first next names uniform) after)
    (earlier : one.value.old = two.value.old) (back : old.models.Hom after.apex.old (path first).apex)
    (split : old.models.thenDo one.value.old back = old.models.id (path first).apex) : False := by
  have outputs : (lowerRoof first first names uniform).apex.value.thenMap (entry.change one.value.old).value =
      (lowerRoof first next names uniform).apex.value.thenMap (entry.change one.value.old).value :=
    one.value.preserves.trans ((congrArg (fun f => (rule.input.change f).thenMap after.apex.value) earlier).trans
      (two.value.preserves.symm.trans (congrArg (fun f => (lowerRoof first next names uniform).apex.value.thenMap
        (entry.change f).value) earlier.symm)))
  have round : (entry.change one.value.old).value.thenMap (entry.change back).value = Map.identityMap _ :=
    (entry.map_comp one.value.old back).symm.trans
      ((congrArg (fun f => (entry.change f).value) split).trans (entry.map_id (path first).apex))
  exact rightValue_diff first next names uniform distinct
    ((congrArg (lowerRoof first first names uniform).apex.value.thenMap round).symm.trans
      ((congrArg (fun map => map.thenMap (entry.change back).value) outputs).trans
        (congrArg (lowerRoof first next names uniform).apex.value.thenMap round)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedStationaryFieldPaths
