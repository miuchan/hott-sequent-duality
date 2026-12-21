import CubicalSignatureNativeRecursiveLoopCell
import CubicalSignatureNativeDependentMappingPaths
import CubicalSignatureNativeGuardedPreservationTransport
import CubicalSignatureNativeGuardedJointMatching

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveLoopRoofTransport

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeRecursiveLoopCell (Cell Total Index arity rule guard guard_iff endpoint_guard arityMap computedIndex boundary)
open SignatureNativeDependentMappingPaths
  (model left right left_marked indexTrajectory indexTrajectory_lower indexTrajectory_upper totalTrajectory trajectory_lower trajectory_upper trajectory_projects
    graph graph_left graph_right jointKan)
open SignatureNativeGuardedCellModelLifts (PreservationLine liftMarkedModel liftMarkedArrow pulledValue stationary)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedPreservationTransport (Motion transport transportSquare transportSquare_lower transportSquare_upper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u v w

noncomputable section

private def toLine {S : Presheaf.{v}} {T : Presheaf.{w}} (map : Map S (paths T)) : NamedLine S T :=
  ⟨map.apply, map.natural, fun side => map.thenMap (endpoint T side), fun _ _ => rfl⟩

private theorem line_ext {S : Presheaf.{v}} {T : Presheaf.{w}} {one two : NamedLine S T}
    (whole : ∀ {d} (point : S.At d), one.value point = two.value point) : one = two := by
  have names : @one.value = @two.value := funext fun _ => funext whole
  have ends : one.endpoint = two.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (one.end_at point side).symm.trans
      ((congrArg (fun value => T.restrict value (CubeSub.close side)) (whole point)).trans (two.end_at point side))
  cases one
  cases two
  cases names
  cases ends
  rfl

variable {B : Context.{u}} {cap target : Cell B}
  (f : SignatureNativeDependentSorts.Arrow cap.old target.old)

/-- The actual left marking chooses a lifted recursive-loop cell on the mapping-path model. -/
def liftedCap : Cell B := liftMarkedModel (rule B) cap (left f) (left_marked f)

def liftedArrow : SignatureNativeGuardedCellModels.Arrow (liftedCap f) cap :=
  liftMarkedArrow (rule B) cap (left f) (left_marked f)

theorem liftedArrow_old : (liftedArrow f).old = left f := rfl

def movingIndex : NamedLine (arity (model f)) (Index target.old) :=
  toLine ((computedIndex (model f)).thenMap (indexTrajectory f))

def movingFirst : NamedLine (arity (model f)) (Total target.old) :=
  toLine ((liftedCap f).value.thenMap (totalTrajectory f))

/-- Move the input element by the whole trajectory while weakening the original loop clock.
    These are two independent coordinates through every probe and both signed restrictions. -/
def movingInput : NamedLine (arity (model f)) (arity target.old) where
  value probe := ((totalTrajectory f).apply probe.1, (representable 1).restrict probe.2 CubeSub.weaken)
  natural probe sub := Prod.ext ((totalTrajectory f).natural probe.1 sub) (restrict_weaken_lift (representable 1) probe.2 sub)
  endpoint side := {
    apply probe := (((totalTrajectory f).thenMap (endpoint (Total target.old) side)).apply probe.1, probe.2)
    natural probe sub := Prod.ext (((totalTrajectory f).thenMap (endpoint (Total target.old) side)).natural probe.1 sub) rfl }
  end_at probe side := Prod.ext rfl (restrict_weaken_close (representable 1) probe.2 side)

def movingSecond : NamedLine (arity (model f)) (Total target.old) := (movingInput f).map target.value

def movingGuard : NamedLine (faceContext (guard (model f))) (Total target.old) :=
  toLine ((boundary (model f)).thenMap (totalTrajectory f))

theorem movingFirst_over : (movingFirst f).map target.old.projection.value = movingIndex f := by
  apply line_ext
  intro d point
  exact (congrArg (fun map => map.apply ((liftedCap f).value.apply point)) (trajectory_projects f)).trans
    (congrArg (indexTrajectory f).apply (congrArg (fun map => map.apply point) (liftedCap f).over))

theorem movingSecond_over : (movingSecond f).map target.old.projection.value = movingIndex f := by
  apply line_ext
  intro d point
  exact (congrArg (fun map => map.apply ((movingInput f).value point)) target.over).trans
    (congrArg (fun map => map.apply point.1) (trajectory_projects f))

theorem movingFirst_guard : (movingFirst f).substitute (inclusion (guard (model f))) = movingGuard f := by
  apply line_ext
  intro d point
  exact congrArg (totalTrajectory f).apply (congrArg (fun map => map.apply point) (liftedCap f).onBoundary)

theorem movingInput_guard {d : Nat} (point : (faceContext (guard (model f))).At d) :
    (guard target.old).Holds ((movingInput f).value point.val) := by
  obtain ⟨side, named⟩ := (guard_iff point.val).mp point.property
  apply (guard_iff ((movingInput f).value point.val)).mpr
  refine ⟨side, (congrArg (fun time => (representable 1).restrict time CubeSub.weaken) named).trans ?_⟩
  cases side <;> rfl

theorem movingSecond_guard : (movingSecond f).substitute (inclusion (guard (model f))) = movingGuard f := by
  apply line_ext
  intro d point
  exact congrArg (fun map => map.apply ⟨(movingInput f).value point.val, movingInput_guard f point⟩) target.onBoundary

theorem movingIndex_lower : (movingIndex f).endpoint false =
    (arityMap (left f)).thenMap ((arityMap f).thenMap (computedIndex target.old)) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact (congrArg (fun map => map.apply ((model f).projection.value.apply probe.1)) (indexTrajectory_lower f)).trans
    ((congrArg f.index.value.apply ((left f).commutes_at probe.1)).trans (f.commutes_at ((left f).total.value.apply probe.1)))

theorem movingIndex_upper : (movingIndex f).endpoint true = (arityMap (right f)).thenMap (computedIndex target.old) := by
  apply Map.equal_of_apply_eq
  intro d probe
  exact (congrArg (fun map => map.apply ((model f).projection.value.apply probe.1)) (indexTrajectory_upper f)).trans
    ((right f).commutes_at probe.1)

theorem movingInput_lower : (movingInput f).endpoint false = (arityMap (left f)).thenMap (arityMap f) :=
  Map.equal_of_apply_eq fun probe => Prod.ext (congrArg (fun map => map.apply probe.1) (trajectory_lower f)) rfl

theorem movingInput_upper : (movingInput f).endpoint true = arityMap (right f) :=
  Map.equal_of_apply_eq fun probe => Prod.ext (congrArg (fun map => map.apply probe.1) (trajectory_upper f)) rfl

theorem movingFirst_upper : (movingFirst f).endpoint true = (liftedCap f).value.thenMap (right f).total.value :=
  congrArg (liftedCap f).value.thenMap (trajectory_upper f)

theorem movingSecond_upper : (movingSecond f).endpoint true = (arityMap (right f)).thenMap target.value :=
  congrArg (fun map => map.thenMap target.value) (movingInput_upper f)

variable (prior : PreservationLine (rule := rule B) cap target f)

theorem movingFirst_lower : (movingFirst f).endpoint false = (arityMap (left f)).thenMap (prior.line.endpoint false) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply ((liftedCap f).value.apply point)) (trajectory_lower f)).trans
    ((congrArg f.total.value.apply ((liftedArrow f).preserves_at point)).trans
      (congrArg (fun map => map.apply ((arityMap (left f)).apply point)) prior.lower.symm))

theorem movingSecond_lower : (movingSecond f).endpoint false = (arityMap (left f)).thenMap (prior.line.endpoint true) :=
  (congrArg (fun map => map.thenMap target.value) (movingInput_lower f)).trans
    (congrArg (arityMap (left f)).thenMap prior.upper.symm)

/-- The two actual recursively varying inputs and the lifted loop satisfy every endpoint,
    index and guard equation of the native preservation transport. -/
def motion : Motion (cap := liftedCap f) prior (left f) (right f) where
  index := movingIndex f
  sides side := if side then movingSecond f else movingFirst f
  guard := movingGuard f
  index_lower := movingIndex_lower f
  index_upper := movingIndex_upper f
  sides_over side := by cases side; exact movingFirst_over f; exact movingSecond_over f
  sides_guard side := by cases side; exact movingFirst_guard f; exact movingSecond_guard f
  sides_lower side := by cases side; exact movingFirst_lower f prior; exact movingSecond_lower f prior
  sides_upper side := by cases side; exact movingFirst_upper f; exact movingSecond_upper f

/-- The original complete witness transports to the right projection of the actual mapping-path model. -/
def transported : PreservationLine (rule := rule B) (liftedCap f) target (right f) :=
  transport (motion f prior) target.old.kan

def witnessSquare : NamedLine (arity (model f)) (paths (Total target.old)) :=
  transportSquare (motion f prior) target.old.kan

theorem witnessSquare_lower : (witnessSquare f prior).endpoint false =
    (arityMap (left f)).thenMap (⟨prior.line.value, prior.line.natural⟩ : Map (arity cap.old) (paths (Total target.old))) :=
  transportSquare_lower (motion f prior) target.old.kan

theorem witnessSquare_upper : (witnessSquare f prior).endpoint true =
    ⟨(transported f prior).line.value, (transported f prior).line.natural⟩ :=
  transportSquare_upper (motion f prior) target.old.kan

section Roof

open SignatureNativeGuardedCellRoofRectification (rectifyRoof oldRoof)
open SignatureNativeGuardedJointMatching (jointKan_afterLeft)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

variable {source : Cell B} (leftLeg : SignatureNativeGuardedCellModels.Arrow cap source)
  (covered : SignatureNativeDependentSorts.Marked leftLeg.old)

private abbrev newLeft := (left f).thenMap leftLeg.old

private theorem leftStrict : (liftedCap f).value.thenMap (newLeft f leftLeg).total.value =
    pulledValue (rule B) source (newLeft f leftLeg) :=
  ((liftedArrow f).thenMap leftLeg).preserves

private def jointAfterLeft : Kan Cofibrations.original
    (SignatureNativeGuardedCellRoofRectification.jointMap (newLeft f leftLeg) (right f)) :=
  jointKan_afterLeft (left f) (right f) leftLeg.old (jointKan f) covered

include covered in
private theorem coveredLeft : SignatureNativeDependentSorts.Marked (newLeft f leftLeg) :=
  SignatureNativeDependentSorts.Marked.thenMap (left f) leftLeg.old (left_marked f) covered

/-- Rectify the root loop on the completed apex using an actual chosen joint Kan operation. -/
def rectifiedLoopRoof : Cocycle (D := SignatureNativeGuardedCellModels.category (rule B))
    (SignatureNativeGuardedCellModels.Marked (rule B) SignatureNativeDependentSorts.Marked) source target :=
  rectifyRoof (leftStrict f leftLeg) (transported f prior) (jointAfterLeft f leftLeg covered) (coveredLeft f leftLeg covered)

def originalPrefixRoof : Cocycle (D := SignatureNativeDependentSorts.category B) SignatureNativeDependentSorts.Marked source.old target.old :=
  ⟨cap.old, leftLeg.old, f, covered⟩

/-- The original prefix roof refines the prefix of the new strict roof through the actual
    graph into the mapping path, with both original triangular equations. -/
def prefixRefinement : Cocycle.Refinement (D := SignatureNativeDependentSorts.category B)
    (X := source.old) (Y := target.old) SignatureNativeDependentSorts.Marked (originalPrefixRoof f leftLeg covered)
    (oldRoof (rule := rule B) (W := SignatureNativeDependentSorts.Marked)
      (rectifiedLoopRoof f prior leftLeg covered)) where
  value := graph f
  left := ((SignatureNativeDependentSorts.category B).assoc (graph f) (left f) leftLeg.old).symm.trans
    ((congrArg (fun arrow => arrow.thenMap leftLeg.old) (graph_left f)).trans
      ((SignatureNativeDependentSorts.category B).id_then leftLeg.old))
  right := graph_right f

end Roof

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveLoopRoofTransport
