import CubicalSignatureNativeGuardedPrefixPaths
import CubicalSignatureNativeGuardedPreservationTransport
import CubicalSignatureNativeGuardedJointMatching

namespace NatCubical.Glue.Sections.SignatureNativePrefixRoofTransport

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativePrefixPaths (Diagram)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativeGuardedCellModelLifts (PreservationLine liftMarkedModel liftMarkedArrow)
open SignatureNativeGuardedPreservationTransport (Motion transport)
open SignatureNativeGuardedCellRoofRectification (jointMap rectifyRoof oldRoof)
open SignatureNativeGuardedJointMatching (jointKan_afterLeft)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {rule : Rule carrier} {cap target : Model rule} {f : C.Hom cap.old target.old}
  (path : Diagram carrier f) (evaluation : Evaluation rule path)

private def toLine {S U : Context.{u}} (whole : Map S (paths U)) : NamedLine S U where
  value := whole.apply
  natural := whole.natural
  endpoint side := whole.thenMap (endpoint U side)
  end_at _ _ := rfl

private theorem line_ext {S U : Context.{u}} {first next : NamedLine S U}
    (same : ∀ {d}, (point : S.At d) → first.value point = next.value point) : first = next := by
  have whole : @first.value = @next.value := funext fun _ => funext same
  have sides : first.endpoint = next.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (first.end_at point side).symm.trans
      ((congrArg (fun value => U.restrict value (CubeSub.close side)) (same point)).trans (next.end_at point side))
  cases first
  cases next
  cases whole
  cases sides
  rfl

private theorem toLine_map {S U D : Context.{u}} (whole : Map S (paths U)) (move : Map U D) :
    (toLine whole).map move = toLine (whole.thenMap (applyPaths move)) :=
  line_ext fun _ => rfl

private theorem map_endpoint {S U D : Context.{u}} (whole : Map S (paths U))
    (move : Map U D) (side : Bool) :
    (toLine (whole.thenMap (applyPaths move))).endpoint side = ((toLine whole).endpoint side).thenMap move :=
  Map.equal_of_apply_eq fun point => move.natural (whole.apply point) (CubeSub.close side)

/-- The marked first projection lifts the existing source value to the path apex. -/
def capLift : Model rule := liftMarkedModel rule cap path.left path.marked

def capProjection : Arrow (capLift path) cap :=
  liftMarkedArrow rule cap path.left path.marked

private abbrev movingIndex := toLine ((rule.index path.apex).thenMap path.indexLine)

private abbrev movingFirst := toLine ((capLift path).value.thenMap path.totalLine)

private abbrev movingSecond := toLine (evaluation.arityPath.thenMap (applyPaths target.value))

private abbrev movingGuard := toLine ((rule.boundary path.apex).thenMap path.totalLine)

private theorem first_index : (movingFirst path).map (carrier.obj target.old).projection.value = movingIndex path :=
  (toLine_map _ _).trans (congrArg toLine
    (((congrArg (capLift path).value.thenMap path.projects)).trans
      (congrArg (fun value => value.thenMap path.indexLine) (capLift path).over)))

private theorem second_index : (movingSecond path evaluation).map (carrier.obj target.old).projection.value = movingIndex path :=
  (toLine_map _ _).trans (congrArg toLine
    ((congrArg (fun value => evaluation.arityPath.thenMap (applyPaths value)) target.over).trans evaluation.arity_index))

private theorem first_guard :
    (movingFirst path).substitute (inclusion (rule.arity.face path.apex)) = movingGuard path := by
  apply line_ext
  intro d point
  exact congrArg path.totalLine.apply (congrArg (fun value => value.apply point) (capLift path).onBoundary)

private theorem second_guard :
    (movingSecond path evaluation).substitute (inclusion (rule.arity.face path.apex)) = movingGuard path := by
  apply line_ext
  intro d point
  have reads := (congrArg (fun value => value.thenMap (applyPaths target.value)) evaluation.guard_arity.symm).trans
    ((congrArg (fun value => evaluation.guardPath.thenMap (applyPaths value)) target.onBoundary).trans
      evaluation.guard_value)
  exact congrArg (fun value => value.apply point) reads

private theorem index_lower : (movingIndex path).endpoint false =
    (rule.arity.change path.left).thenMap ((rule.arity.change f).thenMap (rule.index target.old)) :=
  (congrArg (rule.index path.apex).thenMap path.index_lower).trans
    ((congrArg (fun value => value.thenMap (carrier.map f).index.value) (rule.index_natural path.left)).trans
      (congrArg (rule.arity.change path.left).thenMap (rule.index_natural f)))

private theorem index_upper : (movingIndex path).endpoint true =
    (rule.arity.change path.right).thenMap (rule.index target.old) :=
  (congrArg (rule.index path.apex).thenMap path.index_upper).trans (rule.index_natural path.right)

private theorem first_upper :
    (movingFirst path).endpoint true = (capLift path).value.thenMap (carrier.map path.right).total.value :=
  congrArg (capLift path).value.thenMap path.total_upper

private theorem second_upper :
    (movingSecond path evaluation).endpoint true = (rule.arity.change path.right).thenMap target.value :=
  (map_endpoint evaluation.arityPath target.value true).trans
    (congrArg (fun value => value.thenMap target.value) evaluation.arity_upper)

variable (prior : PreservationLine cap target f)

private theorem first_lower :
    (movingFirst path).endpoint false = (rule.arity.change path.left).thenMap (prior.line.endpoint false) :=
  (congrArg (capLift path).value.thenMap path.total_lower).trans
    ((congrArg (fun value => value.thenMap (carrier.map f).total.value) (capProjection path).preserves).trans
      (congrArg (rule.arity.change path.left).thenMap prior.lower.symm))

private theorem second_lower :
    (movingSecond path evaluation).endpoint false = (rule.arity.change path.left).thenMap (prior.line.endpoint true) :=
  (map_endpoint evaluation.arityPath target.value false).trans
    ((congrArg (fun value => value.thenMap target.value) evaluation.arity_lower).trans
      (congrArg (rule.arity.change path.left).thenMap prior.upper.symm))

/-- The pointwise arity evaluation supplies every whole datum of the transport square. -/
def motion : Motion (cap := capLift path) prior path.left path.right where
  index := movingIndex path
  sides side := if side then movingSecond path evaluation else movingFirst path
  guard := movingGuard path
  index_lower := index_lower path
  index_upper := index_upper path
  sides_over side := by cases side; exact first_index path; exact second_index path evaluation
  sides_guard side := by cases side; exact first_guard path; exact second_guard path evaluation
  sides_lower side := by cases side; exact first_lower path prior; exact second_lower path evaluation prior
  sides_upper side := by cases side; exact first_upper path; exact second_upper path evaluation

def transported : PreservationLine (capLift path) target path.right :=
  transport (motion path evaluation prior) (carrier.obj target.old).kan

section Roofs

variable {source : Model rule} (leftLeg : Arrow cap source)
  (marked : SignatureNativeDependentSorts.Marked (carrier.map leftLeg.old))

abbrev Cover (carrier : Functor C (SignatureNativeDependentSorts.category B)) {X Y : C.Obj} (move : C.Hom X Y) : Prop :=
  SignatureNativeDependentSorts.Marked (carrier.map move)

include marked in
private theorem refinedMark : Cover carrier (C.thenDo path.left leftLeg.old) := by
  change SignatureNativeDependentSorts.Marked (carrier.map (C.thenDo path.left leftLeg.old))
  rw [carrier.map_comp]
  exact SignatureNativeDependentSorts.Marked.thenMap _ _ path.marked marked

def oldPrefixRoof : Cocycle (D := C) (Cover carrier) source.old target.old :=
  ⟨cap.old, leftLeg.old, f, marked⟩

/-- The actual new roof in the old prefix category. -/
def refinedPrefixRoof : Cocycle (D := C) (Cover carrier) source.old target.old :=
  ⟨path.apex, C.thenDo path.left leftLeg.old, path.right, refinedMark path leftLeg marked⟩

/-- The old graph is an actual strict refinement, keeping both legs. -/
def graphRefinement :
    Cocycle.Refinement (Cover carrier) (oldPrefixRoof (f := f) leftLeg marked) (refinedPrefixRoof path leftLeg marked) where
  value := path.graph
  left := (C.assoc path.graph path.left leftLeg.old).symm.trans
    ((congrArg (fun arrow => C.thenDo arrow leftLeg.old) path.graph_left).trans (C.id_then leftLeg.old))
  right := path.graph_right

private def refinedKan :
    Kan Cofibrations.original (jointMap (carrier.map (C.thenDo path.left leftLeg.old)) (carrier.map path.right)) :=
  (carrier.map_comp path.left leftLeg.old).symm ▸
    jointKan_afterLeft (carrier.map path.left) (carrier.map path.right) (carrier.map leftLeg.old) path.jointKan marked

/-- A whole original preservation witness rectifies over the actual refined
    prefix roof, even when older constructors already belong to that prefix. -/
def rectified :
    Cocycle (D := SignatureNativeGuardedCellModels.category rule)
      (SignatureNativeGuardedCellModels.Marked rule (Cover carrier)) source target :=
  rectifyRoof ((capProjection path).thenMap leftLeg).preserves
    (transported path evaluation prior) (refinedKan path leftLeg marked) (refinedMark path leftLeg marked)

theorem rectified_old :
    oldRoof (rectified path evaluation prior leftLeg marked) = refinedPrefixRoof path leftLeg marked := rfl

end Roofs

end
end NatCubical.Glue.Sections.SignatureNativePrefixRoofTransport
