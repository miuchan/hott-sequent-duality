import CubicalSignatureNativePrefixRuleCompilation
import CubicalSignatureNativePrefixIdentityInputs
import CubicalSignatureNativePathInputRule

namespace NatCubical.Glue.Sections.SignatureNativeIteratedPathInput

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Total)
open SignatureNativeGuardedPrefixPaths (extendedCarrier)
open SignatureNativePrefixExpressions (Shape Morphism ExtPaths weaken ruleShape constructorValue
  totals indices projection external)
open SignatureNativePrefixRuleCompilation (arity guardShape guardInclusion compile pathEvaluation nativeEvaluation)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixIdentityInputs (identityArity parameter Input read write)
open SignatureNativeGuardedCellModels (Model Arrow)
open SignatureNativePathInputRule (Clock clockGuard ArgumentPart evaluateCube evaluateCube_natural
  evaluateCube_map evaluateCube_endpoint evaluateCube_constant evaluateCube_generic newestClock)
open SignatureNativeGuardedCellFilling (inclusion)

universe u

noncomputable section

variable (B : Context.{u})

abbrev previousRule := SignatureNativePathInputRule.rule B

def previousEvaluation {X Y : SignatureNativeDependentSorts.Model B}
    (f : SignatureNativeDependentSorts.Arrow X Y) :=
  nativeEvaluation (SignatureNativePathInputRule.pathEvaluation f)

abbrev previousPaths : Paths (extendedCarrier (previousRule B)) := ExtPaths (previousRule B) (previousEvaluation B)

abbrev previousInput := weaken (previousRule B) (previousEvaluation B)
  (ruleShape (previousRule B) (previousEvaluation B))

def previousValue : Morphism (previousInput B) (totals (previousPaths B)) :=
  constructorValue (previousRule B) (previousEvaluation B)

def previousIndex : Morphism (previousInput B) (indices (previousPaths B)) :=
  (previousValue B).thenMap (projection (previousPaths B))

/-- The newer input contains a whole relative loop at the previously chosen
    constructor value, keeping the original argument of that constructor. -/
def loopInput : Shape (previousPaths B) :=
  identityArity (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B)

def inputParts : ArgumentPart.{u} → Shape (previousPaths B)
  | .identity => loopInput B
  | .clock => external (previousPaths B) Clock

def input : Shape (previousPaths B) := product (inputParts B)

def clock : Morphism (input B) (external (previousPaths B) Clock) :=
  productProjection (inputParts B) .clock

def result : Morphism (input B) (indices (previousPaths B)) :=
  (productProjection (inputParts B) .identity).thenMap
    ((parameter (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B)).thenMap
      (previousIndex B))

variable {B}

abbrev Loop (X : Model (previousRule B)) (d : Nat) :=
  Input (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B) X d

def readLoop {X : Model (previousRule B)} {d : Nat} (point : ((input B).space X).At d) : Loop X d :=
  read (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B) (point .identity)

def nameLoop {X : Model (previousRule B)} {d : Nat} (path : Loop X d) (time : (representable 1).At d) :
    ((input B).space X).At d
  | .identity => write _ _ _ path
  | .clock => ⟨time⟩

variable (B)

/-- At each signed clock the prescribed boundary is the earlier constructor,
    evaluated at the stored earlier input. -/
def boundary : Morphism (guardShape (input B) (clock B) clockGuard) (totals (previousPaths B)) :=
  ((guardInclusion (input B) (clock B) clockGuard).thenMap (productProjection (inputParts B) .identity)).thenMap
    ((parameter (projection (previousPaths B)) (previousIndex B) (fun _ => previousValue B)).thenMap
      (previousValue B))

theorem boundary_index (X : Model (previousRule B)) :
    ((boundary B).map X).thenMap X.old.projection.value =
      (inclusion ((arity (input B) (clock B) clockGuard).face X)).thenMap ((result B).map X) := rfl

def rule := compile (input B) (clock B) clockGuard (result B) (boundary B) (boundary_index B)

def evaluation {X Y : Model (previousRule B)} (f : Arrow X Y) :=
  pathEvaluation (input B) (clock B) clockGuard f (result B) (boundary B) (boundary_index B)

abbrev paths : Paths (extendedCarrier (rule B)) := ExtPaths (rule B) (evaluation B)

variable {B}

/-- The later whole-path evaluator is generated from the old constructor,
    the relative path input and the same signed guard. -/
theorem new_boundary_reads {X : Model (previousRule B)} {d : Nat}
    (h : (SignatureNativeGuardedCellFilling.faceContext ((rule B).arity.face X)).At d) :
    ((rule B).boundary X).apply h = X.value.apply (readLoop h.val).parameter := rfl

private def applyLoop (X : Model (previousRule B)) : Map ((input B).space X) (Total X.old) :=
  ⟨fun point => evaluateCube (Total X.old) (readLoop point).line (point .clock).down,
    fun point sub => evaluateCube_natural (Total X.old) (readLoop point).line (point .clock).down sub⟩

private theorem applyLoop_index (X : Model (previousRule B)) :
    (applyLoop X).thenMap X.old.projection.value = (result B).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  let data := readLoop point
  exact (evaluateCube_map X.old.projection.value data.line (point .clock).down).trans
    ((congrArg (fun line => evaluateCube _ line (point .clock).down) data.projects).trans
      (evaluateCube_constant _ (((result B).map X).apply point) (point .clock).down))

private theorem guard_clock {X : Model (previousRule B)} {d : Nat}
    (point : ((input B).space X).At d) (active : ((rule B).arity.face X).Holds point) :
    ∃ side, (point .clock).down = RelativeMapHomotopy.endPosition side := by
  let stored := (readLoop point).parameter
  let named := SignatureNativePathInputRule.nameInput (SignatureNativePathInputRule.readInput stored) (point .clock).down
  exact (SignatureNativePathInputRule.guard_side named).mp active

private theorem applyLoop_guard (X : Model (previousRule B)) :
    (inclusion ((rule B).arity.face X)).thenMap (applyLoop X) = (rule B).boundary X := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨side, same⟩ := guard_clock point.val point.property
  change evaluateCube _ (readLoop point.val).line (point.val .clock).down =
    X.value.apply (readLoop point.val).parameter
  rw [same, evaluateCube_endpoint]
  exact (readLoop point.val).endpoint side

/-- A canonical strict extension actually reads the supplied loop of the
    previous constructor at the supplied clock. -/
def evaluatedModel (X : Model (previousRule B)) : Model (rule B) where
  old := X
  value := applyLoop X
  over := applyLoop_index X
  onBoundary := applyLoop_guard X

theorem evaluated_reads_endpoint {X : Model (previousRule B)} {d : Nat} (path : Loop X d) (side : Bool) :
    (evaluatedModel X).value.apply (nameLoop path (RelativeMapHomotopy.endPosition side)) =
      X.value.apply path.parameter := by
  change evaluateCube _ path.line (RelativeMapHomotopy.endPosition side) = X.value.apply path.parameter
  exact (evaluateCube_endpoint _ _ side).trans (path.endpoint side)

def evaluatedArrow {X Y : Model (previousRule B)} (f : Arrow X Y) :
    Arrow (evaluatedModel X) (evaluatedModel Y) where
  old := f
  preserves := Map.equal_of_apply_eq fun point =>
    evaluateCube_map f.old.total.value (readLoop point).line (point .clock).down

private def weakenLoop {X : Model (previousRule B)} {d : Nat} (path : Loop X d) : Loop X (d+1) :=
  read _ _ _ ((loopInput B).space X |>.restrict (write _ _ _ path) CubeSub.weaken)

theorem evaluated_reads_whole {X : Model (previousRule B)} {d : Nat} (path : Loop X d) :
    (evaluatedModel X).value.apply (nameLoop (weakenLoop path) (newestClock d)) = path.line :=
  evaluateCube_generic _ path.line

theorem earlier_path_apex {X Y : Model (rule B)} (f : Arrow X Y) :
    ((paths B f).apex).old = (previousPaths B f.old).apex := rfl

theorem earlier_path_arrows {X Y : Model (rule B)} (f : Arrow X Y) :
    ((paths B f).left).old = (previousPaths B f.old).left ∧
      ((paths B f).right).old = (previousPaths B f.old).right ∧
      ((paths B f).graph).old = (previousPaths B f.old).graph :=
  ⟨rfl, rfl, rfl⟩

end
end NatCubical.Glue.Sections.SignatureNativeIteratedPathInput
