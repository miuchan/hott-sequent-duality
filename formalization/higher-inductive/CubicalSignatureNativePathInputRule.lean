import CubicalSignatureNativeArityRelativeIdentities
import CubicalSignatureNativeGuardedRuleCompilation
import CubicalSignatureNativeRecursiveLoopCell
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureNativePathInputRule

open BoundSides (CubeSub Dimension)
open FibreAxes (specialize weaken_specialize)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeArityMotions (Shape Morphism constant totals indices projection)
open SignatureNativeArityMotionPullbacks (pullback left right product productProjection)
open SignatureNativeArityRelativeIdentities (identityArity Input read write)
open SignatureNativeArityMotionPaths (pathMotion)
open SignatureNativeRecursiveLoopCell (Total Index ends ends_allowed endpoint_guard guard_iff)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u v w

private theorem specialize_congruent {d : Nat} {first next : Dimension d}
    (same : ∀ valuation, first.erase.eval valuation = next.erase.eval valuation) :
    CubeEquivalent (specialize first) (specialize next) := by
  intro axis valuation
  exact Fin.cases (same valuation) (fun _ => rfl) axis

/-- Specialize the innermost coordinate to the actual external cubical clock. -/
def evaluateCube (A : Presheaf.{v}) {d : Nat} (line : A.At (d+1)) (clock : (representable 1).At d) : A.At d :=
  Quot.lift (fun names : CubeSub 1 d => A.restrict line (specialize (names 0)))
    (fun _ _ same => A.congruent line (specialize_congruent (same 0))) clock

theorem evaluateCube_natural (A : Presheaf.{v}) {d e : Nat} (line : A.At (d+1))
    (clock : (representable 1).At d) (sub : CubeSub d e) :
    A.restrict (evaluateCube A line clock) sub =
      evaluateCube A (A.restrict line sub.lift) ((representable 1).restrict clock sub) := by
  induction clock using Quot.ind with
  | mk names =>
    change A.restrict (A.restrict line (specialize (names 0))) sub =
      A.restrict (A.restrict line sub.lift) (specialize ((names 0).subst sub))
    rw [A.compose, A.compose, PathLine.Member.specialize_restrict]

theorem evaluateCube_map {A : Presheaf.{v}} {D : Presheaf.{w}} (map : Map A D) {d : Nat}
    (line : A.At (d+1)) (clock : (representable 1).At d) :
    map.apply (evaluateCube A line clock) = evaluateCube D (map.apply line) clock := by
  induction clock using Quot.ind with
  | mk names => exact (map.natural line (specialize (names 0))).symm

theorem evaluateCube_constant (A : Presheaf.{v}) {d : Nat} (point : A.At d) (clock : (representable 1).At d) :
    evaluateCube A (A.restrict point CubeSub.weaken) clock = point := by
  induction clock using Quot.ind with
  | mk names =>
    change A.restrict (A.restrict point CubeSub.weaken) (specialize (names 0)) = point
    rw [A.compose, weaken_specialize, A.identity]

theorem evaluateCube_endpoint (A : Presheaf.{v}) {d : Nat} (line : A.At (d+1)) (side : Bool) :
    evaluateCube A line (RelativeMapHomotopy.endPosition side) = A.restrict line (CubeSub.close side) := rfl

def newestClock (d : Nat) : (representable 1).At (d+1) :=
  Quot.mk _ (fun _ => .literal 0 true)

/-- Reading at the fresh generic clock recovers the entire original input path. -/
theorem evaluateCube_generic (A : Presheaf.{v}) {d : Nat} (line : A.At (d+1)) :
    evaluateCube A (A.restrict line (CubeSub.weaken : CubeSub d (d+1)).lift) (newestClock d) = line := by
  change A.restrict (A.restrict line (CubeSub.weaken : CubeSub d (d+1)).lift) (specialize (.literal 0 true)) = line
  rw [A.compose]
  have coordinates : (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (specialize (.literal 0 true)) = CubeSub.identity := by
    funext axis
    exact Fin.cases rfl (fun _ => rfl) axis
  rw [coordinates, A.identity]

private theorem swap_specialize (coordinate : Dimension d) :
    (SquareAxes.swapFresh d).thenDo (specialize (coordinate.subst CubeSub.weaken)) = (specialize coordinate).lift := by
  funext axis
  refine Fin.cases rfl (fun inner => ?_) axis
  exact Fin.cases rfl (fun _ => rfl) inner

/-- Evaluating at the weakened original clock commutes with the whole motion square. -/
theorem evaluateCube_motion {A D : Presheaf.{v}} (motion : Map A (paths D)) {d : Nat}
    (line : A.At (d+1)) (clock : (representable 1).At d) :
    evaluateCube D ((pathMotion motion).apply line) ((representable 1).restrict clock CubeSub.weaken) =
      motion.apply (evaluateCube A line clock) := by
  induction clock using Quot.ind with
  | mk names =>
    change D.restrict (D.restrict (motion.apply line) (SquareAxes.swapFresh d))
      (specialize ((names 0).subst CubeSub.weaken)) = motion.apply (A.restrict line (specialize (names 0)))
    exact (D.compose (motion.apply line) (SquareAxes.swapFresh d) _).trans
      ((congrArg (D.restrict (motion.apply line)) (swap_specialize (names 0))).trans
        (motion.natural line (specialize (names 0))))

noncomputable section

abbrev Clock : Context.{u} := cubeParameters.{u+1} 1

def clockGuard : CofibrantParameterFace Cofibrations.original (Clock.{u}) :=
  CofibrantParameterFace.ofExtent ends ends_allowed ⟨ULift.down, fun _ _ => rfl⟩

def endpointPair (B : Context.{u}) : Shape B := pullback (projection B) (projection B)

def pairIndex (B : Context.{u}) : Morphism (endpointPair B) (indices B) :=
  (left (projection B) (projection B)).thenMap (projection B)

def pairEnd (B : Context.{u}) (side : Bool) : Morphism (endpointPair B) (totals B) :=
  if side then right (projection B) (projection B) else left (projection B) (projection B)

/-- The recursive input contains an actual relative path between two members at one index. -/
def pathsAtIndex (B : Context.{u}) : Shape B := identityArity (projection B) (pairIndex B) (pairEnd B)

inductive ArgumentPart : Type u where
  | identity
  | clock

def argumentShapes (B : Context.{u}) : ArgumentPart.{u} → Shape B
  | .identity => pathsAtIndex B
  | .clock => constant B Clock

def input (B : Context.{u}) : Shape B := product (argumentShapes B)

def clockProjection (B : Context.{u}) : Morphism (input B) (constant B Clock) :=
  productProjection (argumentShapes B) .clock

def pathProjection (B : Context.{u}) : Morphism (input B) (pathsAtIndex B) :=
  productProjection (argumentShapes B) .identity

def resultIndex (B : Context.{u}) : Morphism (input B) (indices B) :=
  (pathProjection B).thenMap ((SignatureNativeArityRelativeIdentities.parameter (projection B) (pairIndex B) (pairEnd B)).thenMap (pairIndex B))

variable {B : Context.{u}}

abbrev PathInput (X : Model B) (d : Nat) := Input (projection B) (pairIndex B) (pairEnd B) X d

def readInput {X : Model B} {d : Nat} (point : ((input B).space X).At d) : PathInput X d :=
  read (projection B) (pairIndex B) (pairEnd B) (point .identity)

def nameInput {X : Model B} {d : Nat} (path : PathInput X d) (clock : (representable 1).At d) :
    ((input B).space X).At d
  | .identity => write (projection B) (pairIndex B) (pairEnd B) path
  | .clock => ⟨clock⟩

theorem read_namedInput {X : Model B} {d : Nat} (path : PathInput X d) (clock : (representable 1).At d) :
    readInput (nameInput path clock) = path :=
  SignatureNativeArityRelativeIdentities.read_write _ _ _ path

/-- Evaluation of the actual input path is defined on the whole arity, including away from its guard. -/
def evaluation (B : Context.{u}) : Morphism (input B) (totals B) where
  map X := ⟨fun point => evaluateCube (Total X) (readInput point).line (point .clock).down,
    fun point sub => evaluateCube_natural (Total X) (readInput point).line (point .clock).down sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    evaluateCube_map f.total.value (readInput point).line (point .clock).down
  preserves f := Map.equal_of_apply_eq fun point =>
    (evaluateCube_motion (SignatureNativeDependentMappingPaths.totalTrajectory f)
      (readInput point).line (point .clock).down).symm

theorem evaluation_index (X : Model B) :
    ((evaluation B).map X).thenMap X.projection.value = (resultIndex B).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  let data := readInput point
  have projects : X.projection.value.apply data.line = (Index X).restrict
      (((resultIndex B).map X).apply point) CubeSub.weaken := data.projects
  exact (evaluateCube_map X.projection.value data.line (point .clock).down).trans
    ((congrArg (fun line => evaluateCube (Index X) line (point .clock).down) projects).trans
      (evaluateCube_constant (Index X) (((resultIndex B).map X).apply point) (point .clock).down))

open SignatureNativeGuardedRuleCompilation (guardShape guardInclusion arity compile)

def boundary (B : Context.{u}) : Morphism (guardShape (input B) (clockProjection B) clockGuard) (totals B) :=
  (guardInclusion (input B) (clockProjection B) clockGuard).thenMap (evaluation B)

theorem boundary_index (X : Model B) : ((boundary B).map X).thenMap X.projection.value =
    (inclusion ((arity (input B) (clockProjection B) clockGuard).face X)).thenMap ((resultIndex B).map X) :=
  congrArg (inclusion ((arity (input B) (clockProjection B) clockGuard).face X)).thenMap (evaluation_index X)

/-- Compile the rule from the relative identity input and its evaluated index and signed boundary. -/
def rule (B : Context.{u}) : SignatureNativeGuardedCellModels.Rule (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  compile (input B) (clockProjection B) clockGuard (resultIndex B) (boundary B) boundary_index

/-- No path-action datum for the path-input constructor has to be supplied by its model. -/
def pathEvaluation {X Y : Model B} (f : Arrow X Y) : SignatureNativeGuardedMappingPaths.PathEvaluation (rule B) f :=
  SignatureNativeGuardedRuleCompilation.pathEvaluation (input B) (clockProjection B) clockGuard f
    (resultIndex B) (boundary B) boundary_index

theorem guard_side {X : Model B} {d : Nat} (point : ((input B).space X).At d) :
    ((rule B).arity.face X).Holds point ↔ ∃ side, (point .clock).down = RelativeMapHomotopy.endPosition side :=
  guard_iff (X := X) ((readInput point).parameter.val.1, (point .clock).down)

theorem boundary_endpoint {X : Model B} {d : Nat} (data : PathInput X d) (side : Bool) :
    ((rule B).boundary X).apply ⟨nameInput data (RelativeMapHomotopy.endPosition side),
      (guard_side (nameInput data (RelativeMapHomotopy.endPosition side))).mpr ⟨side, rfl⟩⟩ =
      ((pairEnd B side).map X).apply data.parameter :=
  (evaluateCube_endpoint (Total X) data.line side).trans (data.endpoint side)

theorem arity_motion_line {X Y : Model B} (f : Arrow X Y) {d : Nat}
    (point : ((input B).space (SignatureNativeDependentMappingPaths.model f)).At d) :
    (readInput ((pathEvaluation f).arityPath.apply point)).line =
      (Total Y).restrict ((SignatureNativeDependentMappingPaths.totalTrajectory f).apply (readInput point).line)
        (SquareAxes.swapFresh d) := rfl

/-- The evaluator itself gives an actual strict model over each original two-sort prefix. -/
def evaluatedModel (X : Model B) : SignatureNativeGuardedCellModels.Model (rule B) where
  old := X
  value := (evaluation B).map X
  over := evaluation_index X
  onBoundary := rfl

def evaluatedArrow {X Y : Model B} (f : Arrow X Y) :
    SignatureNativeGuardedCellModels.Arrow (evaluatedModel X) (evaluatedModel Y) where
  old := f
  preserves := (evaluation B).natural f

theorem evaluated_reads_line {X : Model B} {d : Nat} (data : PathInput X d) :
    (evaluatedModel X).value.apply (nameInput
      (read (projection B) (pairIndex B) (pairEnd B)
        (((pathsAtIndex B).space X).restrict (write (projection B) (pairIndex B) (pairEnd B) data) CubeSub.weaken))
      (newestClock d)) = data.line :=
  evaluateCube_generic (Total X) data.line

variable {source target : SignatureNativeGuardedCellModels.Model (rule B)}

/-- The generated rule gives an actual guarded mapping-path model for any strict arrow. -/
def mappingPath (arrow : SignatureNativeGuardedCellModels.Arrow source target) :=
  SignatureNativeGuardedMappingPaths.model arrow (pathEvaluation arrow.old)

theorem mappingPath_trajectory (arrow : SignatureNativeGuardedCellModels.Arrow source target) {d : Nat}
    (point : ((input B).space (mappingPath arrow).old).At d) :
    (SignatureNativeDependentMappingPaths.totalTrajectory arrow.old).apply ((mappingPath arrow).value.apply point) =
      target.value.apply (((input B).motion arrow.old).apply point) :=
  congrArg (fun map => map.apply point) (SignatureNativeGuardedMappingPaths.model_trajectory arrow (pathEvaluation arrow.old))

end
end NatCubical.Glue.Sections.SignatureNativePathInputRule
