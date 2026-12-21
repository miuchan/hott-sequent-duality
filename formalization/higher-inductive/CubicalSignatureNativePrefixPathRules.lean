import CubicalSignatureNativePrefixExactExpressions
import CubicalSignatureNativePathInputRule

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathRules

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Total)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection external)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixIdentityInputs (identityArity Input read write)
open SignatureNativePrefixExactExpressions (Generated relative)
open SignatureNativePrefixRuleCompilation (arity guardShape guardInclusion compile pathEvaluation)
open SignatureNativeGuardedCellModels (Model Arrow Rule)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativePathInputRule (ArgumentPart Clock clockGuard evaluateCube evaluateCube_natural
  evaluateCube_map evaluateCube_motion evaluateCube_endpoint evaluateCube_constant evaluateCube_generic newestClock)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {S : Shape P}
  (index : Morphism S (indices P)) (ends : Bool → Morphism S (totals P))

def lines : Shape P := identityArity (projection P) index ends

def parts : ArgumentPart.{u} → Shape P
  | .identity => lines index ends
  | .clock => external P Clock

def input : Shape P := product (parts index ends)

def clock : Morphism (input index ends) (external P Clock) :=
  productProjection (parts index ends) .clock

def original : Morphism (input index ends) S :=
  (productProjection (parts index ends) .identity).thenMap
    (SignatureNativePrefixIdentityInputs.parameter (projection P) index ends)

def result : Morphism (input index ends) (indices P) :=
  (original index ends).thenMap index

variable {X : C.Obj} {d : Nat}

abbrev Line := Input (projection P) index ends

def readLine (point : ((input index ends).space X).At d) : Line index ends X d :=
  read (projection P) index ends (point .identity)

def nameLine (line : Line index ends X d) (time : (representable 1).At d) :
    ((input index ends).space X).At d
  | .identity => write (projection P) index ends line
  | .clock => ⟨time⟩

/-- Evaluating the full input line at the chosen clock is an expression
    over the actual prefix. -/
def evaluate : Morphism (input index ends) (totals P) where
  map X := ⟨fun point => evaluateCube (Total (carrier.obj X)) (readLine index ends point).line (point .clock).down,
    fun point sub => evaluateCube_natural (Total (carrier.obj X)) (readLine index ends point).line (point .clock).down sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    evaluateCube_map (carrier.map f).total.value (readLine index ends point).line (point .clock).down
  preserves f := Map.equal_of_apply_eq fun point =>
    (evaluateCube_motion (P f).totalLine (readLine index ends point).line (point .clock).down).symm

theorem evaluate_over (X : C.Obj) :
    ((evaluate index ends).map X).thenMap (carrier.obj X).projection.value = (result index ends).map X := by
  apply Map.equal_of_apply_eq
  intro d point
  let line := readLine index ends point
  exact (evaluateCube_map (carrier.obj X).projection.value line.line (point .clock).down).trans
    ((congrArg (fun value => evaluateCube _ value (point .clock).down) line.projects).trans
      (evaluateCube_constant _ (((result index ends).map X).apply point) (point .clock).down))

def boundary : Morphism (guardShape (input index ends) (clock index ends) clockGuard) (totals P) :=
  (guardInclusion (input index ends) (clock index ends) clockGuard).thenMap (evaluate index ends)

theorem boundary_over (X : C.Obj) :
    ((boundary index ends).map X).thenMap (carrier.obj X).projection.value =
      (inclusion ((arity (input index ends) (clock index ends) clockGuard).face X)).thenMap
        ((result index ends).map X) :=
  congrArg (inclusion ((arity (input index ends) (clock index ends) clockGuard).face X)).thenMap
    (evaluate_over index ends X)

/-- Compile the signed path-argument rule from its actual index and endpoint
    expressions, independently of how many earlier constructors they read. -/
def rule : Rule carrier :=
  compile (input index ends) (clock index ends) clockGuard (result index ends)
    (boundary index ends) (boundary_over index ends)

def evaluation {X Y : C.Obj} (f : C.Hom X Y) :=
  pathEvaluation (input index ends) (clock index ends) clockGuard f (result index ends)
    (boundary index ends) (boundary_over index ends)

def generated (parameters : Generated P S) : Generated P (input index ends) :=
  .products (parts index ends) fun
    | .identity => relative (projection P) index ends parameters .total .index
    | .clock => .fixed Clock

/-- The same construction supplies a concrete value satisfying the compiled guard. -/
def evaluatedModel (X : C.Obj) : Model (rule index ends) where
  old := X
  value := (evaluate index ends).map X
  over := evaluate_over index ends X
  onBoundary := rfl

def evaluatedArrow {X Y : C.Obj} (f : C.Hom X Y) : Arrow (evaluatedModel index ends X) (evaluatedModel index ends Y) :=
  ⟨f, (evaluate index ends).natural f⟩

theorem evaluated_endpoint (line : Line index ends X d) (side : Bool) :
    (evaluatedModel index ends X).value.apply (nameLine index ends line (RelativeMapHomotopy.endPosition side)) =
      ((ends side).map X).apply line.parameter := by
  change evaluateCube _ line.line (RelativeMapHomotopy.endPosition side) = _
  exact (evaluateCube_endpoint _ _ side).trans (line.endpoint side)

def weakenLine (line : Line index ends X d) : Line index ends X (d+1) :=
  read (projection P) index ends ((lines index ends).space X |>.restrict
    (write (projection P) index ends line) CubeSub.weaken)

theorem evaluated_whole (line : Line index ends X d) :
    (evaluatedModel index ends X).value.apply
      (nameLine index ends (weakenLine index ends line) (newestClock d)) = line.line :=
  evaluateCube_generic _ line.line

end
end NatCubical.Glue.Sections.SignatureNativePrefixPathRules
