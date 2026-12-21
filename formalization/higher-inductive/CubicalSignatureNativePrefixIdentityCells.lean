import CubicalSignatureNativeClockEndpoints
import CubicalSignatureNativeCompiledTelescope

namespace NatCubical.Glue.Sections.SignatureNativePrefixIdentityCells

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCompiledTelescope (Prefix Declaration)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external projection weaken)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixIdentityInputs (Input identityArity write)
open SignatureNativePrefixRuleCompilation (arity guardShape)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellModels (Model)
open SignatureNativePathInputRule (Clock clockGuard newestClock)
open SignatureNativeClockEndpoints

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  (index : Morphism S (indices P.paths)) (ends : Bool → Morphism S (totals P.paths))

inductive Part : Type u where
  | argument
  | clock

def parts : Part.{u} → Shape P.paths
  | .argument => S
  | .clock => external P.paths Clock

def input : Shape P.paths := product (parts (S := S))

def argument : Morphism (input (S := S)) S := productProjection (parts (S := S)) .argument

def clock : Morphism (input (S := S)) (external P.paths Clock) :=
  productProjection (parts (S := S)) .clock

def site : Morphism (input (S := S)) (indices P.paths) := (argument (S := S)).thenMap index

abbrev guard (X : P.models.Obj) := (arity (input (S := S)) clock clockGuard).face X

variable {X Y : P.models.Obj} {d : Nat}

def name (point : (S.space X).At d) (time : (representable 1).At d) : ((input (S := S)).space X).At d
  | .argument => point
  | .clock => ⟨time⟩

private abbrev side (point : (faceContext (guard (S := S) X)).At d) : Bool :=
  readSign (point.val .clock).down

private theorem namedSign (point : (faceContext (guard (S := S) X)).At d) :
    (point.val .clock).down = RelativeMapHomotopy.endPosition (side point) := by
  obtain ⟨label, same⟩ := (clockGuard_iff.{u} ((point.val .clock).down)).mp point.property
  unfold side
  rw [same, readSign_end]

private theorem name_guard (point : (S.space X).At d) (label : Bool) :
    (guard (S := S) X).Holds (name point (RelativeMapHomotopy.endPosition label)) :=
  (clockGuard_iff.{u} _).mpr ⟨label, rfl⟩

private theorem sign_restrict {e : Nat} (point : (faceContext (guard (S := S) X)).At d) (sub : CubeSub d e) :
    side ((faceContext (guard (S := S) X)).restrict point sub) = side point := by
  change readSign ((representable 1).restrict (point.val .clock).down sub) = side point
  rw [namedSign point, endPosition_restrict, readSign_end]

private theorem sign_change (f : P.models.Hom X Y) (point : (faceContext (guard (S := S) X)).At d) :
    side (((guardShape (input (S := S)) clock clockGuard).change f).apply point) = side point := rfl

private theorem sign_motion (f : P.models.Hom X Y) (point : (faceContext (guard (S := S) (P.paths f).apex)).At d) :
    side (((guardShape (input (S := S)) clock clockGuard).motion f).apply point) = side point := by
  change readSign ((representable 1).restrict (point.val .clock).down CubeSub.weaken) = side point
  rw [namedSign point, endPosition_restrict, readSign_end]

/-- The two signed faces are read from the original clock and evaluate
    the corresponding endpoint expression at the unchanged argument. -/
def boundary : Morphism (guardShape (input (S := S)) clock clockGuard) (totals P.paths) where
  map X := ⟨fun point => ((ends (side point)).map X).apply (point.val .argument),
    fun point sub => (((ends (side point)).map X).natural (point.val .argument) sub).trans
      (congrArg (fun label => ((ends label).map X).apply (S.space X |>.restrict (point.val .argument) sub))
        (sign_restrict point sub).symm)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    (congrArg (fun move => move.apply (point.val .argument)) ((ends (side point)).natural f)).trans
      (congrArg (fun label => ((ends label).map _).apply ((S.change f).apply (point.val .argument)))
        (sign_change f point).symm)
  preserves f := Map.equal_of_apply_eq fun point =>
    (congrArg (fun move => move.apply (point.val .argument)) ((ends (side point)).preserves f)).trans
      (congrArg (fun label => ((ends label).map _).apply ((S.motion f).apply (point.val .argument)))
        (sign_motion f point).symm)

variable (typed : ∀ side X, ((ends side).map X).thenMap (P.carrier.obj X).projection.value = index.map X)

def declaration (generated : Generated P.paths S) : Declaration P where
  input := input
  formation := .products parts fun
    | .argument => generated
    | .clock => .fixed Clock
  externalProfile := Clock
  parameter := clock
  face := clockGuard
  index := site index
  boundary := boundary ends
  over X := Map.equal_of_apply_eq fun point =>
    congrArg (fun move => move.apply (point.val .argument)) (typed (side point) X)

variable (generated : Generated P.paths S)

theorem boundary_at (point : (S.space X).At d) (label : Bool) :
    ((declaration index ends typed generated).rule.boundary X).apply
      ⟨name point (RelativeMapHomotopy.endPosition label), name_guard point label⟩ =
      ((ends label).map X).apply point :=
  congrArg (fun label => ((ends label).map X).apply point) (readSign_end label)

variable (cell : Model (declaration index ends typed generated).rule)

private def whole {d : Nat} (point : (S.space cell.old).At d) :=
  cell.value.apply (name ((S.space cell.old).restrict point CubeSub.weaken) (newestClock d))

private theorem whole_over {d : Nat} (point : (S.space cell.old).At d) :
    (P.carrier.obj cell.old).projection.value.apply (whole index ends typed generated cell point) =
      (P.carrier.obj cell.old).index.family.total.restrict ((index.map cell.old).apply point) CubeSub.weaken :=
  (congrArg (fun move => move.apply (name ((S.space cell.old).restrict point CubeSub.weaken) (newestClock d))) cell.over).trans
    ((index.map cell.old).natural point CubeSub.weaken).symm

private theorem whole_end {d : Nat} (point : (S.space cell.old).At d) (label : Bool) :
    (P.carrier.obj cell.old).total.family.total.restrict (whole index ends typed generated cell point) (CubeSub.close label) =
      ((ends label).map cell.old).apply point := by
  let tuple := name ((S.space cell.old).restrict point CubeSub.weaken) (newestClock d)
  have restricted : ((input (S := S)).space cell.old).restrict tuple (CubeSub.close label) =
      name point (RelativeMapHomotopy.endPosition label) := by
    funext coord
    cases coord with
    | argument => exact restrict_weaken_close (S.space cell.old) point label
    | clock => exact congrArg ULift.up (newestClock_close d label)
  have wall := congrArg (fun value =>
      value.apply ⟨name point (RelativeMapHomotopy.endPosition label), name_guard point label⟩) cell.onBoundary
  exact ((cell.value.natural tuple (CubeSub.close label)).trans
    (congrArg cell.value.apply restricted)).trans (wall.trans (boundary_at index ends typed generated point label))

/-- The chosen cell gives an actual full native proof over its parameter,
    without an identity proof among its inputs. -/
def proof : Map (S.space cell.old) ((identityArity (projection P.paths) index ends).space cell.old) where
  apply point := write (projection P.paths) index ends {
    parameter := point
    line := whole index ends typed generated cell point
    endpoint := whole_end index ends typed generated cell point
    projects := whole_over index ends typed generated cell point }
  natural {d e} point sub := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let tuple := name ((S.space cell.old).restrict point CubeSub.weaken) (newestClock d)
      have restricted : ((input (S := S)).space cell.old).restrict tuple sub.lift =
          name ((S.space cell.old).restrict ((S.space cell.old).restrict point sub) CubeSub.weaken) (newestClock e) := by
        funext coord
        cases coord with
        | argument => exact restrict_weaken_lift (S.space cell.old) point sub
        | clock => exact congrArg ULift.up (newestClock_lift sub)
      exact (cell.value.natural tuple sub.lift).trans (congrArg cell.value.apply restricted)

/-- Strict model maps send the complete chosen proof to the corresponding
    complete target proof. The generic interval coordinate is fixed. -/
theorem proof_model_natural {target : Model (declaration index ends typed generated).rule}
    (move : SignatureNativeGuardedCellModels.Arrow cell target) :
    (proof index ends typed generated cell).thenMap
      ((identityArity (projection P.paths) index ends).change move.old) =
    (S.change move.old).thenMap (proof index ends typed generated target) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · let tuple := name ((S.space cell.old).restrict point CubeSub.weaken) (newestClock d)
    have named :
        ((input (S := S)).change move.old).apply tuple =
          name ((S.space target.old).restrict ((S.change move.old).apply point) CubeSub.weaken) (newestClock d) := by
      funext coord
      cases coord with
      | argument => exact ((S.change move.old).natural point CubeSub.weaken).symm
      | clock => rfl
    exact (move.preserves_at tuple).trans (congrArg target.value.apply named)

private theorem weaken_exchange (d : Nat) :
    (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)).thenDo (SquareAxes.swapFresh d) =
      (CubeSub.weaken : CubeSub d (d+1)).lift := by
  funext axis
  exact Fin.cases rfl (fun _ => rfl) axis

private theorem lift_exchange (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (SquareAxes.swapFresh d) =
      (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)) := by
  funext axis
  exact Fin.cases rfl (fun _ => rfl) axis

private abbrev install := declaration index ends typed generated

/-- A complete chosen proof is a usable evaluated expression in the
    next prefix. Its own generic axis and the model motion axis commute. -/
def proofValue :
    Morphism (weaken (install index ends typed generated).rule (install index ends typed generated).evaluation S)
      (weaken (install index ends typed generated).rule (install index ends typed generated).evaluation
        (identityArity (projection P.paths) index ends)) where
  map M := proof index ends typed generated M
  natural move := proof_model_natural index ends typed generated _ move
  preserves {M N} move := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let decl := install index ends typed generated
      let oldPath := P.paths move.old
      let source := name ((S.space oldPath.apex).restrict point CubeSub.weaken) (newestClock d)
      let moved := (decl.input.motion move.old).apply source
      let targetPoint := (S.motion move.old).apply point
      have swapped : (decl.input.space N.old).restrict moved (SquareAxes.swapFresh d) =
          name ((S.space N.old).restrict targetPoint CubeSub.weaken) (newestClock (d+1)) := by
        funext coord
        cases coord with
        | argument =>
          change (S.space N.old).restrict ((S.motion move.old).apply
            ((S.space oldPath.apex).restrict point CubeSub.weaken)) (SquareAxes.swapFresh d) = _
          rw [← (S.motion move.old).natural point CubeSub.weaken]
          exact ((S.space N.old).compose targetPoint _ _).trans
            (congrArg ((S.space N.old).restrict targetPoint) (lift_exchange d))
        | clock =>
          apply congrArg ULift.up
          exact (((representable 1).compose (newestClock d) CubeSub.weaken (SquareAxes.swapFresh d)).trans
            (congrArg ((representable 1).restrict (newestClock d)) (weaken_exchange d))).trans
            (newestClock_lift (CubeSub.weaken : CubeSub d (d+1)))
      have evaluated := congrArg (fun name => name.apply source) (decl.value.preserves move)
      change (P.carrier.obj N.old).total.family.total.restrict
        (oldPath.totalLine.apply ((decl.next.paths move).apex.value.apply source)) (SquareAxes.swapFresh d) = _
      exact (congrArg (fun cube => (P.carrier.obj N.old).total.family.total.restrict cube (SquareAxes.swapFresh d))
        evaluated).trans ((N.value.natural moved (SquareAxes.swapFresh d)).trans (congrArg N.value.apply swapped))

end
end NatCubical.Glue.Sections.SignatureNativePrefixIdentityCells
