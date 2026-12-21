import CubicalSignatureNativePrefixRecursiveCellTower
import CubicalSignatureNativePathInputExactness

namespace NatCubical.Glue.Sections.SignatureNativePrefixVerticalPathTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputExactness (Vertical verticalIndex verticalEndpoint verticalEndpoint_over_at verticalMap)
open SignatureNativePathInputRule (Clock clockGuard evaluateCube evaluateCube_map evaluateCube_natural
  evaluateCube_constant evaluateCube_endpoint)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_restrict readSign_end readSign_recovers)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}}

abbrev ClockBoundary := faceContext clockGuard.{u}

def verticalMove {X Y : Object A} (f : Move X Y) : Map (Vertical X.project) (Vertical Y.project) :=
  verticalMap X.project Y.project f.val (Map.identityMap A) f.property

/-- The actual vertical path, with its complete projected index fixed,
    accompanied by an independent clock or signed face. -/
def withClocks (Q : Context.{u}) : Endofunctor A where
  obj X := ⟨Product (Vertical X.project) Q, (fst (Vertical X.project) Q).thenMap (verticalIndex X.project)⟩
  map f := ⟨tensor (verticalMove f) (Map.identityMap Q), rfl⟩
  map_id _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Prod.ext (Subtype.ext rfl) rfl)
  map_comp _ _ := Subtype.ext (Map.equal_of_apply_eq fun _ => Prod.ext (Subtype.ext rfl) rfl)

abbrev Input (X : Object A) := (withClocks Clock).obj X

abbrev Guard (X : Object A) := (withClocks ClockBoundary).obj X

def includeGuard (X : Object A) : Move (Guard X) (Input X) :=
  ⟨tensor (Map.identityMap (Vertical X.project)) (inclusion clockGuard), rfl⟩

private def boundaryMap (X : Object A) : Map (Guard X).total X.total where
  apply point := (verticalEndpoint X.project (readSign point.2.val.down)).apply point.1
  natural point sub := by
    have sign := readSign_restrict.{u} point.2.val.down point.2.property sub
    change X.total.restrict ((verticalEndpoint X.project (readSign point.2.val.down)).apply point.1) sub =
      (verticalEndpoint X.project (readSign ((representable 1).restrict point.2.val.down sub))).apply
        ((Vertical X.project).restrict point.1 sub)
    rw [sign]
    exact (verticalEndpoint X.project (readSign point.2.val.down)).natural point.1 sub

def boundary (X : Object A) : Move (Guard X) X :=
  ⟨boundaryMap X, Map.equal_of_apply_eq fun point =>
    verticalEndpoint_over_at X.project point.1 (readSign point.2.val.down)⟩

theorem guard_natural {X Y : Object A} (f : Move X Y) :
    ((withClocks ClockBoundary).map f).val.thenMap (includeGuard Y).val =
      (includeGuard X).val.thenMap ((withClocks Clock).map f).val := rfl

theorem boundary_natural {X Y : Object A} (f : Move X Y) :
    ((withClocks ClockBoundary).map f).val.thenMap (boundary Y).val = (boundary X).val.thenMap f.val :=
  Map.equal_of_apply_eq fun point => f.val.natural point.1.val.2 (CubeSub.close (readSign point.2.val.down))

theorem guard_mono (X : Object A) : Mono (includeGuard X).val := by
  intro d first next same
  exact Prod.ext (congrArg (fun point : (Input X).total.At d => point.1) same)
    (Subtype.ext (congrArg (fun point : (Input X).total.At d => point.2) same))

theorem vertical_mono {X Y : Object A} (f : Move X Y) (mono : Mono f.val) : Mono (verticalMove f) := by
  intro d first next same
  have identified := congrArg (fun point : (Vertical Y.project).At d => point.val) same
  exact Subtype.ext (Prod.ext (congrArg (fun point : A.At d × Y.total.At (d+1) => point.1) identified)
    (mono (d+1) (congrArg (fun point : A.At d × Y.total.At (d+1) => point.2) identified)))

theorem input_mono {X Y : Object A} (f : Move X Y) (mono : Mono f.val) : Mono ((withClocks Clock).map f).val := by
  intro d first next same
  exact Prod.ext (vertical_mono f mono d (congrArg (fun point : (Input Y).total.At d => point.1) same))
    (congrArg (fun point : (Input Y).total.At d => point.2) same)

/-- The overlap of the inherited arity and new guard lies at the same
    original clock. Its inverse keeps the complete old vertical path. -/
theorem overlap {X Y : Object A} (f : Move X Y) :
    ExactOverlap (includeGuard Y).val ((withClocks Clock).map f).val ((withClocks ClockBoundary).map f).val (includeGuard X).val := by
  intro d guard input same
  have clock : guard.2.val = input.2 := congrArg Prod.snd same
  let active : clockGuard.Holds input.2 := clock ▸ guard.2.property
  refine ⟨(input.1, ⟨input.2, active⟩), ?_, rfl⟩
  exact Prod.ext (congrArg Prod.fst same).symm (Subtype.ext clock.symm)

section CompleteOverlap

variable {X Y : Object A} (f : Move X Y)

private abbrev matching := (((withClocks Clock).map f).val).pullback (includeGuard Y).val

private def unpack : Map (matching f) (Guard X).total where
  apply {d} point :=
    let same := congrArg (fun input : (Input Y).total.At d => input.2) point.property
    (point.val.2.1, ⟨point.val.2.2, same.symm ▸ point.val.1.2.property⟩)
  natural _ _ := Prod.ext rfl (Subtype.ext rfl)

/-- The actual overlap is a strict pullback on presheaves, even for an
    arrow that identifies some of the vertical paths. -/
def overlapPullback : TotalPullback (includeGuard Y).val ((withClocks Clock).map f).val
    ((withClocks ClockBoundary).map f).val (includeGuard X).val where
  square := guard_natural f
  unpack := unpack f
  unpack_left := Map.equal_of_apply_eq fun {d} point => Prod.ext
    (congrArg (fun input : (Input Y).total.At d => input.1) point.property)
    (Subtype.ext (congrArg (fun input : (Input Y).total.At d => input.2) point.property))
  unpack_right := rfl
  unpack_pair _ := rfl

end CompleteOverlap

/-- The raw recursive path cell retains both actual signed faces over its
    unchanged result index, before any replacement adds chosen fillers. -/
def signature (A : Context.{u}) : Signature A where
  input := withClocks Clock
  guard := withClocks ClockBoundary
  includeGuard := includeGuard
  boundary := boundary
  guard_natural := guard_natural
  boundary_natural := boundary_natural
  guard_mono := guard_mono
  input_mono := input_mono
  overlap f _ := overlap f

def signedInput (X : Object A) (side : Bool) : Map (Vertical X.project) (Guard X).total where
  apply path := (path, ⟨⟨endPosition side⟩, (clockGuard_iff.{u} _).mpr ⟨side, rfl⟩⟩)
  natural _ sub := Prod.ext rfl (Subtype.ext (congrArg ULift.up (SignatureNativeClockEndpoints.endPosition_restrict side sub)))

theorem signed_boundary (X : Object A) (side : Bool) :
    (signedInput X side).thenMap (boundary X).val = verticalEndpoint X.project side := by
  apply Map.equal_of_apply_eq
  intro d path
  exact congrArg (fun side => (verticalEndpoint X.project side).apply path) (readSign_end side)

/-- The original vertical path itself gives one raw algebra, by actual
    specialization of the innermost coordinate at the incoming clock. -/
def evaluate (X : Object A) : Move (Input X) X :=
  ⟨⟨fun point => evaluateCube X.total point.1.val.2 point.2.down,
    fun point sub => evaluateCube_natural X.total point.1.val.2 point.2.down sub⟩,
    Map.equal_of_apply_eq fun point => (evaluateCube_map X.project point.1.val.2 point.2.down).trans
      ((congrArg (fun line => evaluateCube A line point.2.down) point.1.property).trans
        (evaluateCube_constant A point.1.val.1 point.2.down))⟩

theorem evaluate_guard (X : Object A) : (includeGuard X).val.thenMap (evaluate X).val = (boundary X).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let sign := readSign point.2.val.down
  exact (congrArg (evaluateCube X.total point.1.val.2) (readSign_recovers.{u} point.2.val.down point.2.property)).trans
    (evaluateCube_endpoint X.total point.1.val.2 sign)

def rawAlgebra (X : Object A) : Algebra (signature A) := ⟨X, evaluate X, evaluate_guard X⟩

theorem evaluate_natural {X Y : Object A} (f : Move X Y) :
    ((withClocks Clock).map f).val.thenMap (evaluate Y).val = (evaluate X).val.thenMap f.val :=
  Map.equal_of_apply_eq fun point => (evaluateCube_map f.val point.1.val.2 point.2.down).symm

section Written

open SignatureNativeDependentSorts (Model)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePathInputExactness (arityIso nameArity_index nameArity_guard nameArity_boundary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

variable {B : Context.{u}} (X : Model B)

abbrev pointObject : Object X.index.family.total := ⟨X.total.family.total, X.projection.value⟩

private abbrev normalized := Parameters (Vertical X.projection.value) 1

private def dropClock : Map (Input (pointObject X)).total (normalized X) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

private def keepClock : Map (normalized X) (Input (pointObject X)).total :=
  ⟨fun point => (point.1, ⟨point.2⟩), fun _ _ => rfl⟩

/-- The raw input has precisely the same original parameters, complete
    vertical proof and clock as the native written path-input arity. -/
def writtenIso : Iso (Input (pointObject X)).total ((SignatureNativePathInputRule.input B).space X) where
  forward := (dropClock X).thenMap (arityIso X).backward
  backward := (arityIso X).forward.thenMap (keepClock X)
  backward_forward point := congrArg (keepClock X).apply ((arityIso X).forward_backward ((dropClock X).apply point))
  forward_backward point := (arityIso X).backward_forward point

theorem written_index : (writtenIso X).forward.thenMap ((SignatureNativePathInputRule.rule B).index X) =
    (Input (pointObject X)).project :=
  congrArg (dropClock X).thenMap (nameArity_index X)

theorem written_guard {d : Nat} (point : (Input (pointObject X)).total.At d) :
    ((SignatureNativePathInputRule.rule B).arity.face X).Holds ((writtenIso X).forward.apply point) ↔
      clockGuard.Holds point.2 :=
  (nameArity_guard X ((dropClock X).apply point)).trans (clockGuard_iff.{u} point.2.down).symm

def writtenGuard : Map (Guard (pointObject X)).total (faceContext ((SignatureNativePathInputRule.rule B).arity.face X)) where
  apply point := ⟨(writtenIso X).forward.apply (point.1, point.2.val),
    (written_guard X (point.1, point.2.val)).mpr point.2.property⟩
  natural point sub := Subtype.ext ((writtenIso X).forward.natural (point.1, point.2.val) sub)

private def readGuard {d : Nat} (point : (faceContext ((SignatureNativePathInputRule.rule B).arity.face X)).At d) :
    (Guard (pointObject X)).total.At d :=
  let named := (writtenIso X).backward.apply point.val
  let visible : ((SignatureNativePathInputRule.rule B).arity.face X).Holds ((writtenIso X).forward.apply named) :=
    ((writtenIso X).forward_backward point.val).symm ▸ point.property
  (named.1, ⟨named.2, (written_guard X named).mp visible⟩)

/-- The actual written guard and the literal vertical-path signed guard
    are inverse presentations, preserving the original two components. -/
def writtenGuardIso : Iso (Guard (pointObject X)).total (faceContext ((SignatureNativePathInputRule.rule B).arity.face X)) where
  forward := writtenGuard X
  backward := ⟨readGuard X, fun point sub =>
      let reads := (writtenIso X).backward.natural point.val sub
      Prod.ext (congrArg (fun point : (Input (pointObject X)).total.At _ => point.1) reads)
        (Subtype.ext (congrArg (fun point : (Input (pointObject X)).total.At _ => point.2) reads))⟩
  backward_forward point :=
    let reads := (writtenIso X).backward_forward (point.1, point.2.val)
    Prod.ext (congrArg (fun point : (Input (pointObject X)).total.At _ => point.1) reads)
      (Subtype.ext (congrArg (fun point : (Input (pointObject X)).total.At _ => point.2) reads))
  forward_backward point := Subtype.ext ((writtenIso X).forward_backward point.val)

theorem written_boundary : (writtenGuard X).thenMap ((SignatureNativePathInputRule.rule B).boundary X) =
    (boundary (pointObject X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let sign := readSign point.2.val.down
  have clock := readSign_recovers.{u} point.2.val.down point.2.property
  have coordinate : point = (signedInput (pointObject X) sign).apply point.1 :=
    Prod.ext rfl (Subtype.ext (congrArg ULift.up clock))
  exact (congrArg (fun tick => ((SignatureNativePathInputRule.rule B).boundary X).apply ((writtenGuard X).apply tick))
    coordinate).trans (nameArity_boundary X point.1 sign)

theorem written_inclusion : ((includeGuard (pointObject X)).val).thenMap (writtenIso X).forward =
    (writtenGuardIso X).forward.thenMap (inclusion ((SignatureNativePathInputRule.rule B).arity.face X)) := rfl

end Written

end
end NatCubical.Glue.Sections.SignatureNativePrefixVerticalPathTower
