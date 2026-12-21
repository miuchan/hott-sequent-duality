import CubicalSignatureNativeRelativeKanBoxArity
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxSignature

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Stage first)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap)
open SignatureNativeGuardedCellFilling (pullFace faceContext inclusion)
open SignatureNativePathInputRule (Clock evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_endpoint)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (endpoint)

universe u

noncomputable section

variable {A : Context.{u}} (X : Object A)

abbrev BoxCylinder := Product (boxes X) Clock.{u}

/-- The result base at a generalized probe is the box's original base
    line evaluated at the same complete clock. -/
def base : Map (BoxCylinder X) A where
  apply point := evaluateCube A point.1.val.parameter point.2.down
  natural point sub := evaluateCube_natural A point.1.val.parameter point.2.down sub

def wallFace : CofibrantParameterFace Cofibrations.original (BoxCylinder X) where
  extent point := point.1.val.extent
  pull _ _ := rfl
  allows point := point.1.property
  test _ _ := Classical.propDecidable _

def capFace : CofibrantParameterFace Cofibrations.original (BoxCylinder X) :=
  pullFace (single false) (snd (boxes X) Clock.{u})

def originalFace : CofibrantParameterFace Cofibrations.original (BoxCylinder X) :=
  (wallFace X).union (capFace X)

abbrev Boundary := faceContext (originalFace X)

private def onWall {d : Nat} (point : (BoxCylinder X).At d) (seen : (wallFace X).Holds point) : X.total.At d :=
  evaluateCube X.total (point.1.val.side.value CubeSub.identity seen) point.2.down

private theorem cap_clock {d : Nat} (point : (BoxCylinder X).At d) (active : (capFace X).Holds point) :
    point.2.down = RelativeMapHomotopy.endPosition false :=
  (single_holds false point.2).mp active

private theorem both_reads {d : Nat} (point : (BoxCylinder X).At d)
    (seen : (wallFace X).Holds point) (active : (capFace X).Holds point) :
    onWall X point seen = point.1.val.cap :=
  (congrArg (evaluateCube X.total (point.1.val.side.value CubeSub.identity seen)) (cap_clock X point active)).trans
    ((evaluateCube_endpoint X.total _ false).trans
      ((point.1.val.lower CubeSub.identity seen).trans (X.total.identity point.1.val.cap)))

private theorem wall_reads_sub {d e : Nat} (point : (BoxCylinder X).At d) (seen : (wallFace X).Holds point)
    (sub : CubeSub d e) (next : (wallFace X).Holds ((BoxCylinder X).restrict point sub)) :
    X.total.restrict (onWall X point seen) sub = onWall X ((BoxCylinder X).restrict point sub) next := by
  let wall := point.1.val.side
  have reads : X.total.restrict (wall.value CubeSub.identity seen) sub.lift =
      (point.1.val.pull sub).side.value CubeSub.identity next :=
    (wall.natural CubeSub.identity sub seen (point.1.val.extent.stable seen sub)).trans
      (wall.value_congr ((cube_left_identity sub).trans (cube_right_identity sub).symm) _ next)
  exact (evaluateCube_natural X.total (wall.value CubeSub.identity seen) point.2.down sub).trans
    (congrArg (fun value => evaluateCube X.total value ((representable 1).restrict point.2.down sub)) reads)

private def boundaryAt {d : Nat} (point : (Boundary X).At d) : X.total.At d := by
  classical
  exact if seen : (wallFace X).Holds point.val then onWall X point.val seen else point.val.1.val.cap

private theorem boundary_on_wall {d : Nat} (point : (Boundary X).At d) (seen : (wallFace X).Holds point.val) :
    boundaryAt X point = onWall X point.val seen := by
  unfold boundaryAt
  rw [dite_eq_left seen]

private theorem boundary_on_cap {d : Nat} (point : (Boundary X).At d) (seen : (capFace X).Holds point.val) :
    boundaryAt X point = point.val.1.val.cap := by
  classical
  by_cases wall : (wallFace X).Holds point.val
  · exact (boundary_on_wall X point wall).trans (both_reads X point.val wall seen)
  · unfold boundaryAt
    rw [dite_eq_right wall]

/-- On the boundary use the actual side line when visible and the cap at
    zero. Their overlap is the original relative box's lower equation. -/
def boundaryMap : Map (Boundary X) X.total where
  apply := boundaryAt X
  natural point sub := by
    let moved := (Boundary X).restrict point sub
    rcases point.property with visible | visible
    · exact (congrArg (fun value => X.total.restrict value sub) (boundary_on_wall X point visible)).trans
        ((wall_reads_sub X point.val visible sub ((wallFace X).stable visible sub)).trans
          (boundary_on_wall X moved ((wallFace X).stable visible sub)).symm)
    · exact (congrArg (fun value => X.total.restrict value sub) (boundary_on_cap X point visible)).trans
        (boundary_on_cap X moved ((capFace X).stable visible sub)).symm

theorem boundary_cap {d : Nat} (point : (Boundary X).At d) (active : (capFace X).Holds point.val) :
    (boundaryMap X).apply point = point.val.1.val.cap := boundary_on_cap X point active

theorem boundary_wall {d : Nat} (point : (Boundary X).At d) (active : (wallFace X).Holds point.val) :
    (boundaryMap X).apply point = onWall X point.val active := boundary_on_wall X point active

theorem boundary_over : (boundaryMap X).thenMap X.project = (inclusion (originalFace X)).thenMap (base X) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with visible | visible
  · let box := point.val.1.val
    let value := box.side.value CubeSub.identity visible
    have same := (box.sideAt CubeSub.identity visible).trans
      ((congrArg (A.restrict box.parameter) (cube_lift_identity d)).trans (A.identity box.parameter))
    exact (congrArg X.project.apply (boundary_on_wall X point visible)).trans
      ((evaluateCube_map X.project value point.val.2.down).trans
        (congrArg (fun cube => evaluateCube A cube point.val.2.down) same))
  · exact (congrArg X.project.apply (boundary_on_cap X point visible)).trans
      (point.val.1.val.capAt.trans ((evaluateCube_endpoint A point.val.1.val.parameter false).symm.trans
        (congrArg (evaluateCube A point.val.1.val.parameter) (cap_clock X point.val visible).symm)))

section Moves

variable {X Y Z : Object A} (change : Move X Y)

def inputMap : Map (BoxCylinder X) (BoxCylinder Y) :=
  tensor (SignatureNativeRelativeKanBoxArity.map change) (Map.identityMap _)

def guardMap : Map (Boundary X) (Boundary Y) where
  apply point := ⟨(inputMap change).apply point.val, point.property⟩
  natural point sub := Subtype.ext ((inputMap change).natural point.val sub)

theorem boundary_natural : (guardMap change).thenMap (boundaryMap Y) = (boundaryMap X).thenMap change.val := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with visible | visible
  · exact (boundary_on_wall Y ((guardMap change).apply point) visible).trans
      ((evaluateCube_map change.val (point.val.1.val.side.value CubeSub.identity visible) point.val.2.down).symm.trans
        (congrArg change.val.apply (boundary_on_wall X point visible).symm))
  · exact (boundary_on_cap Y ((guardMap change).apply point) visible).trans
      (congrArg change.val.apply (boundary_on_cap X point visible).symm)

end Moves

def inputs (A : Context.{u}) : Endofunctor A where
  obj X := ⟨BoxCylinder X, base X⟩
  map f := ⟨inputMap f, rfl⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (SignatureNativeRelativeKanBoxArity.map_id X)) rfl)
  map_comp f g := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (SignatureNativeRelativeKanBoxArity.map_comp f g)) rfl)

def guards (A : Context.{u}) : Endofunctor A where
  obj X := ⟨Boundary X, (inclusion (originalFace X)).thenMap (base X)⟩
  map f := ⟨guardMap f, rfl⟩
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.val.apply point.val) ((inputs A).map_id X)))
  map_comp f g := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.val.apply point.val) ((inputs A).map_comp f g)))

/-- One recursive relative signature attaches every original CCHM box
    along its complete cap and wall. It preserves literal seed cubes. -/
def signature (A : Context.{u}) : Signature A where
  input := inputs A
  guard := guards A
  includeGuard X := ⟨inclusion (originalFace X), rfl⟩
  boundary X := ⟨boundaryMap X, boundary_over X⟩
  guard_natural _ := rfl
  boundary_natural f := boundary_natural f
  guard_mono _ _ _ _ same := Subtype.ext same
  input_mono {X Y} f mono d first next same := Prod.ext
    (SignatureNativeRelativeKanBoxArity.map_mono f mono d (congrArg Prod.fst same))
    (congrArg (fun point : (BoxCylinder Y).At d => point.2) same)
  overlap f _ _ guard input same := by
    have visible : (originalFace _).Holds ((inputMap f).apply input) := same ▸ guard.property
    exact ⟨⟨input, visible⟩, Subtype.ext same.symm, rfl⟩

/-- The first free attachment uses the entire original relative guard. -/
def firstStage : Stage (signature A) := first (signature A) X

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxSignature
