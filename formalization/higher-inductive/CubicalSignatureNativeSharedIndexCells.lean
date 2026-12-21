import CubicalSignatureNativeGuardedMappingPaths
import CubicalSignatureChosenAdmittedPaths

namespace NatCubical.Glue.Sections.SignatureNativeSharedIndexCells

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow category matchingTarget matchingMap)
open SignatureNativeGuardedCellModels (Arity Rule)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace pullInclusion)
open SignatureNativeGuardedMappingPaths (PathEvaluation)
open SignatureNativeDependentMappingPaths
  (indexTrajectory totalTrajectory indexTrajectory_lower indexTrajectory_upper trajectory_lower trajectory_upper
    trajectory_index indexGraph_trajectory trajectory_graph)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ChosenAdmittedPaths.ProbeBlending
  (discreteCore)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B}
variable (J : Type u) (K : Context.{u})

/-- Every position has its own total value at one and the same actual index. -/
structure Point (X : Model B) (d : Nat) where
  index : X.index.family.total.At d
  values : J → X.total.family.total.At d
  parameter : K.At d
  over : ∀ j, X.projection.value.apply (values j) = index

theorem Point.ext {d : Nat} {first next : Point J K X d}
    (index : first.index = next.index) (values : first.values = next.values)
    (parameter : first.parameter = next.parameter) : first = next := by
  cases first
  cases next
  cases index
  cases values
  cases parameter
  rfl

/-- The actual arity, with no finiteness condition on the fixed small set of positions. -/
def space (X : Model B) : Context.{u} where
  At := Point J K X
  restrict point sub :=
    ⟨X.index.family.total.restrict point.index sub,
      fun j => X.total.family.total.restrict (point.values j) sub,
      K.restrict point.parameter sub, fun j =>
        (X.projection.value.natural (point.values j) sub).symm.trans
          (congrArg (fun a => X.index.family.total.restrict a sub) (point.over j))⟩
  identity point := Point.ext J K (X.index.family.total.identity point.index)
    (funext fun j => X.total.family.total.identity (point.values j)) (K.identity point.parameter)
  compose point first next := Point.ext J K (X.index.family.total.compose point.index first next)
    (funext fun j => X.total.family.total.compose (point.values j) first next) (K.compose point.parameter first next)
  congruent point _ _ same := Point.ext J K (X.index.family.total.congruent point.index same)
    (funext fun j => X.total.family.total.congruent (point.values j) same) (K.congruent point.parameter same)

def parameter (X : Model B) : Map (space J K X) K :=
  ⟨Point.parameter, fun _ _ => rfl⟩

def indexName (X : Model B) : Map (space J K X) X.index.family.total :=
  ⟨Point.index, fun _ _ => rfl⟩

def valueName (X : Model B) (j : J) : Map (space J K X) X.total.family.total :=
  ⟨fun point => point.values j, fun _ _ => rfl⟩

def move (f : Arrow X Y) : Map (space J K X) (space J K Y) where
  apply point := ⟨f.index.value.apply point.index, fun j => f.total.value.apply (point.values j), point.parameter,
    fun j => (f.commutes_at (point.values j)).symm.trans (congrArg f.index.value.apply (point.over j))⟩
  natural point sub := Point.ext J K (f.index.value.natural point.index sub)
    (funext fun j => f.total.value.natural (point.values j) sub) rfl

theorem move_id (X : Model B) : move J K (Arrow.id X) = Map.identityMap (space J K X) :=
  Map.equal_of_apply_eq fun _ => Point.ext J K rfl rfl rfl

theorem move_comp (one : Arrow X Y) (next : Arrow Y Z) :
    move J K (one.thenMap next) = (move J K one).thenMap (move J K next) :=
  Map.equal_of_apply_eq fun _ => Point.ext J K rfl rfl rfl

abbrev positions := discreteCore J

variable {K} (C : CofibrantParameterFace Cofibrations.original K)

def guard (X : Model B) : CofibrantParameterFace Cofibrations.original (space J K X) :=
  pullFace C (parameter J K X)

def guardParameter (X : Model B) : Map (faceContext (guard J C X)) (faceContext C) :=
  pullInclusion C (parameter J K X)

variable (choose : Map (faceContext C) (positions J))

/-- The selected position may vary naturally along the fixed arity face. -/
def boundary (X : Model B) : Map (faceContext (guard J C X)) X.total.family.total where
  apply point := point.val.values (choose.apply ((guardParameter J C X).apply point))
  natural point sub := by
    have chosen := ((guardParameter J C X).thenMap choose).natural point sub
    exact congrArg (fun j => X.total.family.total.restrict (point.val.values j) sub) chosen

def arity (B : Context.{u}) : Arity (category B) where
  space := space J K
  change := move J K
  change_id := move_id J K
  change_comp := move_comp J K
  face := guard J C
  face_change _ _ _ := rfl

/-- A constructor may use arbitrarily many small positions over the same
    index, with the prescribed boundary selecting an actual position. -/
def rule (B : Context.{u}) : Rule (nativeCarrier B) where
  arity := arity J C B
  index := indexName J K
  index_natural _ := Map.equal_of_apply_eq fun _ => rfl
  boundary := boundary J C choose
  boundary_over _ := Map.equal_of_apply_eq fun point => point.val.over (choose.apply ((guardParameter J C _).apply point))
  boundary_natural _ := Map.equal_of_apply_eq fun _ => rfl

section Paths

variable (f : Arrow X Y)

private abbrev apex := SignatureNativeDependentMappingPaths.model f
private abbrev first := SignatureNativeDependentMappingPaths.left f
private abbrev last := SignatureNativeDependentMappingPaths.right f
private abbrev diagonal := SignatureNativeDependentMappingPaths.graph f

/-- The moving shared index and every complete total path are evaluated
    at the same probe. The fixed parameter is weakened in the path axis. -/
def arityPath : Map (space J K (apex f)) (paths (space J K Y)) where
  apply point := ⟨(indexTrajectory f).apply point.index, fun j => (totalTrajectory f).apply (point.values j),
    K.restrict point.parameter CubeSub.weaken, fun j =>
      (trajectory_index f (point.values j)).trans (congrArg (indexTrajectory f).apply (point.over j))⟩
  natural point sub := Point.ext J K ((indexTrajectory f).natural point.index sub)
    (funext fun j => (totalTrajectory f).natural (point.values j) sub)
    (restrict_weaken_lift K point.parameter sub)

theorem arityPath_lower :
    (arityPath (K := K) J f).thenMap (endpoint (space J K Y) false) = (move J K (first f)).thenMap (move J K f) :=
  Map.equal_of_apply_eq fun point => Point.ext J K
    (congrArg (fun map => map.apply point.index) (indexTrajectory_lower f))
    (funext fun j => congrArg (fun map => map.apply (point.values j)) (trajectory_lower f))
    (restrict_weaken_close K point.parameter false)

theorem arityPath_upper : (arityPath (K := K) J f).thenMap (endpoint (space J K Y) true) = move J K (last f) :=
  Map.equal_of_apply_eq fun point => Point.ext J K
    (congrArg (fun map => map.apply point.index) (indexTrajectory_upper f))
    (funext fun j => congrArg (fun map => map.apply (point.values j)) (trajectory_upper f))
    (restrict_weaken_close K point.parameter true)

theorem arityPath_index :
    (arityPath (K := K) J f).thenMap (applyPaths (indexName J K Y)) =
      (indexName J K (apex f)).thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq fun _ => rfl

def guardPath : Map (faceContext (guard J C (apex f))) (paths (faceContext (guard J C Y))) where
  apply point := ⟨(arityPath (K := K) J f).apply point.val, C.stable (value := point.val.parameter) point.property CubeSub.weaken⟩
  natural point sub := Subtype.ext ((arityPath (K := K) J f).natural point.val sub)

theorem guardPath_arity :
    (guardPath J C f).thenMap (applyPaths (inclusion (guard J C Y))) =
      (inclusion (guard J C (apex f))).thenMap (arityPath (K := K) J f) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem guardPath_boundary :
    (guardPath J C f).thenMap (applyPaths (boundary J C choose Y)) =
      (boundary J C choose (apex f)).thenMap (totalTrajectory f) := by
  apply Map.equal_of_apply_eq
  intro d point
  let parameter := (guardParameter J C (apex f)).apply point
  have chosen := choose.natural parameter CubeSub.weaken
  exact congrArg (fun j => (totalTrajectory f).apply (point.val.values j)) chosen.symm

theorem arityPath_graph :
    (move J K (diagonal f)).thenMap (arityPath (K := K) J f) =
      (move J K f).thenMap
        (constant (space J K Y)) :=
  Map.equal_of_apply_eq fun point => Point.ext J K (indexGraph_trajectory f point.index)
    (funext fun j => trajectory_graph f (point.values j)) rfl

/-- All three reads and the guard hold on the same whole path, for any small position type. -/
def pathEvaluation : PathEvaluation (rule J C choose B) f where
  arityPath := arityPath (K := K) J f
  arity_lower := arityPath_lower (K := K) J f
  arity_upper := arityPath_upper (K := K) J f
  arity_index := arityPath_index (K := K) J f
  guardPath := guardPath J C f
  guard_arity := guardPath_arity J C f
  guard_read := guardPath_boundary J C choose f
  arity_graph := arityPath_graph (K := K) J f

end Paths

section Matching

variable (K)
variable (f : Arrow X Y)
  (indexKan : Kan Cofibrations.original f.index.value)
  (matchingKan : Kan Cofibrations.original (matchingMap f))

private def indexBox {d : Nat} (box : Box (move J K f) d) : Box f.index.value d where
  parameter := box.parameter.index
  extent := box.extent
  cap := box.cap.index
  side := box.side.map (indexName J K X)
  capAt := congrArg Point.index box.capAt
  sideAt sub visible := congrArg Point.index (box.sideAt sub visible)
  lower sub visible := congrArg Point.index (box.lower sub visible)

private theorem indexBox_pull {d e : Nat} (box : Box (move J K f) d) (sub : CubeSub d e) :
    (indexBox J K f box).pull sub = indexBox J K f (box.pull sub) :=
  Box.ext_components rfl rfl rfl fun _ _ _ => rfl

variable {d : Nat} (box : Box (move J K f) d) (allowed : Cofibrations.original.allows box.extent)

private abbrev indexFill := indexKan.cchmFilling.fill (indexBox J K f box) allowed

private def branchParameter (j : J) : (matchingTarget f).At (d+1) :=
  ⟨(box.parameter.values j, indexFill J K f indexKan box allowed),
    (indexKan.cchmFilling.atParameter (indexBox J K f box) allowed).trans (box.parameter.over j).symm⟩

private def branchBox (j : J) : Box (matchingMap f) d where
  parameter := branchParameter J K f indexKan box allowed j
  extent := box.extent
  cap := box.cap.values j
  side := box.side.map (valueName J K X j)
  capAt := Subtype.ext (Prod.ext (congrArg (fun point => point.values j) box.capAt)
    ((box.cap.over j).trans (indexKan.cchmFilling.lower (indexBox J K f box) allowed).symm))
  sideAt sub visible := Subtype.ext (Prod.ext (congrArg (fun point => point.values j) (box.sideAt sub visible))
    (((box.side.value sub visible).over j).trans (indexKan.cchmFilling.onSide (indexBox J K f box) allowed sub visible).symm))
  lower sub visible := congrArg (fun point => point.values j) (box.lower sub visible)

private theorem branchBox_pull {e : Nat} (sub : CubeSub d e) (j : J) :
    (branchBox J K f indexKan box allowed j).pull sub =
      branchBox J K f indexKan (box.pull sub) (Cofibrations.original.pull allowed sub) j :=
  Box.ext_components (Subtype.ext (Prod.ext rfl
    ((indexKan.cchmFilling.natural (indexBox J K f box) allowed sub).trans
      (indexKan.cchmFilling.fill_equal (indexBox_pull J K f box sub)
        (Cofibrations.original.pull allowed sub) (Cofibrations.original.pull allowed sub))))) rfl rfl fun _ _ _ => rfl

private def composePoint : (space J K X).At d :=
  ⟨indexKan.compose (indexBox J K f box) allowed,
    fun j => matchingKan.compose (branchBox J K f indexKan box allowed j) allowed,
    box.upper.parameter, fun j =>
      (congrArg (fun point => point.val.2) (matchingKan.atUpper (branchBox J K f indexKan box allowed j) allowed)).trans
        (indexKan.cchmFilling.upper (indexBox J K f box) allowed)⟩

/-- Matching fibrations act on arbitrary shared-index tuples by choosing
    one whole index fill and using that same fill at every position. -/
def moveKan : Kan Cofibrations.original (move J K f) where
  compose box allowed := composePoint J K f indexKan matchingKan box allowed
  atUpper box allowed := Point.ext J K (indexKan.atUpper (indexBox J K f box) allowed)
    (funext fun j => congrArg (fun point => point.val.1) (matchingKan.atUpper (branchBox J K f indexKan box allowed j) allowed)) rfl
  natural box allowed sub := Point.ext J K
    ((indexKan.natural (indexBox J K f box) allowed sub).trans (indexKan.compose_equal (indexBox_pull J K f box sub) _ _))
    (funext fun j => (matchingKan.natural (branchBox J K f indexKan box allowed j) allowed sub).trans
      (matchingKan.compose_equal (branchBox_pull J K f indexKan box allowed sub j) _ _))
    (Box.end_restrict (context := K) box.parameter.parameter sub true)
  full box allowed visible := Point.ext J K (indexKan.full (indexBox J K f box) allowed visible)
    (funext fun j => matchingKan.full (branchBox J K f indexKan box allowed j) allowed visible) (by
      have same : (box.side.value CubeSub.identity visible).parameter = K.restrict box.parameter.parameter CubeSub.identity.lift :=
        congrArg Point.parameter (box.sideAt CubeSub.identity visible)
      rw [cube_lift_identity, K.identity] at same
      exact congrArg (fun point => K.restrict point (CubeSub.close true)) same.symm)

end Matching

end
end NatCubical.Glue.Sections.SignatureNativeSharedIndexCells
