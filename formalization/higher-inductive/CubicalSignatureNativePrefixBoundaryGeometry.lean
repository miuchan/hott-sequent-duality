import CubicalSignatureNativePrefixRuleCompilation

namespace NatCubical.Glue.Sections.SignatureNativePrefixBoundarySystems

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals)
open SignatureNativePrefixRuleCompilation (arity guardShape guard_path_active)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {input : Shape P} (parameter : Morphism input (external P K)) (result : Morphism input (indices P))

abbrev Face := CofibrantParameterFace Cofibrations.original K

abbrev active (face : Face (K := K)) (X : C.Obj) {d : Nat} (point : (input.space X).At d) : Prop :=
  face.Holds ((parameter.map X).apply point)

/-- A checked piece of the boundary uses the original arity on its face
    and takes values in the declared result fibre. -/
structure Piece (face : Face (K := K)) where
  value : Morphism (guardShape input parameter face) (totals P)
  over : ∀ X, (value.map X).thenMap (carrier.obj X).projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (result.map X)

namespace Piece

variable {parameter result} {face : Face (K := K)} (piece : Piece parameter result face)

abbrev read (X : C.Obj) {d : Nat} (point : (input.space X).At d) (isActive : active parameter face X point) :=
  (piece.value.map X).apply ⟨point, isActive⟩

theorem atResult (X : C.Obj) {d : Nat} (point : (input.space X).At d) (isActive : active parameter face X point) :
    (carrier.obj X).projection.value.apply (piece.read X point isActive) = (result.map X).apply point :=
  congrArg (fun map => map.apply ⟨point, isActive⟩) (piece.over X)

end Piece

variable {parameter result} {first next : Face (K := K)}
  (left : Piece parameter result first) (right : Piece parameter result next)

/-- Intersection equations on the actual face arguments, at every cube probe. -/
def Agree : Prop :=
  ∀ X {d : Nat} (point : (input.space X).At d) (l : active parameter first X point) (r : active parameter next X point),
    left.read X point l = right.read X point r

private def combinedValue (X : C.Obj) {d : Nat}
    (point : ((guardShape input parameter (first.union next)).space X).At d) :
    ((totals P).space X).At d := by
  letI : Decidable (active parameter first X point.val) :=
    first.test ((parameter.map X).apply point.val) CubeSub.identity
  exact if onLeft : active parameter first X point.val then left.read X point.val onLeft
    else right.read X point.val (point.property.resolve_left onLeft)

private theorem value_left (X : C.Obj) {d : Nat}
    (point : ((guardShape input parameter (first.union next)).space X).At d)
    (onLeft : active parameter first X point.val) :
    combinedValue left right X point = left.read X point.val onLeft :=
  dite_eq_left onLeft

variable (agree : Agree left right)

include agree in
private theorem value_right (X : C.Obj) {d : Nat}
    (point : ((guardShape input parameter (first.union next)).space X).At d)
    (onRight : active parameter next X point.val) :
    combinedValue left right X point = right.read X point.val onRight := by
  unfold combinedValue
  split
  next onLeft => exact agree X point.val onLeft onRight
  next => rfl

/-- Glue compatible pieces as an evaluated map on the actual union of
    the faces. Model maps and entire mapping-path motions respect the union. -/
def merge : Piece parameter result (first.union next) where
  value := {
    map X := ⟨combinedValue left right X, fun point sub => by
      rcases point.property with onLeft | onRight
      · let witness : ((guardShape input parameter first).space X).At _ := ⟨point.val, onLeft⟩
        let after := ((guardShape input parameter first).space X).restrict witness sub
        exact (congrArg (fun value => ((totals P).space X).restrict value sub) (value_left left right X point onLeft)).trans
          (((left.value.map X).natural witness sub).trans
            (value_left left right X (((guardShape input parameter (first.union next)).space X).restrict point sub)
              after.property).symm)
      · let witness : ((guardShape input parameter next).space X).At _ := ⟨point.val, onRight⟩
        let after := ((guardShape input parameter next).space X).restrict witness sub
        exact (congrArg (fun value => ((totals P).space X).restrict value sub) (value_right left right agree X point onRight)).trans
          (((right.value.map X).natural witness sub).trans
            (value_right left right agree X (((guardShape input parameter (first.union next)).space X).restrict point sub)
              after.property).symm)⟩
    natural {X Y} f := by
      apply Map.equal_of_apply_eq
      intro d point
      rcases point.property with onLeft | onRight
      · let witness : ((guardShape input parameter first).space X).At d := ⟨point.val, onLeft⟩
        let after := ((guardShape input parameter first).change f).apply witness
        exact (congrArg ((totals P).change f).apply (value_left left right X point onLeft)).trans
          ((congrArg (fun map => map.apply witness) (left.value.natural f)).trans
            (value_left left right Y (((guardShape input parameter (first.union next)).change f).apply point) after.property).symm)
      · let witness : ((guardShape input parameter next).space X).At d := ⟨point.val, onRight⟩
        let after := ((guardShape input parameter next).change f).apply witness
        exact (congrArg ((totals P).change f).apply (value_right left right agree X point onRight)).trans
          ((congrArg (fun map => map.apply witness) (right.value.natural f)).trans
            (value_right left right agree Y (((guardShape input parameter (first.union next)).change f).apply point) after.property).symm)
    preserves {X Y} f := by
      apply Map.equal_of_apply_eq
      intro d point
      rcases point.property with onLeft | onRight
      · let witness : ((guardShape input parameter first).space (P f).apex).At d := ⟨point.val, onLeft⟩
        exact (congrArg ((totals P).motion f).apply (value_left left right (P f).apex point onLeft)).trans
          ((congrArg (fun map => map.apply witness) (left.value.preserves f)).trans
            (value_left left right Y (((guardShape input parameter (first.union next)).motion f).apply point)
              (guard_path_active input parameter first f witness)).symm)
      · let witness : ((guardShape input parameter next).space (P f).apex).At d := ⟨point.val, onRight⟩
        exact (congrArg ((totals P).motion f).apply (value_right left right agree (P f).apex point onRight)).trans
          ((congrArg (fun map => map.apply witness) (right.value.preserves f)).trans
            (value_right left right agree Y (((guardShape input parameter (first.union next)).motion f).apply point)
              (guard_path_active input parameter next f witness)).symm) }
  over X := by
    apply Map.equal_of_apply_eq
    intro d point
    rcases point.property with onLeft | onRight
    · exact (congrArg (carrier.obj X).projection.value.apply (value_left left right X point onLeft)).trans
        (left.atResult X point.val onLeft)
    · exact (congrArg (carrier.obj X).projection.value.apply (value_right left right agree X point onRight)).trans
        (right.atResult X point.val onRight)

theorem merge_left (X : C.Obj) {d : Nat} (point : (input.space X).At d) (onLeft : active parameter first X point) :
    (merge left right agree).read X point (Or.inl onLeft) = left.read X point onLeft :=
  value_left left right X ⟨point, Or.inl onLeft⟩ onLeft

theorem merge_right (X : C.Obj) {d : Nat} (point : (input.space X).At d) (onRight : active parameter next X point) :
    (merge left right agree).read X point (Or.inr onRight) = right.read X point onRight :=
  value_right left right agree X ⟨point, Or.inr onRight⟩ onRight

section Finite

variable (parameter result)

/-- The empty face is the boundary of a point constructor. -/
def empty (K : Context.{u}) : Face (K := K) where
  extent {d} _ := Extent.empty d
  pull _ sub := Extent.ext_holds fun next =>
    ⟨fun visible => (Extent.empty_elim (sub := sub.thenDo next) visible).elim,
      fun visible => (Extent.empty_elim visible).elim⟩
  allows {d} _ := Extent.empty_allowed d
  test _ _ := isFalse Extent.empty_elim

def emptyPiece : Piece parameter result (empty K) where
  value := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim,
      fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  over _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

structure Patch where
  face : Face (K := K)
  piece : Piece parameter result face

variable {parameter result}

def union : List (Patch parameter result) → Face (K := K)
  | [] => empty K
  | head :: tail => head.face.union (union tail)

abbrev Compatible (patches : List (Patch parameter result)) :=
  patches.Pairwise (fun first next => Agree first.piece next.piece)

theorem union_active (patches : List (Patch parameter result)) (X : C.Obj) {d : Nat} (point : (input.space X).At d) :
    active parameter (union patches) X point ↔ ∃ patch ∈ patches, active parameter patch.face X point := by
  induction patches with
  | nil => exact ⟨fun live => (Extent.empty_elim live).elim, fun ⟨_, found, _⟩ => (List.not_mem_nil found).elim⟩
  | cons head tail ih =>
    constructor
    · intro live
      rcases live with first | rest
      · exact ⟨head, List.mem_cons_self, first⟩
      · obtain ⟨patch, found, visible⟩ := ih.mp rest
        exact ⟨patch, List.mem_cons_of_mem head found, visible⟩
    · intro ⟨patch, found, visible⟩
      rcases List.mem_cons.mp found with rfl | inTail
      · exact Or.inl visible
      · exact Or.inr (ih.mpr ⟨patch, inTail, visible⟩)

theorem covered {patches : List (Patch parameter result)} {patch : Patch parameter result}
    (found : patch ∈ patches) (X : C.Obj) {d : Nat} (point : (input.space X).At d)
    (visible : active parameter patch.face X point) : active parameter (union patches) X point :=
  (union_active patches X point).mpr ⟨patch, found, visible⟩

/-- A compiled boundary includes its exact read on each of the original pieces. -/
structure Assembled (patches : List (Patch parameter result)) where
  piece : Piece parameter result (union patches)
  reads : ∀ (patch : Patch parameter result) (found : patch ∈ patches) (X : C.Obj) {d : Nat}
    (point : (input.space X).At d) (visible : active parameter patch.face X point),
    piece.read X point (covered found X point visible) = patch.piece.read X point visible

/-- Compile the checked intersection equations and individual face
    evaluations to one boundary. Only the actual finite patch list recurs. -/
def assemble : (patches : List (Patch parameter result)) → Compatible patches → Assembled patches
  | [], _ => ⟨emptyPiece parameter result, fun _ found => (List.not_mem_nil found).elim⟩
  | head :: tail, valid => by
    let clauses := List.pairwise_cons.mp valid
    let remaining := assemble tail clauses.2
    have meet : Agree head.piece remaining.piece := by
      intro X d point first rest
      obtain ⟨patch, found, visible⟩ := (union_active tail X point).mp rest
      exact (clauses.1 patch found X point first visible).trans (remaining.reads patch found X point visible).symm
    refine ⟨merge head.piece remaining.piece meet, ?_⟩
    intro patch found X d point visible
    rcases List.mem_cons.mp found with rfl | inTail
    · exact merge_left patch.piece remaining.piece meet X point visible
    · exact (merge_right head.piece remaining.piece meet X point (covered inTail X point visible)).trans
        (remaining.reads patch inTail X point visible)

/-- Values on the original patches determine the whole boundary value. -/
theorem unique {patches : List (Patch parameter result)} (first next : Assembled patches) :
    first.piece.value = next.piece.value := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨patch, found, visible⟩ := (union_active patches X point.val).mp point.property
  exact (first.reads patch found X point.val visible).trans (next.reads patch found X point.val visible).symm

end Finite

end
end NatCubical.Glue.Sections.SignatureNativePrefixBoundarySystems
