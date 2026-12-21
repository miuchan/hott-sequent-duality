import SyntacticCwFHammockDistinguishedCharts
import SyntacticCwFHammockIdentityBoundaryRealization

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.InvertibleSquare
  (bottom)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialFiniteUnion
open IdentitySubsets (Layout Fits Padding fits_iff positionLayout positionLayout_signs fits_positions
  UnitAt unitAt_map unitAt_ofHasUnit)
open FixedShapes (wordSigns wordSigns_length)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- The face of a signed chart on which the specified tail columns are
    literal identities. The distinguished first column is never tested. -/
def paddedFace (mask : Layout) (signs : List Direction) : Subobject (chart M X Y signs) where
  holds point := Fits mask point.val.2
  restrict shape point inside := by
    obtain ⟨small, witness⟩ := fits_iff.mp inside
    exact fits_iff.mpr ⟨_, witness.map _ (Column.restrictFunctor M shape)
      (fun _ weak => Column.restrict_marked shape weak)⟩

private def padIntoFace (mask : Layout) {signs : List Direction} (same : mask.signs = signs) :
    Simplicial.Map (chart M X Y mask.retained) (paddedFace M X Y mask signs).domain :=
  ⟨fun point => ⟨((pad M X Y mask).thenMap (renameChart M X Y same)).apply point,
    fits_iff.mpr ⟨point.val.2, padWord_reads M X Y point⟩⟩,
    fun shape point => Subtype.ext (((pad M X Y mask).thenMap (renameChart M X Y same)).natural shape point)⟩

private theorem padIntoFace_injective (mask : Layout) {signs : List Direction} (same : mask.signs = signs)
    (n : Nat) : Function.Injective ((padIntoFace M X Y mask same).apply (n := n)) := by
  rintro ⟨⟨first, left⟩, leftSigns⟩ ⟨⟨next, right⟩, rightSigns⟩ equal
  have heads : first = next := congrArg (fun x : (paddedFace M X Y mask signs).domain.grade n => x.val.val.1) equal
  subst next
  have tails := eq_of_heq (Sigma.mk.inj (congrArg (fun x => x.val.val) equal)).2
  let a : (chart M X Y mask.retained).grade n := ⟨⟨first, left⟩, leftSigns⟩
  let b : (chart M X Y mask.retained).grade n := ⟨⟨first, right⟩, rightSigns⟩
  change ((pad M X Y mask).apply a).val.2 = ((pad M X Y mask).apply b).val.2 at tails
  have padded := padWord_reads M X Y b
  have moved : Padding mask right ((pad M X Y mask).apply a).val.2 := tails.symm ▸ padded
  exact Subtype.ext (congrArg (Sigma.mk first) ((padWord_reads M X Y a).unique_small moved))

private theorem padIntoFace_surjective (mask : Layout) {signs : List Direction} (same : mask.signs = signs)
    (n : Nat) : Function.Surjective ((padIntoFace M X Y mask same).apply (n := n)) := by
  intro point
  obtain ⟨small, witness⟩ := fits_iff.mp point.property
  let prior : (chart M X Y mask.retained).grade n := ⟨⟨point.val.val.1, small⟩, witness.retained_signs⟩
  exact ⟨prior, Subtype.ext (Subtype.ext (congrArg (Sigma.mk point.val.val.1)
    ((padWord_reads M X Y prior).unique_whole witness)))⟩

private def padIntoFaceInverse (mask : Layout) {signs : List Direction} (same : mask.signs = signs) :
    Inverse (E := Simplicial.category) (padIntoFace M X Y mask same) := by
  let enter := padIntoFace M X Y mask same
  let leave {n} (point : (paddedFace M X Y mask signs).domain.grade n) :=
    Classical.choose (padIntoFace_surjective M X Y mask same n point)
  have reads {n} (point : (paddedFace M X Y mask signs).domain.grade n) : enter.apply (leave point) = point :=
    Classical.choose_spec (padIntoFace_surjective M X Y mask same n point)
  let back : Simplicial.Map (paddedFace M X Y mask signs).domain (chart M X Y mask.retained) :=
    ⟨leave, fun shape point => padIntoFace_injective M X Y mask same _
      ((reads _).trans (((enter.natural shape (leave point)).trans (congrArg _ (reads point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext fun x => padIntoFace_injective M X Y mask same _ (reads (enter.apply x)),
    Simplicial.Map.ext reads⟩

private def preimage {A B : Simplicial.{u}} (f : Simplicial.Map A B) (face : Subobject B) : Subobject A :=
  ⟨fun point => face.holds (f.apply point), fun shape point inside =>
    (f.natural shape point).symm ▸ face.restrict shape (f.apply point) inside⟩

private theorem sourceFace_iff (mask : Layout) {signs : List Direction} (same : mask.signs = signs) {n : Nat}
    (point : (chart M X Y (Layout.backwardSlots signs).retained).grade n) :
    (preimage (fillBackward M X Y signs) (paddedFace M X Y mask signs)).holds point ↔
      (paddedFace M X Y mask.forwardPart (Layout.backwardSlots signs).retained).holds point := by
  cases same
  change Fits mask ((fillBackward M X Y mask.signs).apply point).val.2 ↔ Fits mask.forwardPart point.val.2
  let entered := fillBackward_reads M X Y mask.signs point
  constructor
  · intro fits
    obtain ⟨_, faceRead⟩ := fits_iff.mp fits
    obtain ⟨_, _, original⟩ := Padding.backwardSlots_pullFace mask entered faceRead
    exact fits_iff.mpr ⟨_, original⟩
  · intro fits
    obtain ⟨small, original⟩ := fits_iff.mp fits
    obtain ⟨retained, retainedRead⟩ := Padding.exists_whole (Layout.backwardSlots mask.retained)
      (original.retained_signs.trans (Layout.forwardPart_retained mask))
    obtain ⟨whole, faceRead⟩ := Padding.exists_whole mask
      (retainedRead.original_signs.trans (Layout.backwardSlots_signs mask.retained))
    have reads := (Padding.backwardSlots_square mask retainedRead faceRead original).unique_whole entered
    exact fits_iff.mpr ⟨retained, reads ▸ faceRead⟩

private theorem conjugation (mask : Layout) {signs : List Direction} (same : mask.signs = signs) :
    (padIntoFace M X Y mask.forwardPart ((Layout.forwardPart_signs mask).trans
      (congrArg (fun word => (Layout.backwardSlots word).retained) same))).thenMap
      (restrictMap (fillBackward M X Y signs) (fun point inside => (sourceFace_iff M X Y mask same point).mpr inside)) =
    ((renameChart M X Y (Layout.forwardPart_retained mask)).thenMap (fillBackward M X Y mask.retained)).thenMap
      (padIntoFace M X Y mask same) := by
  cases same
  apply Simplicial.Map.ext
  intro n point
  apply Subtype.ext
  exact (congrArg (fun f => (f : Simplicial.Map (chart M X Y mask.forwardPart.retained)
    (chart M X Y mask.signs)).apply (n := n) point) (fillBackward_natural_on_faces M X Y mask)).symm

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- The exact comparison restricted to a face is inversion of the
    same backward-insertion comparison at the retained sign word. -/
def faceComparisonInverse (mask : Layout) {signs : List Direction} (same : mask.signs = signs)
    (retained : Inverse (eval.functor.map (fillBackward M X Y mask.retained))) :
    Inverse (eval.functor.map
      (restrictMap (fillBackward M X Y signs)
        (A := preimage (fillBackward M X Y signs) (paddedFace M X Y mask signs))
        (B := paddedFace M X Y mask signs) (fun _ inside => inside))) := by
  let f := fillBackward M X Y signs
  let sourceEq := (Layout.forwardPart_signs mask).trans (congrArg (fun word => (Layout.backwardSlots word).retained) same)
  let sourcePad := padIntoFace M X Y mask.forwardPart sourceEq
  let targetPad := padIntoFace M X Y mask same
  let before := padIntoFaceInverse M X Y mask.forwardPart sourceEq
  let after := padIntoFaceInverse M X Y mask same
  let markedFace := restrictMap f
    (A := paddedFace M X Y mask.forwardPart (Layout.backwardSlots signs).retained)
    (B := paddedFace M X Y mask signs)
    (fun point inside => (sourceFace_iff M X Y mask same point).mpr inside)
  let sourceInv := eval.strictInverse sourcePad before.inv before.forward_inv before.inv_forward
  let targetInv := eval.strictInverse targetPad after.inv after.forward_inv after.inv_forward
  let rename := renameChart M X Y (Layout.forwardPart_retained mask)
  let renameInv := eval.strictInverse rename (renameChart M X Y (Layout.forwardPart_retained mask).symm) rfl rfl
  have square : T.thenDo (eval.functor.map (rename.thenMap (fillBackward M X Y mask.retained)))
      (eval.functor.map targetPad) = T.thenDo (eval.functor.map sourcePad) (eval.functor.map markedFace) :=
    (eval.functor.map_comp _ _).symm.trans ((congrArg eval.functor.map (conjugation M X Y mask same).symm).trans
      (eval.functor.map_comp _ _))
  let restricted := bottom square sourceInv targetInv (eval.composed renameInv retained)
  exact restrictInverseOfIff eval f (fun point inside => (sourceFace_iff M X Y mask same point).mpr inside)
    (fun _ inside => inside) (fun point => (sourceFace_iff M X Y mask same point).symm) (fun _ => Iff.rfl) restricted


def positionalFace (signs : List Direction) (positions : List (Fin signs.length)) :
    Subobject (chart M X Y signs) where
  holds point := ∀ j ∈ positions, UnitAt j.val point.val.2
  restrict shape point inside := fun j found =>
    unitAt_map _ (Column.restrictFunctor M shape) (fun _ weak => Column.restrict_marked shape weak)
      point.val.2 (inside j found)

def unitBoundary (signs : List Direction) : Subobject (chart M X Y signs) where
  holds point := point.val.2.HasUnit
  restrict shape point inside :=
    (unitAt_ofHasUnit _).mpr (by
      obtain ⟨index, unit⟩ := (unitAt_ofHasUnit point.val.2).mp inside
      have length := Word.length_map _ (Column.restrictFunctor M shape)
        (fun _ weak => Column.restrict_marked shape weak) point.val.2
      exact ⟨Fin.cast length.symm index, unitAt_map _ (Column.restrictFunctor M shape)
        (fun _ weak => Column.restrict_marked shape weak) point.val.2 unit⟩)

private theorem chartLength {signs : List Direction} {n : Nat} (point : (chart M X Y signs).grade n) :
    point.val.2.length = signs.length :=
  (wordSigns_length point.val.2).symm.trans (congrArg List.length point.property)

private theorem positionFace_iff (signs : List Direction) (positions : List (Fin signs.length)) {n : Nat}
    (point : (chart M X Y signs).grade n) :
    (positionalFace M X Y signs positions).holds point ↔ (paddedFace M X Y (positionLayout positions signs) signs).holds point :=
  (fits_positions positions point.val.2 (chartLength M X Y point)).symm.trans
    (iff_of_eq (congrArg (fun mask => Fits mask point.val.2) (congrArg (positionLayout positions) point.property)))

private theorem intersection_positions (signs : List Direction) (positions : List (Fin signs.length))
    {n : Nat} (point : (chart M X Y signs).grade n) :
    (finiteIntersection (fun j => positionalFace M X Y signs [j]) positions).holds point ↔
      (positionalFace M X Y signs positions).holds point := by
  rw [finiteIntersection_iff]
  exact ⟨fun all j found => all j found j List.mem_cons_self,
    fun all j found i only => (List.mem_singleton.mp only).symm ▸ all j found⟩

private theorem union_positions (signs : List Direction) {n : Nat} (point : (chart M X Y signs).grade n) :
    (finiteUnion (fun j => positionalFace M X Y signs [j]) (List.finRange signs.length)).holds point ↔
      (unitBoundary M X Y signs).holds point := by
  rw [finiteUnion_iff]
  constructor
  · rintro ⟨i, _, inside⟩
    exact (unitAt_ofHasUnit point.val.2).mpr ⟨Fin.cast (chartLength M X Y point).symm i, inside i List.mem_cons_self⟩
  · intro has
    obtain ⟨i, inside⟩ := (unitAt_ofHasUnit point.val.2).mp has
    let j := Fin.cast (chartLength M X Y point) i
    exact ⟨j, List.mem_finRange j, fun k only => (List.mem_singleton.mp only).symm ▸ inside⟩

private theorem preimage_intersection {A B : Simplicial.{u}} {I : Type} (f : Simplicial.Map A B)
    (F : I → Subobject B) (indices : List I) {n : Nat} (x : A.grade n) :
    (finiteIntersection (fun i => preimage f (F i)) indices).holds x ↔
      (preimage f (finiteIntersection F indices)).holds x :=
  (finiteIntersection_iff _ _ x).trans (finiteIntersection_iff F indices (f.apply x)).symm

private theorem preimage_union {A B : Simplicial.{u}} {I : Type} (f : Simplicial.Map A B)
    (F : I → Subobject B) (indices : List I) {n : Nat} (x : A.grade n) :
    (finiteUnion (fun i => preimage f (F i)) indices).holds x ↔
      (preimage f (finiteUnion F indices)).holds x :=
  (finiteUnion_iff _ _ x).trans (finiteUnion_iff F indices (f.apply x)).symm

/-- For the transformed diagrams the entire boundary comparison is
    derived from the original comparisons on shorter words. Each
    intersection keeps all the corresponding literal unit columns. -/
def boundaryComparisonInverse (signs : List Direction)
    (smaller : ∀ positions : List (Fin signs.length), positions ≠ [] →
      Inverse (eval.functor.map (fillBackward M X Y (positionLayout positions signs).retained))) :
    Inverse (eval.functor.map (restrictMap (fillBackward M X Y signs)
      (A := preimage (fillBackward M X Y signs) (unitBoundary M X Y signs))
      (B := unitBoundary M X Y signs) (fun _ inside => inside))) := by
  let f := fillBackward M X Y signs
  let target := fun j : Fin signs.length => positionalFace M X Y signs [j]
  let keeps : ∀ j, Preserves f (preimage f (target j)) (target j) := fun _ {_} _ inside => inside
  let every := List.finRange signs.length
  have intersections (positions : List (Fin signs.length)) (positive : positions ≠ []) :
      Inverse (eval.functor.map (restrictMap f (keepsFiniteIntersection f keeps positions))) := by
    let mask := positionLayout positions signs
    let same := positionLayout_signs positions signs
    let complex := faceComparisonInverse M X Y eval mask same (smaller positions positive)
    have fixed {n} (point : (chart M X Y signs).grade n) :
        (paddedFace M X Y mask signs).holds point ↔ (finiteIntersection target positions).holds point :=
      ((intersection_positions M X Y signs positions point).trans (positionFace_iff M X Y signs positions point)).symm
    exact restrictInverseOfIff eval f (fun _ inside => inside) (keepsFiniteIntersection f keeps positions)
      (fun point => (fixed (f.apply point)).trans (preimage_intersection f target positions point).symm)
      fixed complex
  let unionInv := finiteUnionInverse eval f keeps every (fun positions positive _ => intersections positions positive)
  exact restrictInverseOfIff eval f (keepsFiniteUnion f keeps every) (fun _ inside => inside)
    (fun point => (preimage_union f target every point).trans (union_positions M X Y signs (f.apply point)))
    (union_positions M X Y signs) unionInv

private theorem backwardColumn_unit {D : SortCategory.{u,u}} {V : Marking D} (signs : List Direction) :
    ∀ {A B : D.Obj} {small whole : Word V A B},
      .backward ∈ signs → Padding (Layout.backwardSlots signs) small whole → whole.HasUnit := by
  induction signs with
  | nil => simp
  | cons first rest earlier =>
    intro _ _ _ _ belongs witness
    cases first with
    | forward =>
      change Padding ((.forward, false) :: Layout.backwardSlots rest) _ _ at witness
      cases witness with
      | keep _ _ witness =>
        exact Or.inr (earlier ((List.mem_cons.mp belongs).resolve_left (by decide)) witness)
    | backward =>
      change Padding ((.backward, true) :: Layout.backwardSlots rest) _ _ at witness
      cases witness with
      | unit =>
        exact Or.inl ⟨rfl, HEq.rfl⟩

/-- If a sign chart contains a backward position, the source diagram
    lies wholly in its attaching boundary. The actual boundary inclusion
    in the target is therefore inverted by the proper-diagram comparison. -/
def boundaryInclusionInverse (signs : List Direction) (hasBackward : .backward ∈ signs)
    (charts : ∀ word, Inverse (eval.functor.map (fillBackward M X Y word))) :
    Inverse (eval.functor.map (unitBoundary M X Y signs).include_) := by
  let f := fillBackward M X Y signs
  let domain := preimage f (unitBoundary M X Y signs)
  let enter : Simplicial.Map _ domain.domain :=
    ⟨fun point => ⟨point, backwardColumn_unit signs hasBackward (fillBackward_reads M X Y signs point)⟩,
      fun _ _ => rfl⟩
  let entered := eval.strictInverse enter domain.include_ rfl rfl
  let restricted : Simplicial.Map domain.domain (unitBoundary M X Y signs).domain := restrictMap f (fun _ inside => inside)
  let restrictedInv := boundaryComparisonInverse M X Y eval signs (fun positions _ =>
    charts (positionLayout positions signs).retained)
  let incl := (unitBoundary M X Y signs).include_
  have commutes : (enter.thenMap restricted).thenMap incl = f := rfl
  have square : T.thenDo (eval.functor.map f) (T.id _) =
      T.thenDo (eval.functor.map (enter.thenMap restricted)) (eval.functor.map incl) :=
    (T.then_id _).trans ((congrArg eval.functor.map commutes.symm).trans (eval.functor.map_comp _ _))
  exact bottom square (eval.composed entered restrictedInv) ⟨T.id _, T.id_then _, T.id_then _⟩ (charts signs)

end
end SyntacticCwF.Hammock.DistinguishedColumn
