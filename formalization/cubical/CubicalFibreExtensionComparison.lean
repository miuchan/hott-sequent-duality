import CubicalFibreContractions

namespace NatCubical.Glue.Sections.Data.FibreExtension

open NatCubical.Glue.Sections
open BoundSides (CubeSub)
open Contraction

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable (first next : FibreExtension (data := data) (cof := Cofibrations.original))
variable {base : data.Base.At d} {extent : Extent d}
variable (active : face.holds (data.baseOver.apply base))
variable (allowed : Cofibrations.original.allows extent)
variable (boundary : FibreBoundary (data := data) base extent)

/-- Both endpoint faces and the constant lift of the originally prescribed face. -/
abbrev comparisonExtent (extent : Extent d) : Extent (d+1) :=
  (endpoints d).union (extent.pull CubeSub.weaken)

private def endpointsDecidable (sub : CubeSub (d+1) e) : Decidable ((endpoints d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private theorem comparisonAllowed (allowed : Cofibrations.original.allows extent) :
    Cofibrations.original.allows (comparisonExtent extent) :=
  Cofibrations.original.union (endpointsAllowed d) (Cofibrations.original.pull allowed CubeSub.weaken)

private theorem activeWeaken (active : face.holds (data.baseOver.apply base)) :
    face.holds (data.baseOver.apply (data.Base.restrict base CubeSub.weaken)) :=
  data.baseOver.natural base CubeSub.weaken ▸ face.stable active CubeSub.weaken

private abbrev leftPoint : FibrePoint (data := data) base :=
  first.extend base extent active allowed boundary

private abbrev rightPoint : FibrePoint (data := data) base :=
  next.extend base extent active allowed boundary

private theorem compareOverlap_piece (sub : CubeSub (d+1) e)
    (edge : (endpoints d).holds sub) (visible : (extent.pull CubeSub.weaken).holds sub) :
    (endpointBoundary (leftPoint first active allowed boundary) (rightPoint next active allowed boundary)).piece.value sub edge =
      (boundary.pull CubeSub.weaken).piece.value sub visible := by
  rcases edge with zero | one
  · exact (endpointBoundary_piece _ _ false sub zero (.inl zero)).trans
      (first.pieceBoundary base extent active allowed boundary (exteriorMap sub) visible)
  · exact (endpointBoundary_piece _ _ true sub one (.inr one)).trans
      (next.pieceBoundary base extent active allowed boundary (exteriorMap sub) visible)

private theorem compareOverlap_path (sub : CubeSub (d+1) e)
    (edge : (endpoints d).holds sub) (visible : (extent.pull CubeSub.weaken).holds sub) :
    (endpointBoundary (leftPoint first active allowed boundary) (rightPoint next active allowed boundary)).path.value sub edge =
      (boundary.pull CubeSub.weaken).path.value sub visible := by
  rcases edge with zero | one
  · exact (endpointBoundary_path _ _ false sub zero (.inl zero)).trans
      (first.pathBoundary base extent active allowed boundary (exteriorMap sub) visible)
  · exact (endpointBoundary_path _ _ true sub one (.inr one)).trans
      (next.pathBoundary base extent active allowed boundary (exteriorMap sub) visible)

def comparisonBoundary :
    FibreBoundary (data := data) (data.Base.restrict base CubeSub.weaken) (comparisonExtent extent) :=
  letI {e} (sub : CubeSub (d+1) e) := endpointsDecidable sub
  (endpointBoundary (leftPoint first active allowed boundary) (rightPoint next active allowed boundary)).union
    (boundary.pull CubeSub.weaken)
    (compareOverlap_piece first next active allowed boundary)
    (compareOverlap_path first next active allowed boundary)

/-- A line in the actual fibre over the constant base value. At each
    endpoint it is the corresponding choice on the very same input. -/
def compareSelections : FibrePoint (data := data) (data.Base.restrict base CubeSub.weaken) :=
  first.extend _ (comparisonExtent extent) (activeWeaken active) (comparisonAllowed allowed)
    (comparisonBoundary first next active allowed boundary)

theorem compareSelections_endpoint (side : Bool) :
    HEq ((first.compareSelections next active allowed boundary).pull (CubeSub.close side))
      (selected (first.extend base extent active allowed boundary) (next.extend base extent active allowed boundary) side) := by
  let given := comparisonBoundary first next active allowed boundary
  let left := leftPoint first active allowed boundary
  let right := rightPoint next active allowed boundary
  let closed : CubeSub (d+1) d := CubeSub.close side
  let visible := endpoints_close d side
  letI {e} (sub : CubeSub (d+1) e) := endpointsDecidable sub
  apply FibrePoint.heq_fields (restrict_weaken_close data.Base base side)
  · refine (first.pieceBoundary _ _ (activeWeaken active) (comparisonAllowed allowed) given closed (.inl visible)).trans ?_
    refine (Partial.union_left (endpointBoundary left right).piece (boundary.pull CubeSub.weaken).piece
      (compareOverlap_piece first next active allowed boundary) closed visible).trans ?_
    exact (endpointBoundary_piece left right side closed (Extent.newest_close_active d side) visible).trans
      ((congrArg (data.Part.restrict (selected left right side).piece) (weaken_close d side)).trans
        (data.Part.identity _))
  · refine (first.pathBoundary _ _ (activeWeaken active) (comparisonAllowed allowed) given closed (.inl visible)).trans ?_
    refine (Wall.union_left (endpointBoundary left right).path (boundary.pull CubeSub.weaken).path
      (compareOverlap_path first next active allowed boundary) closed visible).trans ?_
    exact (endpointBoundary_path left right side closed (Extent.newest_close_active d side) visible).trans
      ((congrArg (fun sub => data.Base.restrict (selected left right side).path sub.lift) (weaken_close d side)).trans
        ((congrArg (data.Base.restrict (selected left right side).path) (cube_lift_identity _)).trans (data.Base.identity _)))

theorem compareSelections_piece_onGiven (sub : CubeSub (d+1) e)
    (visible : (extent.pull CubeSub.weaken).holds sub) :
    data.Part.restrict (first.compareSelections next active allowed boundary).piece sub =
      boundary.piece.value (exteriorMap sub) visible := by
  let given := comparisonBoundary first next active allowed boundary
  letI {f} (atSub : CubeSub (d+1) f) := endpointsDecidable atSub
  refine (first.pieceBoundary _ _ (activeWeaken active) (comparisonAllowed allowed) given sub (.inr visible)).trans ?_
  exact Partial.union_right _ _ (compareOverlap_piece first next active allowed boundary) sub visible

theorem compareSelections_path_onGiven (sub : CubeSub (d+1) e)
    (visible : (extent.pull CubeSub.weaken).holds sub) :
    data.Base.restrict (first.compareSelections next active allowed boundary).path sub.lift =
      boundary.path.value (exteriorMap sub) visible := by
  let given := comparisonBoundary first next active allowed boundary
  letI {f} (atSub : CubeSub (d+1) f) := endpointsDecidable atSub
  refine (first.pathBoundary _ _ (activeWeaken active) (comparisonAllowed allowed) given sub (.inr visible)).trans ?_
  exact Wall.union_right _ _ (compareOverlap_path first next active allowed boundary) sub visible

private theorem comparisonExtent_pull (extent : Extent d) (sub : CubeSub d e) :
    (comparisonExtent extent).pull sub.lift = comparisonExtent (extent.pull sub) := by
  apply Extent.ext_holds
  intro f last
  change
    ((endpoints d).holds (sub.lift.thenDo last) ∨ extent.holds (CubeSub.weaken.thenDo (sub.lift.thenDo last))) ↔
      ((endpoints e).holds last ∨ extent.holds (sub.thenDo (CubeSub.weaken.thenDo last)))
  have endpoints := congrArg (fun domain : Extent (e+1) => domain.holds last) (endpoints_pull sub)
  change (Contraction.endpoints d).holds (sub.lift.thenDo last) = (Contraction.endpoints e).holds last at endpoints
  rw [endpoints, ← cube_compose, weaken_lift, cube_compose]

private def coordinates {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent) (sub : CubeSub d e) (visible : extent.holds sub) :
    data.Part.At e × data.Base.At (e+1) :=
  (boundary.piece.value sub visible, boundary.path.value sub visible)

private theorem coordinates_heq {a b : data.Base.At d} {p q : Extent d}
    {left : FibreBoundary (data := data) a p} {right : FibreBoundary (data := data) b q}
    (bases : a = b) (extents : p = q) (same : HEq left right)
    (sub : CubeSub d e) (before : p.holds sub) (after : q.holds sub) :
    coordinates left sub before = coordinates right sub after := by
  subst b q
  cases same
  rfl

private theorem comparisonBoundary_edge (sub : CubeSub (d+1) e) (edge : (endpoints d).holds sub) :
    coordinates (comparisonBoundary first next active allowed boundary) sub (.inl edge) =
      coordinates (endpointBoundary (leftPoint first active allowed boundary)
        (rightPoint next active allowed boundary)) sub edge := by
  letI {f} (atSub : CubeSub (d+1) f) := endpointsDecidable atSub
  apply Prod.ext
  · exact Partial.union_left _ _ (compareOverlap_piece first next active allowed boundary) sub edge
  · exact Wall.union_left _ _ (compareOverlap_path first next active allowed boundary) sub edge

private theorem comparisonBoundary_given (sub : CubeSub (d+1) e)
    (visible : (extent.pull CubeSub.weaken).holds sub) :
    coordinates (comparisonBoundary first next active allowed boundary) sub (.inr visible) =
      coordinates (boundary.pull CubeSub.weaken) sub visible := by
  letI {f} (atSub : CubeSub (d+1) f) := endpointsDecidable atSub
  apply Prod.ext
  · exact Partial.union_right _ _ (compareOverlap_piece first next active allowed boundary) sub visible
  · exact Wall.union_right _ _ (compareOverlap_path first next active allowed boundary) sub visible

private theorem selected_natural (extension : FibreExtension (data := data) (cof := Cofibrations.original))
    (active : face.holds (data.baseOver.apply base)) (allowed : Cofibrations.original.allows extent)
    (boundary : FibreBoundary (data := data) base extent)
    (sub : CubeSub d e) (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    (extension.extend base extent active allowed boundary).pull sub =
      extension.extend _ _ after (Cofibrations.original.pull allowed sub) (boundary.pull sub) :=
  eq_of_heq (FibrePoint.heq_fields rfl
    (extension.pieceNatural _ _ active allowed boundary sub after)
    (extension.pathNatural _ _ active allowed boundary sub after))

theorem comparisonBoundary_pull (sub : CubeSub d e)
    (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    HEq ((comparisonBoundary first next active allowed boundary).pull sub.lift)
      (comparisonBoundary first next after (Cofibrations.original.pull allowed sub) (boundary.pull sub)) := by
  let newAllowed := Cofibrations.original.pull allowed sub
  let old := comparisonBoundary first next active allowed boundary
  let moved := comparisonBoundary first next after newAllowed (boundary.pull sub)
  let left := leftPoint first active allowed boundary
  let right := rightPoint next active allowed boundary
  have baseEq := restrict_weaken_lift data.Base base sub
  have edges : HEq ((endpointBoundary left right).pull sub.lift)
      (endpointBoundary (leftPoint first after newAllowed (boundary.pull sub))
        (rightPoint next after newAllowed (boundary.pull sub))) := by
    refine (endpointBoundary_pull left right sub).trans (heq_of_eq ?_)
    rw [selected_natural first active allowed boundary sub after,
      selected_natural next active allowed boundary sub after]
  have faceEq : (extent.pull CubeSub.weaken).pull sub.lift = (extent.pull sub).pull CubeSub.weaken := by
    rw [extent.pull_compose_extent, extent.pull_compose_extent, weaken_lift]
  have lifted : HEq ((boundary.pull CubeSub.weaken).pull sub.lift) ((boundary.pull sub).pull CubeSub.weaken) := by
    refine (FibreBoundary.pull_compose_heq boundary CubeSub.weaken sub.lift).trans ?_
    rw [weaken_lift]
    exact (FibreBoundary.pull_compose_heq boundary sub CubeSub.weaken).symm
  have coords {f : Nat} (last : CubeSub (e+1) f) (before : ((comparisonExtent extent).pull sub.lift).holds last)
      (afterFace : (comparisonExtent (extent.pull sub)).holds last) :
      coordinates (old.pull sub.lift) last before = coordinates moved last afterFace := by
    change coordinates old (sub.lift.thenDo last) before = _
    change (endpoints d).holds (sub.lift.thenDo last) ∨ (extent.pull CubeSub.weaken).holds (sub.lift.thenDo last) at before
    rcases before with edge | visible
    · have dest : (endpoints e).holds last :=
        (congrArg (fun domain : Extent (e+1) => domain.holds last) (endpoints_pull sub)) ▸ edge
      exact (comparisonBoundary_edge first next active allowed boundary _ edge).trans
        ((coordinates_heq baseEq (endpoints_pull sub) edges last edge dest).trans
          (comparisonBoundary_edge first next after newAllowed (boundary.pull sub) last dest).symm)
    · have dest : ((extent.pull sub).pull CubeSub.weaken).holds last :=
        (congrArg (fun domain : Extent (e+1) => domain.holds last) faceEq) ▸ visible
      exact (comparisonBoundary_given first next active allowed boundary _ visible).trans
        ((coordinates_heq baseEq faceEq lifted last visible dest).trans
          (comparisonBoundary_given first next after newAllowed (boundary.pull sub) last dest).symm)
  exact FibreBoundary.heq_fields baseEq (comparisonExtent_pull extent sub)
    (fun last before afterFace => congrArg Prod.fst (coords last before afterFace))
    (fun last before afterFace => congrArg Prod.snd (coords last before afterFace))

theorem compareSelections_natural (sub : CubeSub d e)
    (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    HEq ((first.compareSelections next active allowed boundary).pull sub.lift)
      (first.compareSelections next after (Cofibrations.original.pull allowed sub) (boundary.pull sub)) := by
  let old := comparisonBoundary first next active allowed boundary
  have bases := restrict_weaken_lift data.Base base sub
  have sourceExposed := (congrArg data.baseOver.apply bases).symm ▸ activeWeaken after
  have extents := comparisonExtent_pull extent sub
  have inputs := comparisonBoundary_pull first next active allowed boundary sub after
  apply FibrePoint.heq_fields bases
  · exact (first.pieceNatural _ _ (activeWeaken active) (comparisonAllowed allowed) old sub.lift sourceExposed).trans
      (first.piece_congr bases extents inputs sourceExposed (activeWeaken after) _
        (comparisonAllowed (Cofibrations.original.pull allowed sub)))
  · exact (first.pathNatural _ _ (activeWeaken active) (comparisonAllowed allowed) old sub.lift sourceExposed).trans
      (first.path_congr bases extents inputs sourceExposed (activeWeaken after) _
        (comparisonAllowed (Cofibrations.original.pull allowed sub)))

end NatCubical.Glue.Sections.Data.FibreExtension
