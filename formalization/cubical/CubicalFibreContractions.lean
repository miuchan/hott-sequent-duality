import CubicalGlueFibreBaseChange
import CubicalPresheafLineEquivalence
import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}

namespace FibrePoint

variable {base : data.Base.At d} (point : FibrePoint (data := data) base)

/-- The actual fibre, with its chosen member and whole path, restricts
    by restricting the member and lifting the substitution to the path. -/
def pull (sub : CubeSub d e) : FibrePoint (data := data) (data.Base.restrict base sub) where
  piece := data.Part.restrict point.piece sub
  path := data.Base.restrict point.path sub.lift
  pathAt := by
    rw [← data.baseOver.natural, point.pathAt, restrict_weaken_lift, data.baseOver.natural]
  lower := (Box.end_restrict point.path sub false).symm.trans
    (congrArg (fun value => data.Base.restrict value sub) point.lower)
  upper := (Box.end_restrict point.path sub true).symm.trans
    ((congrArg (fun value => data.Base.restrict value sub) point.upper).trans (data.forward.natural _ _))

theorem heq_fields {first next : data.Base.At d} {left : FibrePoint (data := data) first}
    {right : FibrePoint (data := data) next} (bases : first = next)
    (pieces : left.piece = right.piece) (paths : left.path = right.path) : HEq left right := by
  subst next
  cases left
  cases right
  cases pieces
  cases paths
  rfl

theorem piece_heq {first next : data.Base.At d} {left : FibrePoint (data := data) first}
    {right : FibrePoint (data := data) next} (bases : first = next) (same : HEq left right) :
    left.piece = right.piece := by
  subst next
  cases same
  rfl

end FibrePoint

def fibreDisplay (data : Data.{u,v} context face) : Displayed.{v,v} data.Base where
  fibre base := FibrePoint (data := data) base
  restrict value sub := value.pull sub
  identity point :=
    FibrePoint.heq_fields (data.Base.identity _) (data.Part.identity _)
      ((congrArg (data.Base.restrict point.path) (cube_lift_identity _)).trans (data.Base.identity _))
  compose point first next :=
    FibrePoint.heq_fields (data.Base.compose _ _ _) (data.Part.compose _ _ _)
      ((data.Base.compose _ _ _).trans (congrArg (data.Base.restrict point.path) (CubeSub.lift_compose first next)))
  congruent := by
    intro d e base point first next same
    exact FibrePoint.heq_fields (data.Base.congruent base same) (data.Part.congruent _ same)
      (data.Base.congruent _ same.lift)

namespace FibreExtension

variable (extension : FibreExtension (data := data) (cof := Cofibrations.original))
variable (base : data.Base.At d) (active : face.holds (data.baseOver.apply base))

def emptyBoundary : FibreBoundary (data := data) base (Extent.empty d) where
  piece :=
    { value := fun _ visible => (Extent.empty_elim visible).elim
      natural := fun _ _ visible _ => (Extent.empty_elim visible).elim
      congruent := fun _ visible _ => (Extent.empty_elim visible).elim }
  path :=
    { value := fun _ visible => (Extent.empty_elim visible).elim
      natural := fun _ _ visible _ => (Extent.empty_elim visible).elim
      congruent := fun _ visible _ => (Extent.empty_elim visible).elim }
  pathAt _ visible := (Extent.empty_elim visible).elim
  lower _ visible := (Extent.empty_elim visible).elim
  upper _ visible := (Extent.empty_elim visible).elim

def centre : FibrePoint (data := data) base :=
  extension.extend base (Extent.empty d) active (Extent.empty_allowed d) (emptyBoundary base)

theorem centre_natural (sub : CubeSub d e)
    (further : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    (extension.centre base active).pull sub =
      extension.centre (data.Base.restrict base sub) further := by
  have extents : (Extent.empty d).pull sub = Extent.empty e := Extent.formula_pull (.bottom : Dimension d) sub
  have boundary :
      HEq ((emptyBoundary (data := data) base).pull sub) (emptyBoundary (data := data) (data.Base.restrict base sub)) :=
    FibreBoundary.heq_fields rfl extents (fun _ _ after => (Extent.empty_elim after).elim)
      (fun _ _ after => (Extent.empty_elim after).elim)
  apply eq_of_heq
  apply FibrePoint.heq_fields rfl
  · exact (extension.pieceNatural base _ active (Extent.empty_allowed d) (emptyBoundary base) sub further).trans
      (extension.piece_congr rfl extents boundary further further _ (Extent.empty_allowed e))
  · exact (extension.pathNatural base _ active (Extent.empty_allowed d) (emptyBoundary base) sub further).trans
      (extension.path_congr rfl extents boundary further further _ (Extent.empty_allowed e))

namespace Contraction

variable {base} (point : FibrePoint (data := data) base)

def endpointPiece (side : Bool) : Partial data.Part (Extent.newest d side) where
  value sub _ := data.Part.restrict point.piece (exteriorMap sub)
  natural sub further _ _ := (data.Part.compose point.piece (exteriorMap sub) further).trans
    (congrArg (data.Part.restrict point.piece) (cube_compose CubeSub.weaken sub further))
  congruent same _ _ := data.Part.congruent point.piece (same.before CubeSub.weaken)

def atEndpoint (side : Bool) :
    FibreBoundary (data := data) (data.Base.restrict base CubeSub.weaken) (Extent.newest d side) where
  piece := endpointPiece point side
  path := Wall.atNewest point.path side
  pathAt sub shown := by
    change data.baseOver.apply (data.Base.restrict point.path (exteriorMap sub).lift) = _
    rw [← data.baseOver.natural, point.pathAt, restrict_weaken_lift, ← data.baseOver.natural base CubeSub.weaken,
      context.compose, context.compose, cube_compose]
  lower sub shown := by
    change data.Base.restrict (data.Base.restrict point.path (exteriorMap sub).lift) (CubeSub.close false) = _
    rw [← Box.end_restrict, point.lower]
    exact (data.Base.compose base CubeSub.weaken sub).symm
  upper sub shown := by
    change data.Base.restrict (data.Base.restrict point.path (exteriorMap sub).lift) (CubeSub.close true) =
      data.forward.apply (data.Part.restrict point.piece (exteriorMap sub))
    rw [← Box.end_restrict, point.upper]
    exact data.forward.natural _ _

abbrev endpoints (d : Nat) := (Extent.newest d false).union (Extent.newest d true)

theorem endpointsAllowed (d : Nat) : Cofibrations.original.allows (endpoints d) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

def endpointBoundary (left right : FibrePoint (data := data) base) :
    FibreBoundary (data := data) (data.Base.restrict base CubeSub.weaken) (endpoints d) :=
  letI {e} (sub : CubeSub (d+1) e) := Extent.newestDecidable false sub
  (atEndpoint left false).union (atEndpoint right true)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)
    (fun sub zero one => (Extent.newest_disjoint sub zero one).elim)

def selected (left right : FibrePoint (data := data) base) (side : Bool) : FibrePoint (data := data) base :=
  if side then right else left

theorem endpointBoundary_piece (left right : FibrePoint (data := data) base)
    (side : Bool) (sub : CubeSub (d+1) e) (visible : (Extent.newest d side).holds sub)
    (allowed : (endpoints d).holds sub) :
    (endpointBoundary left right).piece.value sub allowed =
      data.Part.restrict (selected left right side).piece (exteriorMap sub) := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  cases side
  · exact Partial.union_left (atEndpoint left false).piece (atEndpoint right true).piece
      (fun map zero one => (Extent.newest_disjoint map zero one).elim) sub visible
  · exact Partial.union_right (atEndpoint left false).piece (atEndpoint right true).piece
      (fun map zero one => (Extent.newest_disjoint map zero one).elim) sub visible

theorem endpointBoundary_path (left right : FibrePoint (data := data) base)
    (side : Bool) (sub : CubeSub (d+1) e) (visible : (Extent.newest d side).holds sub)
    (allowed : (endpoints d).holds sub) :
    (endpointBoundary left right).path.value sub allowed =
      data.Base.restrict (selected left right side).path (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  cases side
  · exact Wall.union_left (atEndpoint left false).path (atEndpoint right true).path
      (fun map zero one => (Extent.newest_disjoint map zero one).elim) sub visible
  · exact Wall.union_right (atEndpoint left false).path (atEndpoint right true).path
      (fun map zero one => (Extent.newest_disjoint map zero one).elim) sub visible

theorem endpoints_close (d : Nat) (side : Bool) : (endpoints d).holds (CubeSub.close side) := by
  cases side
  · exact Or.inl (Extent.newest_close_active d false)
  · exact Or.inr (Extent.newest_close_active d true)

theorem endpoints_pull (sub : CubeSub d e) : (endpoints d).pull sub.lift = endpoints e := by
  apply Extent.ext_holds
  intro f next
  change (Extent.newest d false).holds (sub.lift.thenDo next) ∨ (Extent.newest d true).holds (sub.lift.thenDo next) ↔
    (Extent.newest e false).holds next ∨ (Extent.newest e true).holds next
  exact or_congr (Iff.of_eq (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift false sub)))
    (Iff.of_eq (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift true sub)))

theorem endpointBoundary_pull (left right : FibrePoint (data := data) base) (sub : CubeSub d e) :
    HEq ((endpointBoundary left right).pull sub.lift) (endpointBoundary (left.pull sub) (right.pull sub)) := by
  apply FibreBoundary.heq_fields
    (left := (endpointBoundary left right).pull sub.lift) (right := endpointBoundary (left.pull sub) (right.pull sub))
    (restrict_weaken_lift data.Base base sub) (endpoints_pull sub)
  · intro f next before after
    have step (side : Bool) (visible : (Extent.newest d side).holds (sub.lift.thenDo next)) :
        ((endpointBoundary left right).pull sub.lift).piece.value next before =
          (endpointBoundary (left.pull sub) (right.pull sub)).piece.value next after := by
      have dest : (Extent.newest e side).holds next :=
        (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift side sub)) ▸ visible
      have comparison :
          data.Part.restrict (selected left right side).piece (exteriorMap (sub.lift.thenDo next)) =
            data.Part.restrict (selected (left.pull sub) (right.pull sub) side).piece (exteriorMap next) := by
        cases side <;>
          exact (congrArg (data.Part.restrict _) (exteriorMap_lift sub next)).trans (data.Part.compose _ sub _).symm
      exact (endpointBoundary_piece left right side (sub.lift.thenDo next) visible before).trans
        (comparison.trans (endpointBoundary_piece (left.pull sub) (right.pull sub) side next dest after).symm)
    rcases before with zero | one
    · exact step false zero
    · exact step true one
  · intro f next before after
    have step (side : Bool) (visible : (Extent.newest d side).holds (sub.lift.thenDo next)) :
        ((endpointBoundary left right).pull sub.lift).path.value next before =
          (endpointBoundary (left.pull sub) (right.pull sub)).path.value next after := by
      have dest : (Extent.newest e side).holds next :=
        (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift side sub)) ▸ visible
      have comparison :
          data.Base.restrict (selected left right side).path (exteriorMap (sub.lift.thenDo next)).lift =
            data.Base.restrict (selected (left.pull sub) (right.pull sub) side).path (exteriorMap next).lift := by
        cases side <;>
          exact (congrArg (fun map => data.Base.restrict _ map.lift) (exteriorMap_lift sub next)).trans
            ((congrArg (data.Base.restrict _) (CubeSub.lift_compose sub (exteriorMap next))).symm.trans
              (data.Base.compose _ sub.lift _).symm)
      exact (endpointBoundary_path left right side (sub.lift.thenDo next) visible before).trans
        (comparison.trans (endpointBoundary_path (left.pull sub) (right.pull sub) side next dest after).symm)
    rcases before with zero | one
    · exact step false zero
    · exact step true one

end Contraction

open Contraction

private theorem exposed_weaken (active : face.holds (data.baseOver.apply base)) :
    face.holds (data.baseOver.apply (data.Base.restrict base CubeSub.weaken)) :=
  data.baseOver.natural base CubeSub.weaken ▸ face.stable active CubeSub.weaken

/-- The centre and any actual fibre point lie on a selected line of
    fibre points over the constant base value. -/
def contract (point : FibrePoint (data := data) base) :
    FibrePoint (data := data) (data.Base.restrict base CubeSub.weaken) :=
  extension.extend _ (endpoints d) (exposed_weaken base active)
    (endpointsAllowed d) (endpointBoundary (extension.centre base active) point)

theorem contract_endpoint (point : FibrePoint (data := data) base) (side : Bool) :
    HEq ((extension.contract base active point).pull (CubeSub.close side))
      (selected (extension.centre base active) point side) := by
  let first := extension.centre base active
  let given := endpointBoundary first point
  let visible := endpoints_close d side
  let restricted : CubeSub (d+1) d := CubeSub.close side
  apply FibrePoint.heq_fields (restrict_weaken_close data.Base base side)
  · refine (extension.pieceBoundary _ _ (exposed_weaken base active) (endpointsAllowed d) given restricted visible).trans ?_
    exact (endpointBoundary_piece first point side restricted (Extent.newest_close_active d side) visible).trans
      ((congrArg (data.Part.restrict (selected first point side).piece) (weaken_close d side)).trans
        (data.Part.identity _))
  · refine (extension.pathBoundary _ _ (exposed_weaken base active) (endpointsAllowed d) given restricted visible).trans ?_
    exact (endpointBoundary_path first point side restricted (Extent.newest_close_active d side) visible).trans
      ((congrArg (fun map => data.Base.restrict (selected first point side).path map.lift) (weaken_close d side)).trans
        ((congrArg (data.Base.restrict (selected first point side).path) (cube_lift_identity _)).trans (data.Base.identity _)))

theorem contract_natural (point : FibrePoint (data := data) base) (sub : CubeSub d e)
    (further : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    HEq ((extension.contract base active point).pull sub.lift)
      (extension.contract (data.Base.restrict base sub) further (point.pull sub)) := by
  let first := extension.centre base active
  let given := endpointBoundary first point
  let newBase := data.Base.restrict base sub
  have baseEq := restrict_weaken_lift data.Base base sub
  have targetExposed := exposed_weaken newBase further
  have sourceExposed := (congrArg data.baseOver.apply baseEq).symm ▸ targetExposed
  have extents := endpoints_pull sub
  have inputs : HEq (given.pull sub.lift) (endpointBoundary (extension.centre newBase further) (point.pull sub)) :=
    (endpointBoundary_pull first point sub).trans
      (heq_of_eq (congrArg (fun centre => endpointBoundary centre (point.pull sub))
        (extension.centre_natural base active sub further)))
  apply FibrePoint.heq_fields baseEq
  · exact (extension.pieceNatural _ _ (exposed_weaken base active) (endpointsAllowed d) given sub.lift sourceExposed).trans
      (extension.piece_congr baseEq extents inputs sourceExposed targetExposed _ (endpointsAllowed e))
  · exact (extension.pathNatural _ _ (exposed_weaken base active) (endpointsAllowed d) given sub.lift sourceExposed).trans
      (extension.path_congr baseEq extents inputs sourceExposed targetExposed _ (endpointsAllowed e))

end FibreExtension

/-- The base presheaf on the face where the forward map has its extension. -/
def exposedBase (data : Data.{u,v} context face) : Presheaf.{v} where
  At d := {base : data.Base.At d // face.holds (data.baseOver.apply base)}
  restrict base sub := ⟨data.Base.restrict base.val sub,
    data.baseOver.natural base.val sub ▸ face.stable base.property sub⟩
  identity base := Subtype.ext (data.Base.identity base.val)
  compose base first next := Subtype.ext (data.Base.compose base.val first next)
  congruent := by
    intro d e base first next same
    exact Subtype.ext (data.Base.congruent base.val same)

namespace FibreExtension

variable (extension : FibreExtension (data := data) (cof := Cofibrations.original))

def inverseOnFace : Map data.exposedBase data.Part where
  apply base := (extension.centre base.val base.property).piece
  natural base sub := congrArg FibrePoint.piece (extension.centre_natural base.val base.property sub _)

def reflexivePoint (value : data.Part.At d) : FibrePoint (data := data) (data.forward.apply value) where
  piece := value
  path := data.Base.restrict (data.forward.apply value) CubeSub.weaken
  pathAt := (data.baseOver.natural (data.forward.apply value) CubeSub.weaken).symm
  lower := restrict_weaken_close data.Base _ false
  upper := restrict_weaken_close data.Base _ true

private theorem forward_exposed (value : data.Part.At d) :
    face.holds (data.baseOver.apply (data.forward.apply value)) :=
  (data.over value).symm ▸ data.supported value

/-- The chosen inverse followed by the forward map is connected to the
    identity by an actual and natural line, read from the centre. -/
def rightPath (base : data.exposedBase.At d) : data.Base.At (d+1) :=
  (extension.centre base.val base.property).path

theorem rightPath_end (base : data.exposedBase.At d) (side : Bool) :
    data.Base.restrict (extension.rightPath base) (CubeSub.close side) =
      if side then data.forward.apply (extension.inverseOnFace.apply base) else base.val := by
  cases side
  · exact (extension.centre base.val base.property).lower
  · exact (extension.centre base.val base.property).upper

theorem rightPath_natural (base : data.exposedBase.At d) (sub : CubeSub d e) :
    data.Base.restrict (extension.rightPath base) sub.lift =
      extension.rightPath (data.exposedBase.restrict base sub) :=
  congrArg FibrePoint.path (extension.centre_natural base.val base.property sub _)

/-- The other homotopy is the source projection of fibre contraction
    towards the point with the constant reflexive fibre path. -/
def leftPath (value : data.Part.At d) : data.Part.At (d+1) :=
  (extension.contract (data.forward.apply value) (forward_exposed value) (reflexivePoint value)).piece

theorem leftPath_end (value : data.Part.At d) (side : Bool) :
    data.Part.restrict (extension.leftPath value) (CubeSub.close side) =
      if side then value else extension.inverseOnFace.apply ⟨data.forward.apply value, forward_exposed value⟩ := by
  have eq := extension.contract_endpoint (data.forward.apply value) (forward_exposed value) (reflexivePoint value) side
  have members := FibrePoint.piece_heq (restrict_weaken_close data.Base (data.forward.apply value) side) eq
  cases side <;> exact members

private theorem contract_congr {base next : data.Base.At d} (bases : base = next)
    (before : face.holds (data.baseOver.apply base)) (after : face.holds (data.baseOver.apply next))
    {point : FibrePoint (data := data) base} {other : FibrePoint (data := data) next} (same : HEq point other) :
    HEq (extension.contract base before point) (extension.contract next after other) := by
  subst next
  cases same
  rfl

theorem leftPath_natural (value : data.Part.At d) (sub : CubeSub d e) :
    data.Part.restrict (extension.leftPath value) sub.lift =
      extension.leftPath (data.Part.restrict value sub) := by
  let here := data.forward.apply value
  let next := data.forward.apply (data.Part.restrict value sub)
  let moved := data.Part.restrict value sub
  have bases : data.Base.restrict here sub = next := data.forward.natural value sub
  have nextActive : face.holds (data.baseOver.apply next) := forward_exposed moved
  have active := (congrArg data.baseOver.apply bases).symm ▸ nextActive
  have points : HEq ((reflexivePoint value).pull sub) (reflexivePoint moved) := by
    apply FibrePoint.heq_fields bases rfl
    exact (restrict_weaken_lift data.Base here sub).trans (congrArg (fun base => data.Base.restrict base CubeSub.weaken) bases)
  have line := (extension.contract_natural here (forward_exposed value) (reflexivePoint value) sub active).trans
    (extension.contract_congr bases active nextActive points)
  exact FibrePoint.piece_heq ((restrict_weaken_lift data.Base here sub).trans
    (congrArg (fun value => data.Base.restrict value CubeSub.weaken) bases)) line

end FibreExtension
end Data

end NatCubical.Glue.Sections
