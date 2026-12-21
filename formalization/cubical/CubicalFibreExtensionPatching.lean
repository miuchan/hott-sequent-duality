import CubicalFibreExtensionComparison

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v

/-- A cofibrant face in a parameter presheaf, given by an extent on
    each generalized parameter with an exact substitution equation. -/
structure CofibrantParameterFace (cof : Cofibrations) (base : Presheaf.{u}) where
  extent : ∀ {d}, base.At d → Extent d
  pull : ∀ {d e} (value : base.At d) (sub : CubeSub d e),
    (extent value).pull sub = extent (base.restrict value sub)
  allows : ∀ {d} (value : base.At d), cof.allows (extent value)
  test : ∀ {d e} (value : base.At d) (sub : CubeSub d e), Decidable ((extent value).holds sub)

namespace CofibrantParameterFace

variable {cof : Cofibrations} {base : Presheaf.{u}} (parameterFace : CofibrantParameterFace cof base)

abbrev Holds {d : Nat} (value : base.At d) : Prop :=
  (parameterFace.extent value).holds CubeSub.identity

theorem restriction_holds {d e : Nat} (value : base.At d) (sub : CubeSub d e) :
    parameterFace.Holds (base.restrict value sub) ↔ (parameterFace.extent value).holds sub := by
  rw [Holds, ← parameterFace.pull]
  change (parameterFace.extent value).holds (sub.thenDo CubeSub.identity) ↔ _
  rw [cube_right_identity]

theorem stable {d e : Nat} {value : base.At d} (here : parameterFace.Holds value) (sub : CubeSub d e) :
    parameterFace.Holds (base.restrict value sub) :=
  (parameterFace.restriction_holds value sub).mpr ((parameterFace.extent value).stable here sub)

def union (other : CofibrantParameterFace cof base) : CofibrantParameterFace cof base where
  extent value := (parameterFace.extent value).union (other.extent value)
  pull value sub := by
    apply Extent.ext_holds
    intro e next
    change (parameterFace.extent value).holds (sub.thenDo next) ∨ (other.extent value).holds (sub.thenDo next) ↔ _
    rw [← parameterFace.pull, ← other.pull]
  allows value := cof.union (parameterFace.allows value) (other.allows value)
  test value sub := @instDecidableOr _ _ (parameterFace.test value sub) (other.test value sub)

variable {n : Nat} (extent : Extent n)

private def atName {d : Nat} (name : (representable n).At d) : Extent d :=
  Quot.lift (fun sub => extent.pull sub) (fun _ _ same => extent.pull_congruent_extent same) name

private theorem atName_pull {d e : Nat} (name : (representable n).At d) (sub : CubeSub d e) :
    (atName extent name).pull sub = atName extent ((representable n).restrict name sub) := by
  induction name using Quot.ind with
  | mk mapping => exact extent.pull_compose_extent mapping sub

private theorem atName_allowed (allowed : cof.allows extent) {d : Nat} (name : (representable n).At d) :
    cof.allows (atName extent name) := by
  induction name using Quot.ind with
  | mk mapping => exact cof.pull allowed mapping

/-- Pull a named cofibration back along a natural map into a representable. -/
noncomputable def ofExtent {n : Nat} (extent : Extent n) (allowed : cof.allows extent)
    (name : Map base (representable n)) : CofibrantParameterFace cof base where
  extent value := atName extent (name.apply value)
  pull value sub := (atName_pull extent (name.apply value) sub).trans
    (congrArg (atName extent) (name.natural value sub))
  allows value := atName_allowed extent allowed (name.apply value)
  test _ _ := Classical.propDecidable _

theorem ofExtent_holds_name {n d : Nat} (extent : Extent n) (allowed : cof.allows extent)
    (name : Map base (representable n)) (value : base.At d) (sub : CubeSub n d)
    (named : name.apply value = Quot.mk _ sub) :
    (ofExtent extent allowed name).Holds value ↔ extent.holds sub := by
  change (atName extent (name.apply value)).holds CubeSub.identity ↔ _
  rw [named]
  change extent.holds (sub.thenDo CubeSub.identity) ↔ _
  rw [cube_right_identity]

end CofibrantParameterFace

namespace Data.FibreExtension

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable {cof : Cofibrations}

/-- The full boundary equations for one selected fibre point. -/
structure Extending {d : Nat} {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent) where
  point : FibrePoint (data := data) base
  pieceBoundary : ∀ {e} (sub : CubeSub d e) (visible : extent.holds sub),
    data.Part.restrict point.piece sub = boundary.piece.value sub visible
  pathBoundary : ∀ {e} (sub : CubeSub d e) (visible : extent.holds sub),
    data.Base.restrict point.path sub.lift = boundary.path.value sub visible

/-- A uniform choice of exact extension on a parameter face. The
    points and boundaries use the original fibre data throughout. -/
structure FaceSelection (parameterFace : CofibrantParameterFace cof data.Base) where
  select : ∀ {d} (base : data.Base.At d) (extent : Extent d),
    face.holds (data.baseOver.apply base) → parameterFace.Holds base → cof.allows extent →
      (boundary : FibreBoundary (data := data) base extent) → Extending boundary
  natural : ∀ {d e} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : parameterFace.Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent)
    (sub : CubeSub d e) (activeAfter : face.holds (data.baseOver.apply (data.Base.restrict base sub)))
    (there : parameterFace.Holds (data.Base.restrict base sub)),
    ((select base extent active here allowed boundary).point).pull sub =
      (select (data.Base.restrict base sub) (extent.pull sub) activeAfter there
        (cof.pull allowed sub) (boundary.pull sub)).point

variable (parameterFace : CofibrantParameterFace cof data.Base)

/-- Any total extension prescribes an exact choice on a given face. -/
def faceSelection (extension : FibreExtension (data := data) (cof := cof)) :
    FaceSelection parameterFace where
  select base extent active _ allowed boundary :=
    ⟨extension.extend base extent active allowed boundary,
      extension.pieceBoundary base extent active allowed boundary,
      extension.pathBoundary base extent active allowed boundary⟩
  natural base extent active _ allowed boundary sub after _ :=
    eq_of_heq (FibrePoint.heq_fields rfl
      (extension.pieceNatural base extent active allowed boundary sub after)
      (extension.pathNatural base extent active allowed boundary sub after))

namespace FaceSelection

variable {parameterFace} (selection : FaceSelection (data := data) parameterFace)

private theorem selected_congr {d : Nat} {first next : data.Base.At d} {old new : Extent d}
    {firstBoundary : FibreBoundary (data := data) first old}
    {nextBoundary : FibreBoundary (data := data) next new}
    (baseEq : first = next) (extentEq : old = new) (same : HEq firstBoundary nextBoundary)
    (active : face.holds (data.baseOver.apply first)) (activeAfter : face.holds (data.baseOver.apply next))
    (here : parameterFace.Holds first) (there : parameterFace.Holds next)
    (allowed : cof.allows old) (allowedAfter : cof.allows new) :
    HEq (selection.select first old active here allowed firstBoundary).point
      (selection.select next new activeAfter there allowedAfter nextBoundary).point := by
  subst next new
  cases same
  rfl

private theorem fibre_coordinates {d : Nat} {first next : data.Base.At d}
    {left : FibrePoint (data := data) first} {right : FibrePoint (data := data) next}
    (baseEq : first = next) (same : HEq left right) : left.piece = right.piece ∧ left.path = right.path := by
  subst next
  cases same
  exact ⟨rfl, rfl⟩

private theorem pull_right_identity {d e : Nat} (extent : Extent d) (sub : CubeSub d e)
    (active : extent.holds sub) : (extent.pull sub).holds CubeSub.identity := by
  change extent.holds (sub.thenDo CubeSub.identity)
  rwa [cube_right_identity]

private theorem supportedAfter {d e : Nat} {base : data.Base.At d}
    (active : face.holds (data.baseOver.apply base)) (sub : CubeSub d e) :
    face.holds (data.baseOver.apply (data.Base.restrict base sub)) :=
  data.baseOver.natural base sub ▸ face.stable active sub

private theorem pull_congruent {d e : Nat} {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent) {sub next : CubeSub d e}
    (same : CubeEquivalent sub next) : HEq (boundary.pull sub) (boundary.pull next) :=
  FibreBoundary.heq_fields (data.Base.congruent base same) (extent.pull_congruent_extent same)
    (fun last before after => boundary.piece.congruent (same.after last) before after)
    (fun last before after => boundary.path.congruent (same.after last) before after)

section Given

variable {d e f : Nat} {base : data.Base.At d} {extent : Extent d}
variable (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent)
variable (boundary : FibreBoundary (data := data) base extent)

private def localResult (sub : CubeSub d e) (visible : (parameterFace.extent base).holds sub) :
    Extending (boundary.pull sub) :=
  selection.select (data.Base.restrict base sub) (extent.pull sub) (supportedAfter active sub)
    ((parameterFace.restriction_holds base sub).mpr visible) (cof.pull allowed sub) (boundary.pull sub)

private theorem local_natural (sub : CubeSub d e) (next : CubeSub e f)
    (visible : (parameterFace.extent base).holds sub) (later : (parameterFace.extent base).holds (sub.thenDo next)) :
    HEq ((selection.localResult active allowed boundary sub visible).point.pull next)
      (selection.localResult active allowed boundary (sub.thenDo next) later).point := by
  let baseEq := data.Base.compose base sub next
  let nextHere : parameterFace.Holds (data.Base.restrict (data.Base.restrict base sub) next) :=
    baseEq.symm ▸ (parameterFace.restriction_holds base (sub.thenDo next)).mpr later
  refine (heq_of_eq (selection.natural _ _ (supportedAfter active sub)
    ((parameterFace.restriction_holds base sub).mpr visible) (cof.pull allowed sub)
    (boundary.pull sub) next (supportedAfter (supportedAfter active sub) next) nextHere)).trans ?_
  exact selection.selected_congr baseEq (extent.pull_compose_extent sub next)
    (boundary.pull_compose_heq sub next) _ _ _ _ _ _

private theorem local_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (visible : (parameterFace.extent base).holds sub) (later : (parameterFace.extent base).holds next) :
    HEq (selection.localResult active allowed boundary sub visible).point
      (selection.localResult active allowed boundary next later).point :=
  selection.selected_congr (data.Base.congruent base same) (extent.pull_congruent_extent same)
    (pull_congruent boundary same) _ _ _ _ _ _

/-- All choices prescribed on the parameter face form a single actual
    partial fibre boundary, including their entire path coordinate. -/
def boundaryOnFace : FibreBoundary (data := data) base (parameterFace.extent base) where
  piece :=
    { value := fun sub visible => (selection.localResult active allowed boundary sub visible).point.piece
      natural := fun sub next visible later =>
        (fibre_coordinates (data.Base.compose base sub next)
          (selection.local_natural active allowed boundary sub next visible later)).1
      congruent := fun same visible later =>
        (fibre_coordinates (data.Base.congruent base same)
          (selection.local_congruent active allowed boundary same visible later)).1 }
  path :=
    { value := fun sub visible => (selection.localResult active allowed boundary sub visible).point.path
      natural := fun sub next visible later =>
        (fibre_coordinates (data.Base.compose base sub next)
          (selection.local_natural active allowed boundary sub next visible later)).2
      congruent := fun same visible later =>
        (fibre_coordinates (data.Base.congruent base same)
          (selection.local_congruent active allowed boundary same visible later)).2 }
  pathAt sub visible := by
    change data.baseOver.apply (selection.localResult active allowed boundary sub visible).point.path = _
    rw [(selection.localResult active allowed boundary sub visible).point.pathAt,
      ← data.baseOver.natural, context.compose]
  lower sub visible := (selection.localResult active allowed boundary sub visible).point.lower
  upper sub visible := (selection.localResult active allowed boundary sub visible).point.upper

private theorem piece_agree (sub : CubeSub d e)
    (visible : (parameterFace.extent base).holds sub) (given : extent.holds sub) :
    (selection.boundaryOnFace active allowed boundary).piece.value sub visible = boundary.piece.value sub given := by
  let result := selection.localResult active allowed boundary sub visible
  have eq := result.pieceBoundary CubeSub.identity (pull_right_identity extent sub given)
  change data.Part.restrict result.point.piece CubeSub.identity =
    boundary.piece.value (sub.thenDo CubeSub.identity) _ at eq
  rw [data.Part.identity] at eq
  exact eq.trans (boundary.piece.congruent (fun name valuation =>
    congrArg (fun mapping : CubeSub d e => (mapping name).erase.eval valuation) (cube_right_identity sub)) _ _)

private theorem path_agree (sub : CubeSub d e)
    (visible : (parameterFace.extent base).holds sub) (given : extent.holds sub) :
    (selection.boundaryOnFace active allowed boundary).path.value sub visible = boundary.path.value sub given := by
  let result := selection.localResult active allowed boundary sub visible
  have eq := result.pathBoundary CubeSub.identity (pull_right_identity extent sub given)
  change data.Base.restrict result.point.path CubeSub.identity.lift =
    boundary.path.value (sub.thenDo CubeSub.identity) _ at eq
  rw [cube_lift_identity, data.Base.identity] at eq
  exact eq.trans (boundary.path.value_congr (cube_right_identity sub) _ _)

private def combined : FibreBoundary (data := data) base ((parameterFace.extent base).union extent) :=
  letI {e} (sub : CubeSub d e) := parameterFace.test base sub
  (selection.boundaryOnFace active allowed boundary).union boundary
    (selection.piece_agree active allowed boundary) (selection.path_agree active allowed boundary)

private theorem combinedExtent_pull (sub : CubeSub d e) :
    ((parameterFace.extent base).union extent).pull sub =
      (parameterFace.extent (data.Base.restrict base sub)).union (extent.pull sub) := by
  refine Extent.ext_holds (fun {f} (next : CubeSub e f) => ?_)
  change (parameterFace.extent base).holds (sub.thenDo next) ∨ extent.holds (sub.thenDo next) ↔
    (parameterFace.extent (data.Base.restrict base sub)).holds next ∨ extent.holds (sub.thenDo next)
  rw [← parameterFace.pull]

private theorem local_pull (sub : CubeSub d e) (next : CubeSub e f)
    (visible : (parameterFace.extent base).holds (sub.thenDo next))
    (later : (parameterFace.extent (data.Base.restrict base sub)).holds next) :
    HEq (selection.localResult active allowed boundary (sub.thenDo next) visible).point
      (selection.localResult (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub) next later).point :=
  selection.selected_congr (data.Base.compose base sub next).symm (extent.pull_compose_extent sub next).symm
    (boundary.pull_compose_heq sub next).symm _ _ _ _ _ _

private theorem combined_pull (sub : CubeSub d e) :
    HEq ((selection.combined active allowed boundary).pull sub)
      (selection.combined (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub)) := by
  letI {g} (next : CubeSub d g) := parameterFace.test base next
  letI {g} (next : CubeSub e g) := parameterFace.test (data.Base.restrict base sub) next
  let first := selection.boundaryOnFace active allowed boundary
  let next := selection.boundaryOnFace (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub)
  let piece0 {g} (following : CubeSub d g) := selection.piece_agree active allowed boundary following
  let path0 {g} (following : CubeSub d g) := selection.path_agree active allowed boundary following
  let piece1 {g} (following : CubeSub e g) :=
    selection.piece_agree (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub) following
  let path1 {g} (following : CubeSub e g) :=
    selection.path_agree (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub) following
  apply FibreBoundary.heq_fields rfl (combinedExtent_pull (parameterFace := parameterFace) (base := base) (extent := extent) sub)
  · intro f following before after
    change (first.piece.union boundary.piece piece0).value (sub.thenDo following) before =
      (next.piece.union (boundary.pull sub).piece piece1).value following after
    rcases before with visible | visible
    · have later := (congrArg (fun phi : Extent e => phi.holds following) (parameterFace.pull base sub)) ▸ visible
      exact (Partial.union_left first.piece boundary.piece piece0 (sub.thenDo following) visible).trans
        (((fibre_coordinates (data.Base.compose base sub following).symm
          (selection.local_pull active allowed boundary sub following visible later)).1).trans
          (Partial.union_left next.piece (boundary.pull sub).piece piece1 following later).symm)
    · exact (Partial.union_right first.piece boundary.piece piece0 (sub.thenDo following) visible).trans
        (Partial.union_right next.piece (boundary.pull sub).piece piece1 following visible).symm
  · intro f following before after
    change (first.path.union boundary.path path0).value (sub.thenDo following) before =
      (next.path.union (boundary.pull sub).path path1).value following after
    rcases before with visible | visible
    · have later := (congrArg (fun phi : Extent e => phi.holds following) (parameterFace.pull base sub)) ▸ visible
      exact (Wall.union_left first.path boundary.path path0 (sub.thenDo following) visible).trans
        (((fibre_coordinates (data.Base.compose base sub following).symm
          (selection.local_pull active allowed boundary sub following visible later)).2).trans
          (Wall.union_left next.path (boundary.pull sub).path path1 following later).symm)
    · exact (Wall.union_right first.path boundary.path path0 (sub.thenDo following) visible).trans
        (Wall.union_right next.path (boundary.pull sub).path path1 following visible).symm

private theorem combined_piece (sub : CubeSub d e) (visible : extent.holds sub) :
    (selection.combined active allowed boundary).piece.value sub (.inr visible) = boundary.piece.value sub visible := by
  letI {g} (following : CubeSub d g) := parameterFace.test base following
  exact Partial.union_right _ _ (selection.piece_agree active allowed boundary) sub visible

private theorem combined_path (sub : CubeSub d e) (visible : extent.holds sub) :
    (selection.combined active allowed boundary).path.value sub (.inr visible) = boundary.path.value sub visible := by
  letI {g} (following : CubeSub d g) := parameterFace.test base following
  exact Wall.union_right _ _ (selection.path_agree active allowed boundary) sub visible

private theorem local_identity (here : parameterFace.Holds base) :
    HEq (selection.localResult active allowed boundary CubeSub.identity here).point
      (selection.select base extent active here allowed boundary).point := by
  have extentEq : extent.pull CubeSub.identity = extent := Extent.ext_holds (fun _ => Iff.rfl)
  have equal := FibreBoundary.heq_fields (left := boundary.pull CubeSub.identity) (right := boundary)
    (data.Base.identity base) extentEq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact selection.selected_congr (data.Base.identity base) extentEq equal _ _ _ _ _ _

variable (extension : FibreExtension (data := data) (cof := cof))

private def patchedPoint : FibrePoint (data := data) base :=
  extension.extend base _ active (cof.union (parameterFace.allows base) allowed) (selection.combined active allowed boundary)

private theorem patchedPoint_natural (sub : CubeSub d e) :
    (selection.patchedPoint active allowed boundary extension).pull sub =
      selection.patchedPoint (supportedAfter active sub) (cof.pull allowed sub) (boundary.pull sub) extension := by
  let initial := selection.combined active allowed boundary
  let enlarged := cof.union (parameterFace.allows base) allowed
  have eq := combinedExtent_pull (parameterFace := parameterFace) (base := base) (extent := extent) sub
  have dataEq := selection.combined_pull active allowed boundary sub
  let exposed := supportedAfter active sub
  let afterAllowed := cof.union (parameterFace.allows (data.Base.restrict base sub)) (cof.pull allowed sub)
  apply eq_of_heq
  apply FibrePoint.heq_fields rfl
  · exact (extension.pieceNatural base _ active enlarged initial sub exposed).trans
      (extension.piece_congr rfl eq dataEq exposed exposed (cof.pull enlarged sub) afterAllowed)
  · exact (extension.pathNatural base _ active enlarged initial sub exposed).trans
      (extension.path_congr rfl eq dataEq exposed exposed (cof.pull enlarged sub) afterAllowed)

private theorem patchedPoint_onFace (here : parameterFace.Holds base) :
    selection.patchedPoint active allowed boundary extension =
      (selection.select base extent active here allowed boundary).point := by
  letI {g} (sub : CubeSub d g) := parameterFace.test base sub
  let localBoundary := selection.boundaryOnFace active allowed boundary
  let combined := selection.combined active allowed boundary
  let point := selection.patchedPoint active allowed boundary extension
  let enlarged := cof.union (parameterFace.allows base) allowed
  have values := fibre_coordinates (data.Base.identity base) (selection.local_identity active allowed boundary here)
  apply eq_of_heq
  apply FibrePoint.heq_fields rfl
  · exact (data.Part.identity point.piece).symm.trans
      ((extension.pieceBoundary base _ active enlarged combined CubeSub.identity (.inl here)).trans
        ((Partial.union_left localBoundary.piece boundary.piece (selection.piece_agree active allowed boundary)
          CubeSub.identity here).trans values.1))
  · have restrictId : data.Base.restrict point.path CubeSub.identity.lift = point.path := by
      rw [cube_lift_identity, data.Base.identity]
    exact restrictId.symm.trans
      ((extension.pathBoundary base _ active enlarged combined CubeSub.identity (.inl here)).trans
        ((Wall.union_left localBoundary.path boundary.path (selection.path_agree active allowed boundary)
          CubeSub.identity here).trans values.2))

end Given

/-- Modify an extension to take the exact prescribed choices on the
    parameter face. The original boundary remains fixed at every input. -/
def patch (extension : FibreExtension (data := data) (cof := cof)) :
    FibreExtension (data := data) (cof := cof) where
  extend _ _ active allowed boundary := selection.patchedPoint active allowed boundary extension
  pieceBoundary base _ active allowed boundary sub visible :=
    (extension.pieceBoundary base _ active (cof.union (parameterFace.allows base) allowed)
      (selection.combined active allowed boundary) sub (.inr visible)).trans
      (selection.combined_piece active allowed boundary sub visible)
  pathBoundary base _ active allowed boundary sub visible :=
    (extension.pathBoundary base _ active (cof.union (parameterFace.allows base) allowed)
      (selection.combined active allowed boundary) sub (.inr visible)).trans
      (selection.combined_path active allowed boundary sub visible)
  pieceNatural _ _ active allowed boundary sub _ :=
    congrArg FibrePoint.piece (selection.patchedPoint_natural active allowed boundary extension sub)
  pathNatural _ _ active allowed boundary sub _ :=
    congrArg FibrePoint.path (selection.patchedPoint_natural active allowed boundary extension sub)

theorem patch_onFace (extension : FibreExtension (data := data) (cof := cof))
    {d : Nat} {base : data.Base.At d} {extent : Extent d}
    (active : face.holds (data.baseOver.apply base)) (here : parameterFace.Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent) :
    (selection.patch extension).extend base extent active allowed boundary =
      (selection.select base extent active here allowed boundary).point :=
  selection.patchedPoint_onFace active allowed boundary extension here

section Union

variable {otherFace : CofibrantParameterFace cof data.Base}
variable (other : FaceSelection (data := data) otherFace)
variable (agree : ∀ {d : Nat} (base : data.Base.At d) (extent : Extent d)
  (active : face.holds (data.baseOver.apply base)) (here : parameterFace.Holds base)
  (there : otherFace.Holds base) (allowed : cof.allows extent)
  (boundary : FibreBoundary (data := data) base extent),
    (selection.select base extent active here allowed boundary).point =
      (other.select base extent active there allowed boundary).point)

private def chooseUnion {d : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : (parameterFace.union otherFace).Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent) :
    Extending boundary :=
  @dite _ (parameterFace.Holds base) (parameterFace.test base CubeSub.identity)
    (fun visible => selection.select base extent active visible allowed boundary)
    (fun invisible => other.select base extent active (here.resolve_left invisible) allowed boundary)

private theorem chooseUnion_left {d : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : (parameterFace.union otherFace).Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent)
    (visible : parameterFace.Holds base) :
    selection.chooseUnion other base extent active here allowed boundary =
      selection.select base extent active visible allowed boundary := by
  unfold chooseUnion
  rw [dite_eq_left visible]

include agree in
private theorem chooseUnion_right {d : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : (parameterFace.union otherFace).Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent)
    (visible : otherFace.Holds base) :
    (selection.chooseUnion other base extent active here allowed boundary).point =
      (other.select base extent active visible allowed boundary).point := by
  by_cases onLeft : parameterFace.Holds base
  · rw [selection.chooseUnion_left other base extent active here allowed boundary onLeft]
    exact agree base extent active onLeft visible allowed boundary
  · unfold chooseUnion
    rw [dite_eq_right onLeft]

include agree in
/-- Join compatible local choices on a union of parameter faces. -/
def union : FaceSelection (data := data) (parameterFace.union otherFace) where
  select := selection.chooseUnion other
  natural base extent active here allowed boundary sub activeAfter there := by
    rcases here with h | h
    · have later := parameterFace.stable h sub
      rw [selection.chooseUnion_left other base extent active (.inl h) allowed boundary h,
        selection.chooseUnion_left other _ _ activeAfter there (cof.pull allowed sub) (boundary.pull sub) later]
      exact selection.natural base extent active h allowed boundary sub activeAfter later
    · have later := otherFace.stable h sub
      rw [selection.chooseUnion_right other agree base extent active (.inr h) allowed boundary h,
        selection.chooseUnion_right other agree _ _ activeAfter there (cof.pull allowed sub) (boundary.pull sub) later]
      exact other.natural base extent active h allowed boundary sub activeAfter later

theorem union_onLeft {d : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : parameterFace.Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent) :
    ((selection.union other agree).select base extent active (.inl here) allowed boundary).point =
      (selection.select base extent active here allowed boundary).point :=
  congrArg Extending.point (selection.chooseUnion_left other base extent active (.inl here) allowed boundary here)

theorem union_onRight {d : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (here : otherFace.Holds base)
    (allowed : cof.allows extent) (boundary : FibreBoundary (data := data) base extent) :
    ((selection.union other agree).select base extent active (.inr here) allowed boundary).point =
      (other.select base extent active here allowed boundary).point :=
  selection.chooseUnion_right other agree base extent active (.inr here) allowed boundary here

end Union

end FaceSelection
end Data.FibreExtension
end NatCubical.Glue.Sections
