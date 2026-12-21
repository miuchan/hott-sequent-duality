import CubicalSignatureMarkedRoofTargetChange

namespace NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback HypercoverSystem)
open RoofLocalization (Functor Transformation)
open SignatureMarkedRoofTargetChange (post pull pullback pull_left pull_right)
open RoofNerves

universe u v w x

/-- The chosen restricted pullback is also universal for arbitrary
    strict cone arrows in the full category. -/
structure FullPullback {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    {A B Y : S.Obj} {a : S.Hom A Y} {b : S.Hom B Y} (p : Pullback a b) where
  lift : ∀ {Z : C.Obj} (first : C.Hom Z (view.obj A)) (next : C.Hom Z (view.obj B)),
    C.thenDo first (view.map a) = C.thenDo next (view.map b) → C.Hom Z (view.obj p.apex)
  left : ∀ {Z : C.Obj} (first : C.Hom Z (view.obj A)) (next : C.Hom Z (view.obj B)) (same),
    C.thenDo (lift first next same) (view.map p.left) = first
  right : ∀ {Z : C.Obj} (first : C.Hom Z (view.obj A)) (next : C.Hom Z (view.obj B)) (same),
    C.thenDo (lift first next same) (view.map p.right) = next
  unique : ∀ {Z : C.Obj} (first : C.Hom Z (view.obj A)) (next : C.Hom Z (view.obj B)) (same)
    (map : C.Hom Z (view.obj p.apex)), C.thenDo map (view.map p.left) = first →
    C.thenDo map (view.map p.right) = next → map = lift first next same

private theorem renderPair {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    {A B D E : S.Obj} {a : S.Hom A B} {b : S.Hom B E} {c : S.Hom A D} {d : S.Hom D E}
    (same : S.thenDo a b = S.thenDo c d) : C.thenDo (view.map a) (view.map b) = C.thenDo (view.map c) (view.map d) :=
  (view.map_comp a b).symm.trans ((congrArg view.map same).trans (view.map_comp c d))

private theorem renderTriangle {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    {A B D : S.Obj} {a : S.Hom A B} {b : S.Hom B D} {c : S.Hom A D}
    (same : S.thenDo a b = c) : C.thenDo (view.map a) (view.map b) = view.map c :=
  (view.map_comp a b).symm.trans (congrArg view.map same)

namespace FullPullback

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} {view : Functor S C}
    {A B Y : S.Obj} {a : S.Hom A Y} {b : S.Hom B Y} {p : Pullback a b} (full : FullPullback view p)

include full in
private theorem ext {Z : C.Obj} {first next : C.Hom Z (view.obj p.apex)}
    (left : C.thenDo first (view.map p.left) = C.thenDo next (view.map p.left))
    (right : C.thenDo first (view.map p.right) = C.thenDo next (view.map p.right)) : first = next := by
  have same := (C.assoc first (view.map p.left) (view.map a)).trans
    ((congrArg (C.thenDo first) (renderPair view p.square)).trans (C.assoc first (view.map p.right) (view.map b)).symm)
  exact (full.unique _ _ same first rfl rfl).trans ((full.unique _ _ same next left.symm right.symm).symm)

end FullPullback

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    (marked : ∀ {A B}, S.Hom A B → Prop) (weak : ∀ {A B}, C.Hom A B → Prop)
    (preserves : ∀ {A B} (f : S.Hom A B), marked f → weak (view.map f))

/-- Render a whole roof and its refinements in the original category. -/
def render (X Y : S.Obj) : Functor (Cocycle.category marked X Y) (Cocycle.category weak (view.obj X) (view.obj Y)) where
  obj roof := ⟨view.obj roof.apex, view.map roof.left, view.map roof.right, preserves roof.left roof.cover⟩
  map move := ⟨view.map move.value, (view.map_comp _ _).symm.trans (congrArg view.map move.left),
    (view.map_comp _ _).symm.trans (congrArg view.map move.right)⟩
  map_id X := Cocycle.Refinement.ext weak (view.map_id X.apex)
  map_comp first next := Cocycle.Refinement.ext weak (view.map_comp first.value next.value)

section Target

variable (X : S.Obj) {Y Z : S.Obj} (arrow : S.Hom Y Z)

private theorem render_post_obj (roof : Cocycle marked X Y) :
    ((post marked X arrow).comp (render view marked weak (@preserves) X Z)).obj roof =
      ((render view marked weak (@preserves) X Y).comp (post weak (view.obj X) (view.map arrow))).obj roof :=
  congrArg (fun leg : C.Hom (view.obj roof.apex) (view.obj Z) =>
    (⟨view.obj roof.apex, view.map roof.left, leg, preserves roof.left roof.cover⟩ :
      Cocycle weak (view.obj X) (view.obj Z))) (view.map_comp roof.right arrow)

private theorem refinement_heq {A B A' B' : Cocycle weak (view.obj X) (view.obj Z)}
    (first : A = A') (next : B = B')
    {p : Cocycle.Refinement weak A B} {q : Cocycle.Refinement weak A' B'}
    (value : HEq p.value q.value) : HEq p q := by
  cases first
  cases next
  exact heq_of_eq (Cocycle.Refinement.ext weak (eq_of_heq value))

/-- Rendering commutes strictly with the forward action of an arbitrary
    target arrow. The original marked left leg stays fixed. -/
theorem render_post :
    (post marked X arrow).comp (render view marked weak (@preserves) X Z) =
      (render view marked weak (@preserves) X Y).comp (post weak (view.obj X) (view.map arrow)) :=
  let objects := render_post_obj view marked weak (@preserves) X arrow
  Functor.ext_pointwise objects (fun {first next} _ =>
    refinement_heq view weak X (objects first) (objects next) HEq.rfl)

end Target

variable (system : HypercoverSystem (D := S) marked) (X : S.Obj) {Y Z H V : S.Obj}
    (f : C.Hom (view.obj Y) (view.obj Z)) (anchor : S.Hom H Y) (left : S.Hom V Y) (right : S.Hom V Z)
    (anchorMarked : marked anchor) (leftMarked : marked left) (bridge : C.Hom (view.obj H) (view.obj V))
    (leftTriangle : C.thenDo bridge (view.map left) = view.map anchor)
    (rightTriangle : C.thenDo bridge (view.map right) = C.thenDo (view.map anchor) f)
    (full : ∀ {T : S.Obj} (p : S.Hom T Y), FullPullback view (system.baseChange p left leftMarked).val)

private abbrev before := Cocycle.category marked X Y
private abbrev after := Cocycle.category weak (view.obj X) (view.obj Z)

/-- The common comparison roof is the original marked pullback to the
    anchor, followed by its exact composite with the original arrow. -/
def throughAnchor : Functor (before marked X (Y := Y)) (after view weak X (Z := Z)) :=
  ((pull marked system anchor anchorMarked X).comp (render view marked weak preserves X H)).comp
    (post weak (view.obj X) (C.thenDo (view.map anchor) f))

/-- The original arbitrary strict forward action, on the same input roofs. -/
def unrestrictedPost : Functor (before marked X (Y := Y)) (after view weak X (Z := Z)) :=
  (render view marked weak preserves X Y).comp (post weak (view.obj X) f)

/-- The forward action uses only a preserving marked pullback and a
    preserving arrow before it is rendered in the original category. -/
def preservingPost : Functor (before marked X (Y := Y)) (after view weak X (Z := Z)) :=
  ((pull marked system left leftMarked X).comp (post marked X right)).comp (render view marked weak preserves X Z)

private abbrev pa (roof : Cocycle marked X Y) := pullback marked system anchor anchorMarked roof
private abbrev pb (roof : Cocycle marked X Y) := pullback marked system left leftMarked roof

include leftTriangle in
private theorem matching (roof : Cocycle marked X Y) :
    C.thenDo (view.map (pa marked system X anchor anchorMarked roof).left) (view.map roof.right) =
      C.thenDo (C.thenDo (view.map (pa marked system X anchor anchorMarked roof).right) bridge) (view.map left) :=
  (renderPair view (pa marked system X anchor anchorMarked roof).square).trans
    ((congrArg (C.thenDo (view.map (pa marked system X anchor anchorMarked roof).right)) leftTriangle.symm).trans
      (C.assoc _ _ _).symm)

private def compare (roof : Cocycle marked X Y) : C.Hom
    (view.obj (pa marked system X anchor anchorMarked roof).apex)
    (view.obj (pb marked system X left leftMarked roof).apex) :=
  (full roof.right).lift (view.map (pa marked system X anchor anchorMarked roof).left)
    (C.thenDo (view.map (pa marked system X anchor anchorMarked roof).right) bridge)
    (matching view marked system X anchor left anchorMarked bridge leftTriangle roof)

include full in
private theorem compare_left (roof : Cocycle marked X Y) :
    C.thenDo (compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) roof)
      (view.map (pb marked system X left leftMarked roof).left) = view.map (pa marked system X anchor anchorMarked roof).left :=
  (full roof.right).left _ _ (matching view marked system X anchor left anchorMarked bridge leftTriangle roof)

include full in
private theorem compare_right (roof : Cocycle marked X Y) :
    C.thenDo (compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) roof)
      (view.map (pb marked system X left leftMarked roof).right) =
      C.thenDo (view.map (pa marked system X anchor anchorMarked roof).right) bridge :=
  (full roof.right).right _ _ (matching view marked system X anchor left anchorMarked bridge leftTriangle roof)

/-- The left pullback projection gives a strict refinement into the
    original postcomposed roof, naturally in every strict input refinement. -/
def unrestrictedComparison : Transformation (throughAnchor view marked weak preserves system X f anchor anchorMarked)
    (unrestrictedPost view marked weak preserves X f) where
  component roof := ⟨view.map (pa marked system X anchor anchorMarked roof).left, (view.map_comp _ _).symm,
    (C.assoc _ _ _).symm.trans ((congrArg (fun map => C.thenDo map f)
      (renderPair view (pa marked system X anchor anchorMarked roof).square)).trans (C.assoc _ _ _))⟩
  natural move := Cocycle.Refinement.ext weak (renderPair view (pull_left marked system anchor anchorMarked move))

/-- Lift the graph's two exact triangles through the full recorded
    pullbacks. Both triangles of the resulting roof refinement commute. -/
def preservingComparison : Transformation (throughAnchor view marked weak preserves system X f anchor anchorMarked)
    (preservingPost view marked weak preserves system X left right leftMarked) where
  component roof :=
    let p := pa marked system X anchor anchorMarked roof
    let q := pb marked system X left leftMarked roof
    let m := compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) roof
    ⟨m,
      (congrArg (C.thenDo m) (view.map_comp q.left roof.left)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun map => C.thenDo map (view.map roof.left))
            (compare_left view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) roof)).trans
              (view.map_comp p.left roof.left).symm)),
      (congrArg (C.thenDo m) (view.map_comp q.right right)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun map => C.thenDo map (view.map right))
            (compare_right view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) roof)).trans
              ((C.assoc _ _ _).trans (congrArg (C.thenDo (view.map p.right)) rightTriangle))))⟩
  natural {first next} move := by
    apply Cocycle.Refinement.ext weak
    apply FullPullback.ext (full next.right)
    · let pa := view.map ((pull marked system anchor anchorMarked X).map move).value
      let pb := view.map ((pull marked system left leftMarked X).map move).value
      let m := compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) first
      let n := compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) next
      exact ((C.assoc pa n _).trans
        ((congrArg (C.thenDo pa) (compare_left view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) next)).trans
          (renderPair view (pull_left marked system anchor anchorMarked move)))).trans
        ((C.assoc m pb _).trans
          ((congrArg (C.thenDo m) (renderPair view (pull_left marked system left leftMarked move))).trans
            ((C.assoc _ _ _).symm.trans
              (congrArg (fun map => C.thenDo map (view.map move.value))
                (compare_left view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) first))))).symm
    · let pa := view.map ((pull marked system anchor anchorMarked X).map move).value
      let pb := view.map ((pull marked system left leftMarked X).map move).value
      let m := compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) first
      let n := compare view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) next
      exact ((C.assoc pa n _).trans
        ((congrArg (C.thenDo pa) (compare_right view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) next)).trans
          ((C.assoc _ _ _).symm.trans
            (congrArg (fun map => C.thenDo map bridge) (renderTriangle view (pull_right marked system anchor anchorMarked move)))))).trans
        ((C.assoc m pb _).trans
          ((congrArg (C.thenDo m) (renderTriangle view (pull_right marked system left leftMarked move))).trans
            (compare_right view marked system X anchor left anchorMarked leftMarked bridge leftTriangle (@full) first))).symm

/-- Both comparisons act on complete refinement simplices. -/
def unrestrictedHomotopy := Nerve.transformationHomotopy
  (unrestrictedComparison view marked weak preserves system X f anchor anchorMarked)

def preservingHomotopy := Nerve.transformationHomotopy
  (preservingComparison view marked weak preserves system X f anchor left right anchorMarked leftMarked bridge leftTriangle rightTriangle (@full))

end NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison
