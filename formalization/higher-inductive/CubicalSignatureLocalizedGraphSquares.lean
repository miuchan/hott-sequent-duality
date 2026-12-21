import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureLocalizedGraphSquares

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v x y z w

noncomputable section

/-- An anchored factorization retains both strict triangles in the source
    category, together with the two marked arrows to the original source. -/
structure Squares {S : SortCategory.{u,v}} (weak good : ∀ {X Y}, S.Hom X Y → Prop)
    {X Y H V : S.Obj} (arrow : S.Hom X Y) where
  anchor : S.Hom H X
  left : S.Hom V X
  right : S.Hom V Y
  bridge : S.Hom H V
  anchor_marked : weak anchor
  left_marked : weak left
  anchor_keeps : good anchor
  left_keeps : good left
  right_keeps : good right
  left_triangle : S.thenDo bridge left = anchor
  right_triangle : S.thenDo bridge right = S.thenDo anchor arrow

namespace Squares

variable {S : SortCategory.{u,v}} {weak good : ∀ {X Y}, S.Hom X Y → Prop}
  {X Y H V : S.Obj} {arrow : S.Hom X Y} (data : Squares weak good (H := H) (V := V) arrow)

/-- The first arrow diagram is the original arrow precomposed with the anchor. -/
def anchorRoof : Cocycle weak X Y := ⟨H, data.anchor, S.thenDo data.anchor arrow, data.anchor_marked⟩

def roof : Cocycle weak X Y := ⟨V, data.left, data.right, data.left_marked⟩

/-- This comparison is an actual strict refinement, with no localization
    of either left or right triangle. -/
def refinement : Cocycle.Refinement weak data.anchorRoof data.roof :=
  ⟨data.bridge, data.left_triangle, data.right_triangle⟩

/-- The square from the anchored arrow into the original fixed-target diagram. -/
theorem anchor_square : S.thenDo data.anchorRoof.right (S.id Y) = S.thenDo data.anchor arrow :=
  S.then_id _

/-- The square from the anchored arrow into the preserving fixed-target diagram. -/
theorem bridge_square : S.thenDo data.anchorRoof.right (S.id Y) = S.thenDo data.bridge data.right :=
  (S.then_id _).trans data.right_triangle.symm

variable {E : SortCategory.{z,w}} (F : Functor S E)

/-- Inversion of the two left legs suffices to invert the bridge, in any
    target category. -/
def bridgeInverse (anchor : Inverse (F.map data.anchor)) (left : Inverse (F.map data.left)) :
    Inverse (F.map data.bridge) := by
  have square : E.thenDo (F.map data.bridge) (F.map data.left) = F.map data.anchor :=
    (F.map_comp _ _).symm.trans (congrArg F.map data.left_triangle)
  have bridge : F.map data.bridge = E.thenDo (F.map data.anchor) left.inv := by
    apply Inverse.cancel_right left
    exact square.trans ((E.assoc _ _ _).trans
      ((congrArg (E.thenDo (F.map data.anchor)) left.inv_forward).trans (E.then_id _))).symm
  let reverse : Inverse left.inv := ⟨F.map data.left, left.inv_forward, left.forward_inv⟩
  exact bridge.symm ▸ composeInverse anchor reverse

/-- Both nonidentity components of the fixed-target zigzag are invertible
    under a functor which inverts the original marks. -/
def imageInverses (inverts : ∀ {A B : S.Obj} (f : S.Hom A B), weak f → Inverse (F.map f)) :
    Inverse (F.map data.anchor) × Inverse (F.map data.bridge) :=
  let anchor := inverts data.anchor data.anchor_marked
  ⟨anchor, bridgeInverse data F anchor (inverts data.left data.left_marked)⟩

end Squares

section Lift

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (view : Functor S C)
  (marked tested : ∀ {X Y}, C.Hom X Y → Prop) (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (strict : StrictLift view) (agrees : ∀ {X Y} (f : S.Hom X Y), marked (view.map f) ↔ weak f)

include strict in
private theorem reflects {A B : S.Obj} {first next : S.Hom A B} (same : view.map first = view.map next) : first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift same).trans (strict.recovers next))

include agrees in
private theorem liftMarked {A B : S.Obj} (f : C.Hom (view.obj A) (view.obj B)) (covered : marked f) :
    weak (strict.lift f) :=
  (agrees (strict.lift f)).mp ((strict.reads f).symm ▸ covered)

private theorem liftKeeps {A B : S.Obj} (f : C.Hom (view.obj A) (view.obj B)) (keep : tested f) :
    tested (view.map (strict.lift f)) := (strict.reads f).symm ▸ keep

private theorem canonicalLeft {H V X : S.Obj} (bridge : C.Hom (view.obj H) (view.obj V))
    (left : C.Hom (view.obj V) (view.obj X)) (anchor : C.Hom (view.obj H) (view.obj X))
    (triangle : C.thenDo bridge left = anchor) : S.thenDo (strict.lift bridge) (strict.lift left) = strict.lift anchor := by
  apply reflects view strict
  rw [view.map_comp, strict.reads, strict.reads, strict.reads, triangle]

private theorem canonicalRight {H V X Y : S.Obj} (bridge : C.Hom (view.obj H) (view.obj V))
    (right : C.Hom (view.obj V) (view.obj Y)) (anchor : C.Hom (view.obj H) (view.obj X)) (f : S.Hom X Y)
    (triangle : C.thenDo bridge right = C.thenDo anchor (view.map f)) :
    S.thenDo (strict.lift bridge) (strict.lift right) = S.thenDo (strict.lift anchor) f := by
  apply reflects view strict
  rw [view.map_comp, view.map_comp, strict.reads, strict.reads, strict.reads, triangle]

variable {X Y H V : S.Obj} (arrow : S.Hom X Y) {a v : C.Obj} (first : a = view.obj H) (second : v = view.obj V)
  (anchor : C.Hom a (view.obj X)) (left : C.Hom v (view.obj X)) (right : C.Hom v (view.obj Y))
  (bridge : C.Hom a v) (anchorMarked : marked anchor) (leftMarked : marked left)
  (anchorKeeps : tested anchor) (leftKeeps : tested left) (rightKeeps : tested right)
  (leftTriangle : C.thenDo bridge left = anchor) (rightTriangle : C.thenDo bridge right = C.thenDo anchor (view.map arrow))

include first second in
/-- Lift the entire strict graph factorization, including the two
    selected names of its intermediate objects. -/
def assemble : Squares weak (fun {_ _} f => tested (view.map f)) (H := H) (V := V) arrow := by
  subst a
  subst v
  exact ⟨strict.lift anchor, strict.lift left, strict.lift right, strict.lift bridge,
    liftMarked view marked weak strict agrees anchor anchorMarked,
    liftMarked view marked weak strict agrees left leftMarked,
    liftKeeps view tested strict anchor anchorKeeps, liftKeeps view tested strict left leftKeeps,
    liftKeeps view tested strict right rightKeeps, canonicalLeft view strict bridge left anchor leftTriangle,
    canonicalRight view strict bridge right anchor arrow rightTriangle⟩

include first second in
/-- A mark on the actual geometric right projection transfers to the
    same strictly lifted right arrow of the graph factorization. -/
theorem assemble_right_marked (covered : marked right) :
    weak (assemble view marked tested weak strict agrees arrow first second anchor left right bridge
      anchorMarked leftMarked anchorKeeps leftKeeps rightKeeps leftTriangle rightTriangle).right := by
  subst a
  subst v
  exact liftMarked view marked weak strict agrees right covered

end Lift
end
end NatCubical.Glue.Sections.SignatureLocalizedGraphSquares
