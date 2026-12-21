import CubicalSignatureMarkedDiagramRows
import SyntacticCwFHammockRoofTripodCoherence

namespace SyntacticCwF.Hammock.DiagramHypercovers

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open OperationalHypercovers (Pullback HypercoverSystem Cocycle)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (detect)
open NatCubical.Glue.Sections.SignatureMarkedDiagramRows (Move)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (J : SortCategory.{u,u})
local infixr:70 " ≫ " => C.thenDo

private def all : Marking C := ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩
abbrev category := NatCubical.Glue.Sections.SignatureMarkedDiagramRows.category J (all (C := C))

theorem diagramExt {A B : (category (C := C) J).Obj} {f g : (category J).Hom A B}
    (same : ∀ j, f.component j = g.component j) : f = g := by
  cases f with
  | mk f _ =>
    cases g with
    | mk g _ =>
      cases f with
      | mk f _ =>
        cases g with
        | mk g _ =>
          cases funext same
          rfl

private theorem map_reads {A B D E F G : C.Obj}
    {f : C.Hom A B} {f' : C.Hom A D} {g : C.Hom B E} {g' : C.Hom D F}
    {r : C.Hom E G} {r' : C.Hom F G} {p : C.Hom B G} {q : C.Hom D G}
    (first : g ≫ r = p) (next : g' ≫ r' = q) (compare : f ≫ p = f' ≫ q) :
    (f ≫ g) ≫ r = (f' ≫ g') ≫ r' :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo f) first).trans
    (compare.trans ((congrArg (C.thenDo f') next.symm).trans (C.assoc _ _ _).symm)))

variable {J} {X Y Z : (category (C := C) J).Obj} (f : (category J).Hom X Z) (g : (category J).Hom Y Z)
  (point : ∀ i, Pullback (f.component i) (g.component i))

private theorem along_square {i j : J.Obj} (h : J.Hom i j) :
    ((point i).left ≫ X.map h) ≫ f.component j = ((point i).right ≫ Y.map h) ≫ g.component j :=
  map_reads (f.natural h) (g.natural h)
    ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.map h) (point i).square).trans (C.assoc _ _ _)))

private def along {i j : J.Obj} (h : J.Hom i j) : C.Hom (point i).apex (point j).apex :=
  (point j).lift _ _ (along_square f g point h)

private theorem along_left {i j : J.Obj} (h : J.Hom i j) : along f g point h ≫ (point j).left = (point i).left ≫ X.map h :=
  (point j).lift_left _ _ _
private theorem along_right {i j : J.Obj} (h : J.Hom i j) : along f g point h ≫ (point j).right = (point i).right ≫ Y.map h :=
  (point j).lift_right _ _ _

/-- Chosen pointwise pullbacks form a strict functor on the original
    indexing category even when its arrows preserve only the diagrams. -/
def diagram : Functor J C where
  obj i := (point i).apex
  map := along f g point
  map_id i := detect (point i)
    ((along_left f g point _).trans ((congrArg (C.thenDo (point i).left) (X.map_id i)).trans
      ((C.then_id _).trans (C.id_then _).symm)))
    ((along_right f g point _).trans ((congrArg (C.thenDo (point i).right) (Y.map_id i)).trans
      ((C.then_id _).trans (C.id_then _).symm)))
  map_comp {i j k} h h' := by
    apply detect (point k)
    · have reads := (C.assoc _ _ _).trans ((congrArg (C.thenDo (along f g point h)) (along_left f g point h')).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map h') (along_left f g point h)).trans (C.assoc _ _ _))))
      exact (along_left f g point _).trans ((congrArg (C.thenDo (point i).left) (X.map_comp h h')).trans reads.symm)
    · have reads := (C.assoc _ _ _).trans ((congrArg (C.thenDo (along f g point h)) (along_right f g point h')).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.map h') (along_right f g point h)).trans (C.assoc _ _ _))))
      exact (along_right f g point _).trans ((congrArg (C.thenDo (point i).right) (Y.map_comp h h')).trans reads.symm)

private def left : (category J).Hom (diagram f g point) X :=
  ⟨⟨fun i => (point i).left, along_left f g point⟩, fun _ => trivial⟩
private def right : (category J).Hom (diagram f g point) Y :=
  ⟨⟨fun i => (point i).right, along_right f g point⟩, fun _ => trivial⟩

private def lift {A : (category J).Obj} (p : (category J).Hom A X) (q : (category J).Hom A Y)
    (agrees : (category J).thenDo p f = (category J).thenDo q g) : (category J).Hom A (diagram f g point) where
  component i := (point i).lift (p.component i) (q.component i) (congrArg (fun m => m.component i) agrees)
  marked _ := trivial
  natural {i j} h := by
    apply detect (point j)
    · change (_ ≫ _) ≫ (point j).left = (_ ≫ _) ≫ (point j).left
      exact map_reads ((point j).lift_left _ _ _) (along_left f g point h)
        ((p.natural h).trans ((congrArg (· ≫ X.map h) ((point i).lift_left _ _ _).symm).trans
          (C.assoc _ _ _)))
    · change (_ ≫ _) ≫ (point j).right = (_ ≫ _) ≫ (point j).right
      exact map_reads ((point j).lift_right _ _ _) (along_right f g point h)
        ((q.natural h).trans ((congrArg (· ≫ Y.map h) ((point i).lift_right _ _ _).symm).trans
          (C.assoc _ _ _)))

/-- The actual categorical pullback in the full category of diagrams
    and strict natural transformations. Its two arrows read the
    original pointwise projections in every row. -/
def pullback : Pullback f g where
  apex := diagram f g point
  left := left f g point
  right := right f g point
  square := diagramExt J (fun i => (point i).square)
  lift p q agrees := lift f g point p q agrees
  lift_left _ _ _ := diagramExt J (fun i => (point i).lift_left _ _ _)
  lift_right _ _ _ := diagramExt J (fun i => (point i).lift_right _ _ _)
  unique _ _ agrees map first next := diagramExt J fun i =>
    (point i).unique _ _ (congrArg (fun m => m.component i) agrees) (map.component i)
      (congrArg (fun m => m.component i) first) (congrArg (fun m => m.component i) next)

variable (W : ∀ {A B : C.Obj}, C.Hom A B → Prop)
abbrev pointwise {A B : (category (C := C) J).Obj} (f : (category J).Hom A B) := ∀ i, W (f.component i)

/-- Pointwise hypercovers can be chosen on the full strict diagram
    category, with the original chosen pullbacks at every object. -/
def system (covers : HypercoverSystem (D := C) W) : HypercoverSystem (D := category (C := C) J) (pointwise W) where
  identities A i := covers.identities (A.obj i)
  composition f g i := covers.composition (f i) (g i)
  isomorphisms {A B f} inv i := by
    obtain ⟨inv⟩ := inv
    exact covers.isomorphisms ⟨⟨inv.inv.component i, congrArg (fun m => m.component i) inv.forward_inv,
      congrArg (fun m => m.component i) inv.inv_forward⟩⟩
  baseChange f g mark :=
    ⟨pullback f g (fun i => (covers.baseChange (f.component i) (g.component i) (mark i)).val),
      fun i => (covers.baseChange (f.component i) (g.component i) (mark i)).property⟩


/-- Restrict a diagram and its strict natural maps along the original
    index map. This includes every ordinal restriction of a column. -/
def restrict {I : SortCategory.{u,u}} (shape : Functor I J) :
    Functor (category (C := C) J) (category (C := C) I) :=
  NatCubical.Glue.Sections.SignatureMarkedDiagramRows.restrict J (all (C := C)) shape

private abbrev restrictArrow {I : SortCategory.{u,u}} (shape : Functor I J)
    {A B : (category (C := C) J).Obj} (h : (category J).Hom A B) := (restrict shape).map h

/-- The chosen pullback diagram and its two projections commute
    strictly with change of the original indexing diagram. -/
theorem pullback_apex_restrict {I : SortCategory.{u,u}} (shape : Functor I J) :
    (restrict shape).obj (pullback f g point).apex =
      (pullback (restrictArrow shape f) (restrictArrow shape g) (fun i => point (shape.obj i))).apex := rfl

theorem pullback_left_restrict {I : SortCategory.{u,u}} (shape : Functor I J) :
    (restrict shape).map (pullback f g point).left =
      (pullback (restrictArrow shape f) (restrictArrow shape g) (fun i => point (shape.obj i))).left := rfl

theorem pullback_right_restrict {I : SortCategory.{u,u}} (shape : Functor I J) :
    (restrict shape).map (pullback f g point).right =
      (pullback (restrictArrow shape f) (restrictArrow shape g) (fun i => point (shape.obj i))).right := rfl

section Reassociation

open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose reassociate)
variable (covers : HypercoverSystem (D := C) W) {T : (category (C := C) J).Obj}
  (a : Cocycle (pointwise W) X Y) (b : Cocycle (pointwise W) Y Z) (c : Cocycle (pointwise W) Z T)

/-- Read a literal row of a moving roof, including its pointwise mark. -/
def atRow {A B : (category (C := C) J).Obj} (i : J.Obj) (roof : Cocycle (pointwise W) A B) : Cocycle W (A.obj i) (B.obj i) :=
  ⟨roof.apex.obj i, roof.left.component i, roof.right.component i, roof.cover i⟩

theorem compose_atRow (i : J.Obj) : atRow W i (compose (system W covers) a b) =
    compose covers (atRow W i a) (atRow W i b) := rfl

/-- The single natural associator for the moving pullback roofs is
    exactly the original associator in every row of every diagram. -/
theorem reassociate_atRow (i : J.Obj) :
    (reassociate (system W covers) a b c).value.component i =
      (reassociate covers (atRow W i a) (atRow W i b) (atRow W i c)).value := rfl

end Reassociation

end
end SyntacticCwF.Hammock.DiagramHypercovers
