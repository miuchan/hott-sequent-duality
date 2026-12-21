import CubicalSignatureBisimplicialSkeletalAttachment

namespace NatCubical.Glue.Sections.SignatureBisimplicialDiagonalRightAdjoint

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureBisimplicialSkeletalAttachment (external)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)

universe u

section Cells

/-- The diagonal of the two actual external representables is the
    product of the two standard simplices, with both ordinal maps. -/
abbrev cell (p q : Nat) : Simplicial.{u} := (external
  (SignatureBisimplicialSkeletalAttachment.representable p) (SignatureBisimplicialSkeletalAttachment.representable q)).diagonal

def cellMap {p q p' q' : Nat} (outer : OrdinalMap p p') (inner : OrdinalMap q q') :
    Simplicial.Map (cell.{u} p q) (cell p' q') where
  apply pair := (⟨pair.1.down.comp outer⟩, ⟨pair.2.down.comp inner⟩)
  natural _ _ := rfl

private def rowOf (Y : Simplicial.{u}) (p : Nat) : Simplicial.{u} where
  grade q := Simplicial.Map (cell p q) Y
  restrict a point := (cellMap (OrdinalMap.identity p) a).thenMap point
  ident _ := Simplicial.Map.ext fun _ => rfl
  comp _ _ _ := Simplicial.Map.ext fun _ => rfl

/-- The right diagonal object has genuine simplicial maps out of the
    corresponding product simplex, in both independent degrees. -/
def right (Y : Simplicial.{u}) : Bisimplicial.{u} where
  row := rowOf Y
  restrict a := ⟨fun {q} point => (cellMap a (OrdinalMap.identity q)).thenMap point,
    fun _ _ => Simplicial.Map.ext fun _ => rfl⟩
  ident _ := Simplicial.Map.ext fun _ => Simplicial.Map.ext fun _ => rfl
  comp _ _ := Simplicial.Map.ext fun _ => Simplicial.Map.ext fun _ => rfl

def rightMap {Y Z : Simplicial.{u}} (map : Simplicial.Map Y Z) : Bisimplicial.Map (right Y) (right Z) where
  row _ := ⟨fun point => point.thenMap map, fun _ _ => Simplicial.Map.ext fun _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => Simplicial.Map.ext fun _ => rfl

end Cells

section Transpose

variable {X : Bisimplicial.{u}} {p q : Nat}

private def evaluate {n : Nat} (point : (X.row p).grade q) (outer : OrdinalMap n p) (inner : OrdinalMap n q) :
    X.diagonal.grade n :=
  (X.row n).restrict inner ((X.restrict outer).apply point)

/-- Sample a bisimplex along independent outer and inner ordinal
    maps, giving a genuine simplicial map into its diagonal. -/
def evaluateCell (point : (X.row p).grade q) : Simplicial.Map (cell p q) X.diagonal where
  apply pair := evaluate point pair.1.down pair.2.down
  natural {m n} shape pair := by
    let outer := pair.1.down
    let inner := pair.2.down
    let after := (X.restrict outer).apply point
    have outside : (X.restrict shape).apply after = (X.restrict (shape.comp outer)).apply point :=
      congrArg (fun map : Simplicial.Map (X.row p) (X.row m) => map.apply point) (X.comp shape outer)
    change (X.row m).restrict (shape.comp inner) ((X.restrict (shape.comp outer)).apply point) =
      (X.row m).restrict shape ((X.restrict shape).apply ((X.row n).restrict inner after))
    exact (congrArg ((X.row m).restrict (shape.comp inner)) outside).symm.trans
      (((X.row m).comp shape inner ((X.restrict shape).apply after)).symm.trans
        (congrArg ((X.row m).restrict shape) ((X.restrict shape).natural inner after).symm))

theorem evaluateCell_inner {q' : Nat} (shape : OrdinalMap q' q) (point : (X.row p).grade q) :
    evaluateCell ((X.row p).restrict shape point) = (cellMap (OrdinalMap.identity p) shape).thenMap (evaluateCell point) := by
  apply Simplicial.Map.ext
  intro n pair
  change (X.row n).restrict pair.2.down ((X.restrict pair.1.down).apply ((X.row p).restrict shape point)) =
    (X.row n).restrict (pair.2.down.comp shape) ((X.restrict pair.1.down).apply point)
  exact (congrArg ((X.row n).restrict pair.2.down) ((X.restrict pair.1.down).natural shape point)).trans
    ((X.row n).comp pair.2.down shape ((X.restrict pair.1.down).apply point))

theorem evaluateCell_outer {p' : Nat} (shape : OrdinalMap p' p) (point : (X.row p).grade q) :
    evaluateCell ((X.restrict shape).apply point) = (cellMap shape (OrdinalMap.identity q)).thenMap (evaluateCell point) := by
  apply Simplicial.Map.ext
  intro n pair
  change (X.row n).restrict pair.2.down ((X.restrict pair.1.down).apply ((X.restrict shape).apply point)) =
    (X.row n).restrict pair.2.down ((X.restrict (pair.1.down.comp shape)).apply point)
  exact congrArg (fun map : Simplicial.Map (X.row p) (X.row n) => (X.row n).restrict pair.2.down (map.apply point))
    (X.comp pair.1.down shape)

variable {Y : Simplicial.{u}}

private theorem append {A B C D : Simplicial.{u}} (f : Simplicial.Map A B) (g : Simplicial.Map B C) (h : Simplicial.Map C D) :
    (f.thenMap g).thenMap h = f.thenMap (g.thenMap h) := rfl

/-- Name a map out of the diagonal by its samples on all product
    simplices, retaining the two complete ordinal restrictions. -/
def curry (map : Simplicial.Map X.diagonal Y) : Bisimplicial.Map X (right Y) where
  row _ := ⟨fun point => (evaluateCell point).thenMap map, fun shape point =>
    (congrArg (·.thenMap map) (evaluateCell_inner shape point)).trans (append _ _ _)⟩
  natural shape := Simplicial.Map.ext fun point =>
    (congrArg (·.thenMap map) (evaluateCell_outer shape point)).trans (append _ _ _)

private theorem read_outer (map : Bisimplicial.Map X (right Y)) {p' : Nat} (outer : OrdinalMap p' p)
    (point : (X.row p).grade q) : (map.row p').apply ((X.restrict outer).apply point) =
    (cellMap outer (OrdinalMap.identity q)).thenMap ((map.row p).apply point) :=
  congrArg (fun route : Simplicial.Map (X.row p) ((right Y).row p') => route.apply point) (map.natural outer)

private theorem read_inner (map : Bisimplicial.Map X (right Y)) {q' : Nat} (inner : OrdinalMap q' q)
    (point : (X.row p).grade q) : (map.row p).apply ((X.row p).restrict inner point) =
    (cellMap (OrdinalMap.identity p) inner).thenMap ((map.row p).apply point) :=
  (map.row p).natural inner point

private abbrev identityCell (n : Nat) : (cell.{u} n n).grade n := ⟨⟨OrdinalMap.identity n⟩, ⟨OrdinalMap.identity n⟩⟩

/-- Reading the identity cell after two actual ordinal restrictions
    samples the full named map at precisely those two ordinal maps. -/
theorem read_cell (map : Bisimplicial.Map X (right Y)) {n : Nat} (point : (X.row p).grade q)
    (outer : OrdinalMap n p) (inner : OrdinalMap n q) :
    ((map.row n).apply (evaluate point outer inner)).apply (identityCell n) =
      ((map.row p).apply point).apply (⟨outer⟩, ⟨inner⟩) := by
  exact (congrArg (fun route : Simplicial.Map (cell n n) Y => route.apply (identityCell n))
    (read_inner map inner ((X.restrict outer).apply point))).trans
      (congrArg (fun route : Simplicial.Map (cell n q) Y => route.apply (⟨OrdinalMap.identity n⟩, ⟨inner⟩))
        (read_outer map outer point))

/-- The diagonal reads each named product-simplex map at the pair of
    identities. Simplicial substitution follows from its two reads. -/
def uncurry (map : Bisimplicial.Map X (right Y)) : Simplicial.Map X.diagonal Y where
  apply {n} point := ((map.row n).apply point).apply (identityCell n)
  natural {_m n} shape point := (read_cell map point shape shape).trans
    (((map.row n).apply point).natural shape (identityCell n))

theorem uncurry_curry (map : Simplicial.Map X.diagonal Y) : uncurry (curry map) = map := by
  apply Simplicial.Map.ext
  intro n point
  change map.apply ((X.row n).restrict (OrdinalMap.identity n) ((X.restrict (OrdinalMap.identity n)).apply point)) = _
  have outside := congrArg (fun move : Simplicial.Map (X.row n) (X.row n) => move.apply point) (X.ident n)
  exact congrArg map.apply ((congrArg ((X.row n).restrict (OrdinalMap.identity n)) outside).trans ((X.row n).ident point))

private theorem maps_ext {W Z : Bisimplicial.{u}} {f g : Bisimplicial.Map W Z} (reads : ∀ n, f.row n = g.row n) : f = g := by
  cases f with
  | mk f _ =>
    cases g with
    | mk g _ =>
      have same : f = g := funext reads
      cases same
      rfl

theorem curry_uncurry (map : Bisimplicial.Map X (right Y)) : curry (uncurry map) = map := by
  apply maps_ext
  intro p
  apply Simplicial.Map.ext
  intro q point
  apply Simplicial.Map.ext
  intro n pair
  exact read_cell map point pair.1.down pair.2.down

end Transpose

section Naturality

variable {W X X' : Bisimplicial.{u}} {Y Z : Simplicial.{u}}

/-- Composition of the actual row maps of two bisimplicial maps. -/
def compose (first : Bisimplicial.Map W X) (next : Bisimplicial.Map X X') : Bisimplicial.Map W X' where
  row n := (first.row n).thenMap (next.row n)
  natural {m n} shape :=
    (congrArg (·.thenMap (next.row m)) (first.natural shape)).trans
      (congrArg (first.row n).thenMap (next.natural shape))

theorem compose_diagonal (first : Bisimplicial.Map W X) (next : Bisimplicial.Map X X') :
    (compose first next).diagonal = first.diagonal.thenMap next.diagonal :=
  Simplicial.Map.ext fun _ => rfl

private theorem evaluate_natural {p q n : Nat} (step : Bisimplicial.Map W X)
    (point : (W.row p).grade q) (outer : OrdinalMap n p) (inner : OrdinalMap n q) :
    step.diagonal.apply (evaluate point outer inner) = evaluate ((step.row p).apply point) outer inner :=
  ((step.row n).natural inner ((W.restrict outer).apply point)).trans
    (congrArg ((X.row n).restrict inner)
      (congrArg (fun map : Simplicial.Map (W.row p) (X.row n) => map.apply point) (step.natural outer)))

/-- The named maps in the adjunction restrict along an actual source
    map before or after reading its diagonal. -/
theorem curry_precompose (step : Bisimplicial.Map W X) (map : Simplicial.Map X.diagonal Y) :
    curry (step.diagonal.thenMap map) = compose step (curry map) := by
  apply maps_ext
  intro p
  apply Simplicial.Map.ext
  intro q point
  apply Simplicial.Map.ext
  intro n pair
  exact congrArg map.apply (evaluate_natural step point pair.1.down pair.2.down)

theorem curry_postcompose (map : Simplicial.Map X.diagonal Y) (after : Simplicial.Map Y Z) :
    curry (map.thenMap after) = compose (curry map) (rightMap after) :=
  maps_ext fun _ => Simplicial.Map.ext fun _ => Simplicial.Map.ext fun _ => rfl

theorem uncurry_precompose (step : Bisimplicial.Map W X) (map : Bisimplicial.Map X (right Y)) :
    uncurry (compose step map) = step.diagonal.thenMap (uncurry map) :=
  Simplicial.Map.ext fun _ => rfl

theorem uncurry_postcompose (map : Bisimplicial.Map X (right Y)) (after : Simplicial.Map Y Z) :
    uncurry (compose map (rightMap after)) = (uncurry map).thenMap after :=
  Simplicial.Map.ext fun _ => rfl

end Naturality

end NatCubical.Glue.Sections.SignatureBisimplicialDiagonalRightAdjoint
