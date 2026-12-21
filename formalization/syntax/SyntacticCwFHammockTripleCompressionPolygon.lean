import SyntacticCwFHammockSixColumnDiagrams
import SyntacticCwFHammockRoofTripodCoherence

namespace SyntacticCwF.Hammock.TripleCompressionPolygon

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose reassociate leftTripod rightTripod)
open SixColumnDiagrams (Row Move)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V : Marking C) (covers : HypercoverSystem (D := C) V.weak)
  {A B D E : C.Obj} (a : Cocycle V.weak A B) (b : Cocycle V.weak B D) (c : Cocycle V.weak D E)
local infixr:70 " ≫ " => C.thenDo

private abbrev AB := compose covers a b
private abbrev BC := compose covers b c
private abbrev P := pair covers a b
private abbrev Q := pair covers b c
private abbrev L := pair covers (AB V covers a b) c
private abbrev R := pair covers a (BC V covers b c)
private abbrev assoc := (reassociate covers a b c).value
private abbrev leftToBC := assoc V covers a b c ≫ (R V covers a b c).right

private theorem assoc_first : assoc V covers a b c ≫ (R V covers a b c).left =
    (L V covers a b c).left ≫ (P V covers a b).left :=
  ((RoofTripodCoherence.chosen a b c (RoofTripodCoherence.left covers a b c)
    (RoofTripodCoherence.right covers a b c)).property.first)

private theorem assoc_second : leftToBC V covers a b c ≫ (Q V covers b c).left =
    (L V covers a b c).left ≫ (P V covers a b).right :=
  (C.assoc _ _ _).trans ((RoofTripodCoherence.chosen a b c (RoofTripodCoherence.left covers a b c)
    (RoofTripodCoherence.right covers a b c)).property.middle)

private theorem assoc_third : leftToBC V covers a b c ≫ (Q V covers b c).right = (L V covers a b c).right :=
  (C.assoc _ _ _).trans ((RoofTripodCoherence.chosen a b c (RoofTripodCoherence.left covers a b c)
    (RoofTripodCoherence.right covers a b c)).property.last)

/-- Three untouched roofs in their literal six-column shape. -/
def split : Row V A E := ⟨a.apex, B, b.apex, D, c.apex, a.left, a.right, b.left, b.right, c.left, c.right,
  a.cover, b.cover, c.cover⟩

/-- Only the first seam has been collapsed. It is padded with the
    literal identity on the second apex. -/
def collapsed12 : Row V A E := ⟨(P V covers a b).apex, b.apex, b.apex, D, c.apex,
  (AB V covers a b).left, (P V covers a b).right, C.id _, b.right, c.left, c.right,
  (AB V covers a b).cover, V.identity _, c.cover⟩

/-- Only the second seam has been collapsed and padded. -/
def collapsed23 : Row V A E := ⟨a.apex, B, (Q V covers b c).apex, c.apex, c.apex,
  a.left, a.right, (BC V covers b c).left, (Q V covers b c).right, C.id _, c.right,
  a.cover, (BC V covers b c).cover, V.identity _⟩

/-- The fully compressed left bracketing, keeping all three
    coordinates and both identity backward seams. -/
def fullLeft : Row V A E := ⟨(L V covers a b c).apex, (Q V covers b c).apex, (Q V covers b c).apex, c.apex, c.apex,
  (compose covers (AB V covers a b) c).left, leftToBC V covers a b c, C.id _, (Q V covers b c).right, C.id _, c.right,
  (compose covers (AB V covers a b) c).cover, V.identity _, V.identity _⟩

/-- The fully compressed right bracketing, with the same two seams. -/
def fullRight : Row V A E := ⟨(R V covers a b c).apex, (Q V covers b c).apex, (Q V covers b c).apex, c.apex, c.apex,
  (compose covers a (BC V covers b c)).left, (R V covers a b c).right, C.id _, (Q V covers b c).right, C.id _, c.right,
  (compose covers a (BC V covers b c)).cover, V.identity _, V.identity _⟩

/-- The actual pullback associator, padded by identity components. -/
def rotate : Move (fullLeft V covers a b c) (fullRight V covers a b c) :=
  ⟨assoc V covers a b c, C.id _, C.id _, C.id _, C.id _, (reassociate covers a b c).left,
    (C.then_id _).symm, rfl, (C.id_then _).trans (C.then_id _).symm, rfl, C.id_then _⟩

/-- Restore the right seam while the left seam remains collapsed.
    This uses the original left-parenthesized pullback projection. -/
def leftEdge : Move (fullLeft V covers a b c) (collapsed12 V covers a b c) :=
  ⟨(L V covers a b c).left, (Q V covers b c).left, (Q V covers b c).left, c.left, C.id _, rfl,
    (assoc_second V covers a b c).symm, (C.then_id _).trans (C.id_then _).symm, (Q V covers b c).square,
    (C.id_then _).trans (C.id_then _).symm, C.id_then _⟩

/-- Restore the left seam while the right seam remains collapsed. -/
def rightEdge : Move (fullRight V covers a b c) (collapsed23 V covers a b c) :=
  ⟨(R V covers a b c).left, (BC V covers b c).left, C.id _, C.id _, C.id _, rfl,
    (R V covers a b c).square, rfl, (C.id_then _).trans (C.then_id _).symm, rfl, C.id_then _⟩

/-- Restore the first seam with the third roof untouched. -/
def finishLeft : Move (collapsed12 V covers a b c) (split V a b c) :=
  ⟨(P V covers a b).left, b.left, C.id _, C.id _, C.id _, rfl,
    (P V covers a b).square, (C.id_then _).trans (C.id_then _).symm,
    (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm, C.id_then _⟩

/-- Restore the second seam with the first roof untouched. -/
def finishRight : Move (collapsed23 V covers a b c) (split V a b c) :=
  ⟨C.id _, C.id _, (Q V covers b c).left, c.left, C.id _, C.id_then _,
    (C.id_then _).trans (C.then_id _).symm, (C.then_id _).symm, (Q V covers b c).square,
    (C.id_then _).trans (C.id_then _).symm, C.id_then _⟩

/-- The pentagon bounding the two overlapping compression schedules
    commutes on the literal padded six-column words. The leftmost
    equality is the common first coordinate of the full pullbacks. -/
theorem commutes :
    (SixColumnDiagrams.category V A E).thenDo (leftEdge V covers a b c) (finishLeft V covers a b c) =
    (SixColumnDiagrams.category V A E).thenDo (rotate V covers a b c)
      ((SixColumnDiagrams.category V A E).thenDo (rightEdge V covers a b c) (finishRight V covers a b c)) := by
  apply Move.ext
  · exact (assoc_first V covers a b c).symm.trans (congrArg (C.thenDo (assoc V covers a b c)) (C.then_id _).symm)
  · exact ((congrArg (C.thenDo (C.id _)) (C.then_id _)).trans (C.id_then _)).symm
  · exact (C.then_id _).trans ((C.id_then _).trans (C.id_then _)).symm
  · exact (C.then_id _).trans ((C.id_then _).trans (C.id_then _)).symm
  · exact (C.id_then _).symm



/-- Dropping the padded first seam at the left endpoint reads the
    original outer pullback's right projection. -/
theorem fullLeft_forward : (fullLeft V covers a b c).across ≫ (fullLeft V covers a b c).onward =
    (pair covers (compose covers a b) c).right :=
  assoc_third V covers a b c

/-- Dropping the same seam at the other endpoint reads the original
    composed first roof's return. -/
theorem collapsed12_forward : (collapsed12 V covers a b c).across ≫ (collapsed12 V covers a b c).onward =
    (compose covers a b).right := rfl

/-- Dropping the padded second seam reads the composed second roof's
    return at both ends of the right comparison. -/
theorem fullRight_return : (fullRight V covers a b c).onward ≫ (fullRight V covers a b c).after =
    (compose covers b c).right := rfl

theorem collapsed23_return : (collapsed23 V covers a b c).onward ≫ (collapsed23 V covers a b c).after =
    (compose covers b c).right := rfl

inductive Stage
  | fullLeft | fullRight | collapsed12 | collapsed23 | split
  deriving DecidableEq

def reaches : Stage → Stage → Bool
  | .fullLeft, _ => true
  | .fullRight, .fullRight | .fullRight, .collapsed23 | .fullRight, .split => true
  | .collapsed12, .collapsed12 | .collapsed12, .split => true
  | .collapsed23, .collapsed23 | .collapsed23, .split => true
  | .split, .split => true
  | _, _ => false

/-- The pentagon with both overlapping reduction schedules, including
    their common composite as one strict diagonal. -/
def stages : SortCategory.{u,u} where
  Obj := ULift Stage
  Hom a b := ULift (PLift (reaches a.down b.down = true))
  id a := ⟨⟨by cases a.down <;> rfl⟩⟩
  thenDo {a b c} f g := ⟨⟨by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    have first := f.down.down
    have next := g.down.down
    cases a <;> cases b <;> cases c <;> simp only [reaches] at first next ⊢ <;> contradiction⟩⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private abbrev Words := SixColumnDiagrams.category V A E

def stageRow : Stage → (Words V (A := A) (E := E)).Obj
  | .fullLeft => fullLeft V covers a b c
  | .fullRight => fullRight V covers a b c
  | .collapsed12 => collapsed12 V covers a b c
  | .collapsed23 => collapsed23 V covers a b c
  | .split => split V a b c

private def stageArrow : ∀ {i j : Stage}, reaches i j = true →
    (Words V (A := A) (E := E)).Hom (stageRow V covers a b c i) (stageRow V covers a b c j)
  | .fullLeft, .fullLeft, _ => (Words V).id _
  | .fullLeft, .fullRight, _ => rotate V covers a b c
  | .fullLeft, .collapsed12, _ => leftEdge V covers a b c
  | .fullLeft, .collapsed23, _ => (Words V).thenDo (rotate V covers a b c) (rightEdge V covers a b c)
  | .fullLeft, .split, _ => (Words V).thenDo (leftEdge V covers a b c) (finishLeft V covers a b c)
  | .fullRight, .fullRight, _ => (Words V).id _
  | .fullRight, .collapsed23, _ => rightEdge V covers a b c
  | .fullRight, .split, _ => (Words V).thenDo (rightEdge V covers a b c) (finishRight V covers a b c)
  | .collapsed12, .collapsed12, _ => (Words V).id _
  | .collapsed12, .split, _ => finishLeft V covers a b c
  | .collapsed23, .collapsed23, _ => (Words V).id _
  | .collapsed23, .split, _ => finishRight V covers a b c
  | .split, .split, _ => (Words V).id _

/-- The five actual padded words and all strict comparison diagonals
    form a functor. Its nerve supplies three triangles of overlap. -/
def polygon : Functor stages.{u} (Words V (A := A) (E := E)) where
  obj i := stageRow V covers a b c i.down
  map f := stageArrow V covers a b c f.down.down
  map_id i := by
    obtain ⟨i⟩ := i
    cases i <;> rfl
  map_comp {i j k} f g := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨k⟩ := k
    have first := f.down.down
    have next := g.down.down
    cases i <;> cases j <;> cases k <;> simp only [reaches] at first next
    all_goals first
    | contradiction
    | rfl
    | exact ((Words V).id_then _).symm
    | exact ((Words V).then_id _).symm
    | exact commutes V covers a b c
    | exact (commutes V covers a b c).trans ((Words V).assoc _ _ _).symm

/-- Every finite chain of comparisons, including the three nontrivial
    triangles, renders all of the strict six-column maps at once. -/
def simplex {n : Nat} (selected : Nerve.Simplex stages.{u} n) :
    Nerve.Simplex (Words V (A := A) (E := E)) n :=
  Nerve.map (polygon V covers a b c) selected

theorem simplex_restrict {m n : Nat} (selected : Nerve.Simplex stages.{u} n) (shape : Nerve.OrdinalMap m n) :
    Nerve.restrict (simplex V covers a b c selected) shape = simplex V covers a b c (Nerve.restrict selected shape) := rfl


private theorem firstProjectionMarked {X Y Z : C.Obj} (a : Cocycle V.weak X Y) (b : Cocycle V.weak Y Z) :
    V.weak (pair covers a b).left := (covers.baseChange a.right b.left b.cover).property

private theorem assocMarked : V.weak (assoc V covers a b c) := by
  let l := RoofTripodCoherence.left covers a b c
  let r := RoofTripodCoherence.right covers a b c
  let cat := RoofTripodCoherence.category a b c
  let f := RoofTripodCoherence.chosen a b c l r
  let g := RoofTripodCoherence.chosen a b c r l
  have first : cat.thenDo f g = cat.id l := RoofTripodCoherence.unique a b c _ _
  have next : cat.thenDo g f = cat.id r := RoofTripodCoherence.unique a b c _ _
  exact covers.isomorphisms ⟨⟨g.val, congrArg Subtype.val first, congrArg Subtype.val next⟩⟩

private theorem rotate_marked : SixColumnDiagrams.Marked V A E V (rotate V covers a b c) :=
  ⟨assocMarked V covers a b c, V.identity _, V.identity _, V.identity _, V.identity _⟩
private theorem leftEdge_marked : SixColumnDiagrams.Marked V A E V (leftEdge V covers a b c) :=
  ⟨firstProjectionMarked V covers (AB V covers a b) c, firstProjectionMarked V covers b c,
    firstProjectionMarked V covers b c, c.cover, V.identity _⟩
private theorem rightEdge_marked : SixColumnDiagrams.Marked V A E V (rightEdge V covers a b c) :=
  ⟨firstProjectionMarked V covers a (BC V covers b c), (BC V covers b c).cover,
    V.identity _, V.identity _, V.identity _⟩
private theorem finishLeft_marked : SixColumnDiagrams.Marked V A E V (finishLeft V covers a b c) :=
  ⟨firstProjectionMarked V covers a b, b.cover, V.identity _, V.identity _, V.identity _⟩
private theorem finishRight_marked : SixColumnDiagrams.Marked V A E V (finishRight V covers a b c) :=
  ⟨V.identity _, V.identity _, firstProjectionMarked V covers b c, c.cover, V.identity _⟩

/-- Every interior arrow of every diagonal and side of the polygon
    carries the original stronger mark. -/
theorem polygon_marked {i j : stages.{u}.Obj} (f : stages.{u}.Hom i j) :
    SixColumnDiagrams.Marked V A E V ((polygon V covers a b c).map f) := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  have reach := f.down.down
  cases i <;> cases j <;> simp only [reaches] at reach
  all_goals first
  | contradiction
  | exact SixColumnDiagrams.marked_id V A E V _
  | exact rotate_marked V covers a b c
  | exact leftEdge_marked V covers a b c
  | exact rightEdge_marked V covers a b c
  | exact finishLeft_marked V covers a b c
  | exact finishRight_marked V covers a b c
  | exact SixColumnDiagrams.marked_comp V A E V (rotate_marked V covers a b c) (rightEdge_marked V covers a b c)
  | exact SixColumnDiagrams.marked_comp V A E V (leftEdge_marked V covers a b c) (finishLeft_marked V covers a b c)
  | exact SixColumnDiagrams.marked_comp V A E V (rightEdge_marked V covers a b c) (finishRight_marked V covers a b c)

end
end SyntacticCwF.Hammock.TripleCompressionPolygon
