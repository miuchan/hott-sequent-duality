import CubicalSignatureNativeCheckedTorusOrdinalMatching
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalRoofBoundary

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDiagramMatching (Shape)
open SignatureNativeCheckedTorusOrdinalMatching (ordinal successor)
open SignatureNativeCheckedTorusSingleBranchMatching (Through OutgoingInitial)

universe u

noncomputable section

/-- The roof vertices and the two distinct fixed endpoint vertices. -/
abbrev Node (n : Nat) := Sum (ordinal.{u} n).Obj Bool

private def Allows (n : Nat) : Node.{u} n → Node.{u} n → Prop
  | .inl i, .inl j => i.down.val ≤ j.down.val
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a = b

private def Strict (n : Nat) : Node.{u} n → Node.{u} n → Prop
  | .inl i, .inl j => i.down.val < j.down.val
  | .inl _, .inr _ => True
  | .inr _, _ => False

private theorem allows_refl {n : Nat} (i : Node.{u} n) : Allows n i i := by
  cases i
  · exact Nat.le_refl _
  · rfl

private theorem allows_trans {n : Nat} {i j k : Node.{u} n} (first : Allows n i j) (next : Allows n j k) : Allows n i k := by
  cases i <;> cases j <;> cases k
  all_goals first
    | exact True.intro
    | exact False.elim first
    | exact False.elim next
    | exact Nat.le_trans first next
    | exact first.trans next

private theorem strict_allows {n : Nat} {i j : Node.{u} n} (edge : Strict n i j) : Allows n i j := by
  cases i <;> cases j
  all_goals first | exact Nat.le_of_lt edge | exact True.intro | exact False.elim edge

private theorem strict_trans {n : Nat} {i j k : Node.{u} n} (first : Strict n i j) (next : Strict n j k) : Strict n i k := by
  cases i <;> cases j <;> cases k
  all_goals first | exact True.intro | exact False.elim first | exact False.elim next | exact Nat.lt_trans first next

/-- Adjoin a distinct pair of endpoint targets to the finite ordinal.
    The arrows from roof nodes to each endpoint are the cone legs. -/
abbrev category (n : Nat) : SortCategory.{u+1,u+1} where
  Obj := Node.{u} n
  Hom i j := ULift.{u+1,0} (PLift (Allows n i j))
  id i := ⟨⟨allows_refl i⟩⟩
  thenDo f g := ⟨⟨allows_trans f.down.down g.down.down⟩⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def rank (n : Nat) : Node.{u} n → Nat
  | .inl i => n - i.down.val + 1
  | .inr _ => 0

private theorem lower {n : Nat} {i j : Node.{u} n} (edge : Strict n i j) : rank n j < rank n i := by
  cases i with
  | inr b => cases j <;> exact False.elim edge
  | inl a =>
    cases j with
    | inr b => exact Nat.zero_lt_succ _
    | inl b =>
      have grows : a.down.val < b.down.val := edge
      have limit := b.down.isLt
      change n - b.down.val + 1 < n - a.down.val + 1
      omega

/-- Every proper refinement or outer leg lowers the remaining rank. -/
def shape (n : Nat) : Shape (category.{u} n) where
  Node := Node.{u} n
  sort := id
  rank := rank n
  Edge i j := ULift.{u+1,0} (PLift (Strict n i j))
  arrow edge := ⟨⟨strict_allows edge.down.down⟩⟩
  compose first next := ⟨⟨strict_trans first.down.down next.down.down⟩⟩
  arrow_compose _ _ := Subsingleton.elim _ _
  descends edge := lower edge.down.down

variable (n : Nat)

def roofEdge {i j : (ordinal.{u} n).Obj} (before : i.down.val < j.down.val) :
    (shape.{u} n).Edge (.inl i) (.inl j) := ⟨⟨before⟩⟩

def leg (i : (ordinal.{u} n).Obj) (side : Bool) : (shape.{u} n).Edge (.inl i) (.inr side) := ⟨⟨True.intro⟩⟩

def step (i : (ordinal.{u} n).Obj) (before : i.down.val < n) :
    (shape.{u} n).Edge (.inl i) (.inl (successor n i before)) := roofEdge n (Nat.lt_succ_self i.down.val)

private theorem edge_eq {i j : (shape.{u} n).Node} (first next : (shape.{u} n).Edge i j) : first = next := by
  change ULift.{u+1,0} (PLift (Strict n i j)) at first next
  exact Subsingleton.elim first next

private def factor (i : (ordinal.{u} n).Obj) (before : i.down.val < n) {j : (shape.{u} n).Node}
    (edge : (shape.{u} n).Edge (.inl i) j) : Through (shape.{u} n) (step n i before) edge := by
  cases j with
  | inr side =>
    let next := leg n (successor n i before) side
    have eq : (shape.{u} n).compose (step n i before) next = edge := edge_eq n _ _
    exact eq ▸ Through.tail next
  | inl j =>
    by_cases same : successor n i before = j
    · subst j
      have eq : step n i before = edge := edge_eq n _ _
      exact eq ▸ Through.head
    · have grows : i.down.val < j.down.val := edge.down.down
      have different : i.down.val + 1 ≠ j.down.val := fun eq => same (congrArg ULift.up (Fin.ext eq))
      let next : (shape.{u} n).Edge (.inl (successor n i before)) (.inl j) := roofEdge n (by
        change i.down.val + 1 < j.down.val
        omega)
      have eq : (shape.{u} n).compose (step n i before) next = edge := edge_eq n _ _
      exact eq ▸ Through.tail next

/-- The adjacent branch factors every proper larger roof refinement
    and both outer legs. -/
def initial (i : (ordinal.{u} n).Obj) (before : i.down.val < n) : OutgoingInitial (shape.{u} n) (.inl i) where
  next := .inl (successor n i before)
  edge := step n i before
  factor := factor n i before
  identity := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _

/-- Hold the last roof and both endpoints fixed. -/
def boundary : (shape.{u} n).Node → Prop
  | .inl i => ¬ i.down.val < n
  | .inr _ => True

instance boundaryDecidable : DecidablePred (boundary.{u} n)
  | .inl i => inferInstanceAs (Decidable (¬ i.down.val < n))
  | .inr _ => isTrue True.intro

theorem boundary_closed {i j : (shape.{u} n).Node} (edge : (shape.{u} n).Edge i j) (hit : boundary n i) : boundary n j := by
  cases i <;> cases j
  · intro early
    exact hit (Nat.lt_trans (show Strict n _ _ from edge.down.down) early)
  · exact True.intro
  · exact False.elim edge.down.down
  · exact True.intro

theorem rank_bound (i : (shape.{u} n).Node) : (shape.{u} n).rank i < n+2 := by
  cases i
  · exact Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.sub_le _ _))
  · exact Nat.zero_lt_succ _

section Diagram

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)

variable {C : SortCategory.{u+1,u+1}} {X Y : C.Obj}
  {marked : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (roofs : Functor (ordinal.{u} n) (Cocycle.category marked X Y))

private def apex : (category.{u} n).Obj → C.Obj
  | .inl i => (roofs.obj i).apex
  | .inr false => X
  | .inr true => Y

private def edgeMap : ∀ {i j : Node.{u} n}, (category.{u} n).Hom i j → C.Hom (apex n roofs i) (apex n roofs j)
  | .inl _, .inl _, h => (roofs.map ⟨⟨h.down.down⟩⟩).value
  | .inl i, .inr false, _ => (roofs.obj i).left
  | .inl i, .inr true, _ => (roofs.obj i).right
  | .inr _, .inl _, h => False.elim h.down.down
  | .inr i, .inr j, h => by
    have same : i = j := h.down.down
    subst j
    exact C.id _

private theorem boundary_map_id (side : Bool) : edgeMap n roofs ((category.{u} n).id (.inr side)) = C.id _ := by
  cases side <;> rfl

/-- Forget the roof labels while retaining the actual two outer legs
    and all their original strict refinement triangles. -/
def augmented : Functor (category.{u} n) C where
  obj := apex n roofs
  map := edgeMap n roofs
  map_id i := by
    cases i with
    | inr side => exact boundary_map_id n roofs side
    | inl i => exact congrArg Cocycle.Refinement.value (roofs.map_id i)
  map_comp {i j k} first next := by
    cases i <;> cases j <;> cases k
    · exact congrArg Cocycle.Refinement.value (roofs.map_comp _ _)
    · rename_i side
      cases side
      · exact ((roofs.map ⟨⟨first.down.down⟩⟩).left).symm
      · exact ((roofs.map ⟨⟨first.down.down⟩⟩).right).symm
    · exact False.elim next.down.down
    · rename_i j k
      have same : j = k := next.down.down
      subst k
      cases j <;> exact (C.then_id _).symm
    · exact False.elim first.down.down
    · exact False.elim first.down.down
    · exact False.elim next.down.down
    · rename_i i j k
      have left : i = j := first.down.down
      have right : j = k := next.down.down
      subst i
      subst k
      cases j <;> exact (C.then_id _).symm

/-- The two endpoint coordinates are literally the original roof legs. -/
theorem left_reads (i : (ordinal.{u} n).Obj) :
    (augmented n roofs).map ((shape.{u} n).arrow (leg n i false)) = (roofs.obj i).left := rfl

theorem right_reads (i : (ordinal.{u} n).Obj) :
    (augmented n roofs).map ((shape.{u} n).arrow (leg n i true)) = (roofs.obj i).right := rfl

theorem refinement_reads {i j : (ordinal.{u} n).Obj} (proper : i.down.val < j.down.val) :
    (augmented n roofs).map ((shape.{u} n).arrow (roofEdge n proper)) =
      (roofs.map ((SignatureNativeCheckedTorusOrdinalMatching.ranked n).arrow ⟨⟨proper⟩⟩)).value := rfl

end Diagram
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalRoofBoundary
