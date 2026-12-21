import CubicalSignatureNativeCheckedTorusSingleBranchMatching
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofDiagramBoundary

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureNativeCheckedTorusSingleBranchMatching (Through OutgoingInitial)

universe u

section Category

variable (J : SortCategory.{u+1,u+1})

/-- Ordinary arrows after adjoining the two endpoint targets. -/
inductive Hom : Sum J.Obj Bool → Sum J.Obj Bool → Type (u+1)
  | old {A B : J.Obj} : J.Hom A B → Hom (.inl A) (.inl B)
  | leg {A : J.Obj} (side : Bool) : Hom (.inl A) (.inr side)
  | endpoint (side : Bool) : Hom (.inr side) (.inr side)

private def ident : (i : Sum J.Obj Bool) → Hom J i i
  | .inl i => .old (J.id i)
  | .inr side => .endpoint side

private def comp : {i j k : Sum J.Obj Bool} → Hom J i j → Hom J j k → Hom J i k
  | _, _, _, .old first, .old next => .old (J.thenDo first next)
  | _, _, _, .old _, .leg side => .leg side
  | _, _, _, .leg side, .endpoint _ => .leg side
  | _, _, _, .endpoint side, .endpoint _ => .endpoint side

/-- The original index category with both outer targets adjoined. -/
def category : SortCategory.{u+1,u+1} where
  Obj := Sum J.Obj Bool
  Hom := Hom J
  id := ident J
  thenDo := comp J
  id_then f := by
    cases f
    · exact congrArg Hom.old (J.id_then _)
    · rfl
    · rfl
  then_id f := by
    cases f
    · exact congrArg Hom.old (J.then_id _)
    · rfl
    · rfl
  assoc f g h := by
    cases f <;> cases g <;> cases h
    · exact congrArg Hom.old (J.assoc _ _ _)
    all_goals rfl

end Category

section Ranked

variable {J : SortCategory.{u+1,u+1}} (source : Shape J)

/-- All proper old arrows and the two new outer legs. -/
inductive Edge : Sum source.Node Bool → Sum source.Node Bool → Type (u+1)
  | old {i j : source.Node} : source.Edge i j → Edge (.inl i) (.inl j)
  | leg {i : source.Node} (side : Bool) : Edge (.inl i) (.inr side)

private def sort : Sum source.Node Bool → (category J).Obj
  | .inl i => .inl (source.sort i)
  | .inr side => .inr side

private def rank : Sum source.Node Bool → Nat
  | .inl i => source.rank i + 1
  | .inr _ => 0

private def arrow {i j : Sum source.Node Bool} : Edge source i j → (category J).Hom (sort source i) (sort source j)
  | .old edge => .old (source.arrow edge)
  | .leg side => .leg side

private def compose {i j k : Sum source.Node Bool} : Edge source i j → Edge source j k → Edge source i k
  | .old first, .old next => .old (source.compose first next)
  | .old _, .leg side => .leg side

/-- The proper augmented shape remains inverse and bounded. -/
def shape : Shape (category J) where
  Node := Sum source.Node Bool
  sort := sort source
  rank := rank source
  Edge := Edge source
  arrow := arrow source
  compose := compose source
  arrow_compose first next := by
    cases first <;> cases next
    · exact congrArg Hom.old (source.arrow_compose _ _)
    · rfl
  descends edge := by
    cases edge with
    | old f => exact Nat.succ_lt_succ (source.descends f)
    | leg _ => exact Nat.zero_lt_succ _

private def through {i j k : source.Node} (first : source.Edge i j) {edge : source.Edge i k} :
    Through source first edge → Through (shape source) (Edge.old first) (Edge.old edge)
  | .head => .head
  | .tail next => @Through.tail (category J) (shape source) _ _ (Edge.old first) _ (Edge.old next)

private theorem through_reads {i j k : source.Node} (first : source.Edge i j) {edge : source.Edge i k}
    (factor : Through source first edge) :
    (through source first factor).arrow (shape source) (Edge.old first) = Hom.old (factor.arrow source first) := by
  cases factor <;> rfl

variable {i : source.Node} (initial : OutgoingInitial source i)

private def factor {j : (shape source).Node} (edge : (shape source).Edge (.inl i) j) :
    Through (shape source) (Edge.old initial.edge) edge :=
  match edge with
  | .old edge => through source initial.edge (initial.factor edge)
  | .leg side => @Through.tail (category J) (shape source) _ _ (Edge.old initial.edge) _ (Edge.leg (i := initial.next) side)

/-- Every outer leg factors through the same designated branch. -/
def extendInitial : OutgoingInitial (shape source) (.inl i) where
  next := .inl initial.next
  edge := Edge.old initial.edge
  factor := factor source initial
  identity := (through_reads source initial.edge (initial.factor initial.edge)).trans (congrArg Hom.old initial.identity)
  composition before after := by
    cases before with
    | old first =>
      cases after with
      | old next =>
        change (category J).thenDo ((through source initial.edge (initial.factor first)).arrow (shape source) (Edge.old initial.edge))
            (Hom.old (source.arrow next)) =
          (through source initial.edge (initial.factor (source.compose first next))).arrow (shape source) (Edge.old initial.edge)
        rw [through_reads, through_reads]
        exact congrArg Hom.old (initial.composition first next)
      | leg side =>
        change (category J).thenDo ((through source initial.edge (initial.factor first)).arrow (shape source) (Edge.old initial.edge))
            (Hom.leg side) = Hom.leg side
        rw [through_reads]
        rfl
    | leg side => cases after

variable (fixed : source.Node → Prop)

/-- Hold both endpoints fixed in addition to the prescribed roof rows. -/
def boundary : (shape source).Node → Prop
  | .inl i => fixed i
  | .inr _ => True

instance boundaryDecidable [DecidablePred fixed] : DecidablePred (boundary source fixed)
  | .inl i => inferInstanceAs (Decidable (fixed i))
  | .inr _ => isTrue True.intro

theorem boundary_closed (closed : ∀ {i j}, source.Edge i j → fixed i → fixed j)
    {i j : (shape source).Node} (edge : (shape source).Edge i j) : boundary source fixed i → boundary source fixed j := by
  cases edge with
  | old edge => exact closed edge
  | leg side => exact fun _ => True.intro

theorem rank_bound {bound : Nat} (bounded : ∀ i : source.Node, source.rank i < bound) (i : (shape source).Node) :
    (shape source).rank i < bound+1 := by
  cases i with
  | inl i => exact Nat.succ_lt_succ (bounded i)
  | inr side => exact Nat.zero_lt_succ _

end Ranked

section Diagram

variable {J C : SortCategory.{u+1,u+1}} {X Y : C.Obj}
  {marked : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (roofs : Functor J (Cocycle.category marked X Y))

private def apex : (category J).Obj → C.Obj
  | .inl i => (roofs.obj i).apex
  | .inr false => X
  | .inr true => Y

private def edgeMap {i j : (category J).Obj} : (category J).Hom i j → C.Hom (apex roofs i) (apex roofs j)
  | .old edge => (roofs.map edge).value
  | .leg (A := i) false => (roofs.obj i).left
  | .leg (A := i) true => (roofs.obj i).right
  | .endpoint false => C.id X
  | .endpoint true => C.id Y

/-- Preserve literally the original roof refinements and the two outer legs. -/
def augmented : Functor (category J) C where
  obj := apex roofs
  map := edgeMap roofs
  map_id i := by
    cases i with
    | inr side => cases side <;> rfl
    | inl i => exact congrArg Cocycle.Refinement.value (roofs.map_id i)
  map_comp first next := by
    cases first <;> cases next
    · exact congrArg Cocycle.Refinement.value (roofs.map_comp _ _)
    · rename_i first side
      cases side
      · exact (roofs.map first).left.symm
      · exact (roofs.map first).right.symm
    · rename_i side
      cases side <;> exact (C.then_id _).symm
    · rename_i side
      cases side <;> exact (C.then_id _).symm

theorem left_reads (i : J.Obj) : (augmented roofs).map (Hom.leg (A := i) false) = (roofs.obj i).left := rfl

theorem right_reads (i : J.Obj) : (augmented roofs).map (Hom.leg (A := i) true) = (roofs.obj i).right := rfl

theorem refinement_reads {i j : J.Obj} (edge : J.Hom i j) :
    (augmented roofs).map (Hom.old edge) = (roofs.map edge).value := rfl

end Diagram
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofDiagramBoundary
