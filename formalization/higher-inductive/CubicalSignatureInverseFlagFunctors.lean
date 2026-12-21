import CubicalSignatureSubdivisionBoundaryAnchor
import CubicalSignatureOperationalRoofNerves

namespace NatCubical.Glue.Sections.SignatureInverseFlagFunctors

open PrincipalMatching (SortCategory)
open SignatureSubdivisionBoundaryAnchor (Flag category inverseShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)

set_option allowUnsafeReducibility true in
attribute [local reducible] category inverseShape

universe u v w

variable {V : Type u} (precedes : V → V → Prop)

private theorem flag_ext {first next : Flag precedes} (same : first.vertices = next.vertices) : first = next := by
  cases first
  cases next
  cases same
  rfl

private abbrev proper := (inverseShape precedes).Edge

private def asProper {i j : Flag precedes} (map : (category precedes).Hom i j)
    (strict : j.vertices.length < i.vertices.length) : proper precedes i j :=
  ⟨⟨map.down.down, strict⟩⟩

private theorem atSameRank {i j : Flag precedes} (map : (category precedes).Hom i j)
    (same : ¬ j.vertices.length < i.vertices.length) : i = j :=
  flag_ext precedes ((map.down.down.eq_of_length (Nat.le_antisymm map.down.down.length_le (Nat.le_of_not_gt same))).symm)

variable (C : SortCategory.{v,w})

/-- A strict diagram on the proper subflag inclusions extends by
    literal identities to the inverse face category. -/
structure Data where
  obj : Flag precedes → C.Obj
  properMap : ∀ {i j}, proper precedes i j → C.Hom (obj i) (obj j)
  comp : ∀ {i j k} (first : proper precedes i j) (next : proper precedes j k),
    properMap ((inverseShape precedes).compose first next) = C.thenDo (properMap first) (properMap next)

variable {precedes C} (D : Data precedes C)

private def copyId {i j : Flag precedes} (same : i = j) : C.Hom (D.obj i) (D.obj j) :=
  same ▸ C.id (D.obj i)

def map {i j : Flag precedes} (arrow : (category precedes).Hom i j) : C.Hom (D.obj i) (D.obj j) :=
  if strict : j.vertices.length < i.vertices.length then D.properMap (asProper precedes arrow strict)
  else copyId D (atSameRank precedes arrow strict)

theorem map_id (i : Flag precedes) : map D ((category precedes).id i) = C.id (D.obj i) :=
  dite_eq_right (Nat.lt_irrefl _)

theorem map_proper {i j : Flag precedes} (edge : proper precedes i j) :
    map D ((inverseShape precedes).arrow edge) = D.properMap edge :=
  dite_eq_left edge.down.down.2

theorem map_comp {i j k : Flag precedes} (first : (category precedes).Hom i j) (next : (category precedes).Hom j k) :
    map D ((category precedes).thenDo first next) = C.thenDo (map D first) (map D next) := by
  by_cases atFirst : j.vertices.length < i.vertices.length
  · by_cases atNext : k.vertices.length < j.vertices.length
    · let firstEdge := asProper precedes first atFirst
      let nextEdge := asProper precedes next atNext
      exact (map_proper D ((inverseShape precedes).compose firstEdge nextEdge)).trans
        ((D.comp firstEdge nextEdge).trans (congrArg (fun f => C.thenDo f (D.properMap nextEdge)) (map_proper D firstEdge).symm)) |>.trans
          (congrArg (C.thenDo (map D first)) (map_proper D nextEdge).symm)
    · have same := atSameRank precedes next atNext
      cases same
      have eqId : next = (category precedes).id j := Subsingleton.elim _ _
      rw [eqId, (category precedes).then_id, map_id, C.then_id]
  · have same := atSameRank precedes first atFirst
    cases same
    have eqId : first = (category precedes).id i := Subsingleton.elim _ _
    rw [eqId, (category precedes).id_then, map_id, C.id_then]

def functor : Functor (category precedes) C where
  obj := D.obj
  map := map D
  map_id := map_id D
  map_comp := map_comp D

def fromFunctor (F : Functor (category precedes) C) : Data precedes C where
  obj := F.obj
  properMap edge := F.map ((inverseShape precedes).arrow edge)
  comp first next := (congrArg F.map ((inverseShape precedes).arrow_compose first next)).trans
    (F.map_comp ((inverseShape precedes).arrow first) ((inverseShape precedes).arrow next))

theorem functor_from (F : Functor (category precedes) C) : functor (fromFunctor F) = F := by
  refine Functor.ext (first := functor (fromFunctor F)) (next := F) rfl ?_
  apply heq_of_eq
  funext i j arrow
  change map (fromFunctor F) arrow = F.map arrow
  by_cases strict : j.vertices.length < i.vertices.length
  · exact map_proper (fromFunctor F) (asProper precedes arrow strict)
  · have same := atSameRank precedes arrow strict
    cases same
    have eqId : arrow = (category precedes).id i := Subsingleton.elim _ _
    rw [eqId, map_id, F.map_id]
    rfl

theorem Data.ext {A B : Data precedes C} (same : A.obj = B.obj)
    (maps : ∀ {i j} (edge : proper precedes i j), HEq (A.properMap edge) (B.properMap edge)) : A = B := by
  cases A with
  | mk first firstMap firstComp =>
    cases B with
    | mk next nextMap nextComp =>
      cases same
      have exactMap : @firstMap = @nextMap := by
        funext i j edge
        exact eq_of_heq (maps edge)
      cases exactMap
      rfl

variable (N : Data precedes C)
  (component : ∀ i, C.Hom (D.obj i) (N.obj i))
  (commutes : ∀ {i j} (edge : proper precedes i j),
    C.thenDo (D.properMap edge) (component j) = C.thenDo (component i) (N.properMap edge))

/-- Proper-edge naturality verifies the entire transformation of flag
    diagrams, including all repeated vertices of their nerves. -/
def transformation : Transformation (functor D) (functor N) where
  component := component
  natural {i j} arrow := by
    change C.thenDo (map D arrow) (component j) = C.thenDo (component i) (map N arrow)
    by_cases strict : j.vertices.length < i.vertices.length
    · let edge := asProper precedes arrow strict
      rw [show map D arrow = D.properMap edge from map_proper D edge,
        show map N arrow = N.properMap edge from map_proper N edge]
      exact commutes edge
    · have same := atSameRank precedes arrow strict
      cases same
      have eqId : arrow = (category precedes).id i := Subsingleton.elim _ _
      rw [eqId, map_id D, map_id N, C.id_then, C.then_id]

end NatCubical.Glue.Sections.SignatureInverseFlagFunctors
