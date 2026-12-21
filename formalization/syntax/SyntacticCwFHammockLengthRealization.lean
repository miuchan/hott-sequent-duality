import SyntacticCwFHammockLengthFiltration
import SyntacticCwFHammockFunctoriality
import CubicalSignatureSimplicialSequenceRealization

namespace SyntacticCwF.Hammock.LengthFiltration

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Realization)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u v w

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D) (F : Functor C D)
  (keeps : ∀ {X Y} (arrow : C.Hom X Y), M.weak arrow → N.weak (F.map arrow)) (X Y : C.Obj)

private theorem mapLength (k : Nat) {n : Nat} (word : Grade M n X Y)
    (bounded : (lengths M X Y).contains k word) :
    (lengths N (F.obj X) (F.obj Y)).contains k ((mapMappingSpace N F keeps X Y).apply word) :=
  Nat.le_trans (mapMappingSpace_length_le N F keeps word) bounded

/-- The original marked functor on hammocks restricts to every length bound. -/
noncomputable def boundedMap (k : Nat) :=
  (lengths M X Y).filteredMap (lengths N (F.obj X) (F.obj Y))
    (mapMappingSpace N F keeps X Y) (mapLength M N F keeps X Y) k

private theorem zeroEnds {K : Marking C} {A B : C.Obj} (word : Word K A B) (bound : word.length ≤ 0) :
    A = B := by
  cases word with
  | nil => rfl
  | cons _ _ _ => exact False.elim (Nat.not_succ_le_zero _ bound)

private theorem zeroWordUnique {K : Marking C} {A B : C.Obj} (left right : Word K A B)
    (first : left.length ≤ 0) (next : right.length ≤ 0) : left = right := by
  cases left with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ _ => exact False.elim (Nat.not_succ_le_zero _ next)
  | cons _ _ _ => exact False.elim (Nat.not_succ_le_zero _ first)

private theorem zeroGradeSubsingleton (K : Marking C) (A B : C.Obj) (n : Nat) :
    Subsingleton ((bounded K A B 0).grade n) :=
  ⟨fun a b => Subtype.ext (Subtype.ext (zeroWordUnique a.val.val b.val.val a.property b.property))⟩

private theorem zeroStageEnds (K : Marking C) (A B : C.Obj) {n : Nat} (word : (bounded K A B 0).grade n) :
    A = B :=
  congrArg (fun column : Column K n => column.diagram.obj 0) (zeroEnds word.val.val word.property)

private noncomputable def unitAt (K : Marking C) (A B : C.Obj) {n : Nat} (same : A = B) :
    (bounded K A B 0).grade n := by
  cases same
  exact ⟨(degree K n).id A, Nat.le_refl 0⟩

/-- At length zero the map is already a strict isomorphism whenever
    equality of the two image objects reflects equality of the endpoints.
    This applies to any inclusion with the same objects. -/
noncomputable def boundedZeroInverse (reflect : F.obj X = F.obj Y → X = Y) :
    Inverse (E := Simplicial.category) (boundedMap M N F keeps X Y 0) := by
  let back : Simplicial.Map (bounded N (F.obj X) (F.obj Y) 0) (bounded M X Y 0) :=
    ⟨fun word => unitAt M X Y (reflect (zeroStageEnds N _ _ word)),
      fun {_ _} _ _ => (zeroGradeSubsingleton M X Y _).elim _ _⟩
  exact ⟨back, Simplicial.Map.ext fun _ => (zeroGradeSubsingleton M X Y _).elim _ _,
    Simplicial.Map.ext fun _ => (zeroGradeSubsingleton N (F.obj X) (F.obj Y) _).elim _ _⟩

/-- Inversion of all actual bounded maps implies inversion of the map
    on the full reduced hammock spaces. The colimit adds no hypothesis. -/
noncomputable def realizedMappingSpaceInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (stages : ∀ k, Inverse (eval.functor.map (boundedMap M N F keeps X Y k))) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps X Y)) :=
  (lengths M X Y).realizedFilteredInverse (lengths N (F.obj X) (F.obj Y))
    (mapMappingSpace N F keeps X Y) (mapLength M N F keeps X Y) eval stages

end SyntacticCwF.Hammock.LengthFiltration
