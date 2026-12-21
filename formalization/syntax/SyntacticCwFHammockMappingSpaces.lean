import SyntacticCwFHammockColumns
import SyntacticCwFHammockReducedCategory
import CubicalSignatureSimplicialRealization

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y Z : C.Obj}

/-- A degree of the hammock localization. Only its left and right
    columns are constant. Interior columns are arbitrary marked diagrams. -/
noncomputable def degree (n : Nat) : SortCategory.{u,u} where
  Obj := C.Obj
  Hom X Y := Word.Reduced (M := Column.marking M n) (Column.constant M n X) (Column.constant M n Y)
  id X := Word.Reduced.identity (M := Column.marking M n) (Column.constant M n X)
  thenDo first next := Word.Reduced.thenDo (M := Column.marking M n) first next
  id_then {a b} f := (Word.reducedCategory (Column.marking M n)).id_then
    (a := Column.constant M n a) (b := Column.constant M n b) f
  then_id {a b} f := (Word.reducedCategory (Column.marking M n)).then_id
    (a := Column.constant M n a) (b := Column.constant M n b) f
  assoc {a b c d} f g h := (Word.reducedCategory (Column.marking M n)).assoc
    (a := Column.constant M n a) (b := Column.constant M n b) (c := Column.constant M n c) (d := Column.constant M n d) f g h

abbrev Grade (n : Nat) (X Y : C.Obj) :=
  Word.Reduced (M := Column.marking M n) (Column.constant M n X) (Column.constant M n Y)

private noncomputable def restrictColumns {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Functor (Word.reducedCategory (Column.marking M n)) (Word.reducedCategory (Column.marking M m)) :=
  Word.mapReduced (Column.marking M m) (Column.restrictFunctor M shape)
    (fun _ good => Column.restrict_marked shape good)

/-- Restriction picks the indicated rows and reduces the resulting
    word. The original endpoint objects are fixed. -/
noncomputable def restriction {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Functor (degree M n) (degree M m) where
  obj := id
  map := (restrictColumns M shape).map
  map_id X := (restrictColumns M shape).map_id (Column.constant M n X)
  map_comp f g := (restrictColumns M shape).map_comp f g

theorem restrict_word {m n : Nat} (shape : Nerve.OrdinalMap m n)
    (word : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    (restriction M shape).map (Word.reduce word) =
      Word.reduce (word.map (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ good => Column.restrict_marked shape good)) :=
  Word.reduce_map _ _ _ word

theorem restriction_identity {n : Nat} (word : Grade M n X Y) :
    (restriction M (Nerve.OrdinalMap.identity n)).map word = word := by
  have same := congrArg (fun w : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) =>
    Word.reduce w) (Word.map_identity word.val)
  exact same.trans (Word.reduce_reduced word)

theorem restriction_comp {l m n : Nat} (first : Nerve.OrdinalMap l m) (next : Nerve.OrdinalMap m n)
    (word : Grade M n X Y) :
    (restriction M first).map ((restriction M next).map word) =
      (restriction M (first.comp next)).map word := by
  let f := Column.restrictFunctor M next
  let g := Column.restrictFunctor M first
  let keepNext {A B : Column M n} (arrow : Column.Hom A B) (marked : (Column.marking M n).weak arrow) :=
    Column.restrict_marked next marked
  let keepFirst {A B : Column M m} (arrow : Column.Hom A B) (marked : (Column.marking M m).weak arrow) :=
    Column.restrict_marked first marked
  have remove := Word.reduce_map (Column.marking M l) g keepFirst
    (word.val.map (Column.marking M m) f keepNext)
  have joined := Word.map_comp (Column.marking M m) (Column.marking M l) f g keepNext keepFirst word.val
  exact remove.trans (congrArg (fun w : Word (Column.marking M l) (Column.constant M l X) (Column.constant M l Y) =>
    Word.reduce w) joined)

/-- Dwyer–Kan's reduced hammock simplicial set between the two original
    objects. Each grade permits every finite length. -/
noncomputable def mappingSpace (X Y : C.Obj) : Simplicial.{u} where
  grade n := Grade M n X Y
  restrict shape := (restriction M shape).map
  ident := restriction_identity M
  comp := restriction_comp M

/-- The actual diagonal product of two simplicial sets. -/
def simplicialProduct (S T : Simplicial.{u}) : Simplicial.{u} where
  grade n := S.grade n × T.grade n
  restrict shape pair := ⟨S.restrict shape pair.1, T.restrict shape pair.2⟩
  ident pair := Prod.ext (S.ident pair.1) (T.ident pair.2)
  comp first next pair := Prod.ext (S.comp first next pair.1) (T.comp first next pair.2)

/-- Concatenation followed by reduction is simplicial composition. -/
noncomputable def composition (X Y Z : C.Obj) :
    Simplicial.Map (simplicialProduct (mappingSpace M X Y) (mappingSpace M Y Z)) (mappingSpace M X Z) where
  apply pair := Word.Reduced.thenDo pair.1 pair.2
  natural shape pair := ((restriction M shape).map_comp pair.1 pair.2).symm

/-- The unit is the word of length zero in every degree. -/
noncomputable def unit (X : C.Obj) : Simplicial.Map Simplicial.Point (mappingSpace M X X) where
  apply {_} _ := Word.Reduced.identity _
  natural shape _ := ((restriction M shape).map_id X).symm

theorem left_unit {n : Nat} (f : Grade M n X Y) :
    (composition M X X Y).apply ((unit M X).apply PUnit.unit, f) = f :=
  (degree M n).id_then f

theorem right_unit {n : Nat} (f : Grade M n X Y) :
    (composition M X Y Y).apply (f, (unit M Y).apply PUnit.unit) = f :=
  (degree M n).then_id f

theorem associative {n : Nat} {V : C.Obj} (f : Grade M n X Y) (g : Grade M n Y Z) (h : Grade M n Z V) :
    (composition M X Z V).apply ((composition M X Y Z).apply (f, g), h) =
      (composition M X Y V).apply (f, (composition M Y Z V).apply (g, h)) :=
  (degree M n).assoc f g h

/-- An ordinary substitution gives the one-forward-column hammock. -/
def forwardWord (n : Nat) (f : C.Hom X Y) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  .cons .forward (Column.constantHom M n f) (.nil _)

/-- A marked substitution can be drawn backwards as a horizontal
    column with the same actual substitution in every row. -/
def backwardWord (n : Nat) (f : C.Hom Y X) (weak : M.weak f) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  .cons .backward ⟨Column.constantHom M n f, Column.constant_marked M n weak⟩ (.nil _)

noncomputable def forward (f : C.Hom X Y) : Simplicial.Map Simplicial.Point (mappingSpace M X Y) where
  apply {n} _ := Word.reduce (forwardWord M n f)
  natural shape _ := (restrict_word M shape (forwardWord M _ f)).symm

noncomputable def backward (f : C.Hom Y X) (weak : M.weak f) :
    Simplicial.Map Simplicial.Point (mappingSpace M X Y) where
  apply {n} _ := Word.reduce (backwardWord M n f weak)
  natural shape _ := (restrict_word M shape (backwardWord M _ f weak)).symm

theorem forward_id (X : C.Obj) : forward M (C.id X) = unit M X := by
  apply Simplicial.Map.ext
  intro n _
  change Word.reduce (forwardWord M n (C.id X)) = Word.Reduced.identity _
  apply (Word.reduce_eq_of_steps (NatCubical.SimpleFunctions.ReductionPath.single (Word.Step.drop .forward _))).trans
  exact Word.reduce_reduced (Word.Reduced.identity _)

theorem forward_comp {n : Nat} (f : C.Hom X Y) (g : C.Hom Y Z) :
    (composition M X Y Z).apply (n := n) ((forward M f).apply PUnit.unit, (forward M g).apply PUnit.unit) =
      (forward M (C.thenDo f g)).apply PUnit.unit := by
  change Word.reduce ((Word.reduce (forwardWord M n f)).val.append (Word.reduce (forwardWord M n g)).val) =
    Word.reduce (forwardWord M n (C.thenDo f g))
  apply (Word.reduce_append (forwardWord M n f) (forwardWord M n g)).trans
  exact Word.reduce_eq_of_steps (.single (.fuse _ _ _))

end SyntacticCwF.Hammock
