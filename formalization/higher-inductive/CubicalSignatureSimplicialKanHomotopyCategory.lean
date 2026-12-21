import CubicalSignatureSimplicialHomotopyCategory
import CubicalSignatureSimplicialHornCompletion

namespace NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRealization.Simplicial (Homotopy)
open SignatureSimplicialHomotopyCategory (Hom Zigzag homClass homotopic descend)
open SignatureSimplicialFiltrationLifting (Filler Square)
open SignatureSimplicialHornCompletion (left replaced right right_kan left_lifts)

universe u

noncomputable section

/-- Morphisms between Kan complexes are all simplicial maps of their carriers. -/
abbrev KanComplex := {X : Simplicial.{u} // Nonempty (SignatureSimplicialHorn.Kan (Simplicial.point X))}

abbrev simplicial : SortCategory.{u+1,u} where
  Obj := KanComplex
  Hom X Y := Simplicial.Map X.val Y.val
  id X := Simplicial.Map.identity X.val
  thenDo := Simplicial.Map.thenMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

abbrev category : SortCategory.{u+1,u} where
  Obj := KanComplex
  Hom X Y := Hom X.val Y.val
  id X := SignatureSimplicialHomotopyCategory.category.id X.val
  thenDo := SignatureSimplicialHomotopyCategory.compose
  id_then := SignatureSimplicialHomotopyCategory.category.id_then
  then_id := SignatureSimplicialHomotopyCategory.category.then_id
  assoc := SignatureSimplicialHomotopyCategory.category.assoc

def quotient : Functor simplicial.{u} category.{u} where
  obj := id
  map := homClass
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual horn completion of the projection to the point. -/
def complete (X : Simplicial.{u}) : KanComplex.{u} :=
  let completePoint : right (Simplicial.point X) = Simplicial.point (replaced (Simplicial.point X)) :=
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)
  ⟨replaced (Simplicial.point X), ⟨completePoint ▸ right_kan (Simplicial.point X)⟩⟩

abbrev unit (X : Simplicial.{u}) : Simplicial.Map X (complete X).val := left (Simplicial.point X)

variable {X Y Z : Simplicial.{u}} {K : KanComplex.{u}}

private def extensionSquare (f : Simplicial.Map X K.val) : Square (unit X) (Simplicial.point K.val) :=
  ⟨f, Simplicial.point (complete X).val, rfl⟩

private def extension (f : Simplicial.Map X K.val) : Filler (extensionSquare f) :=
  left_lifts (Simplicial.point X) (Simplicial.point K.val) (Classical.choice K.property) (extensionSquare f)

/-- An actual lift across horn completion into a Kan target. -/
def extend (f : Simplicial.Map X K.val) : Simplicial.Map (complete X).val K.val := (extension f).map

theorem extend_reads (f : Simplicial.Map X K.val) : (unit X).thenMap (extend f) = f := (extension f).readsTop

/-- The remaining cylinder property is relative to the exact two prescribed
    endpoints and the actual horn-completion unit. -/
abbrev ExtensionHomotopies : Type (u+1) :=
  ∀ {X : Simplicial.{u}} {K : KanComplex.{u}} (first next : Simplicial.Map (complete X).val K.val),
    Homotopy ((unit X).thenMap first) ((unit X).thenMap next) → Homotopy first next

private def constantHomotopy (f : Simplicial.Map X Y) : Homotopy f f where
  value x _ := f.apply x
  zero _ := rfl
  one _ := rfl
  natural a x _ := f.natural a x

variable (cylinder : ExtensionHomotopies.{u})

include cylinder in
/-- Two extensions agreeing on the original simplicial set are equal
    in the Kan homotopy category. -/
theorem extension_unique (first next : Simplicial.Map (complete X).val K.val)
    (same : (unit X).thenMap first = (unit X).thenMap next) : homClass first = homClass next :=
  homotopic (cylinder first next (same ▸ constantHomotopy ((unit X).thenMap first)))

def completeMap (f : Simplicial.Map X Y) : Simplicial.Map (complete X).val (complete Y).val :=
  extend (K := complete Y) (f.thenMap (unit Y))

theorem completeMap_reads (f : Simplicial.Map X Y) :
    (unit X).thenMap (completeMap f) = f.thenMap (unit Y) :=
  extend_reads (K := complete Y) (f.thenMap (unit Y))

/-- Chosen extensions compose in the actual homotopy quotient. -/
def completion : Functor Simplicial.category.{u} category.{u} where
  obj := complete
  map f := homClass (completeMap f)
  map_id X := extension_unique cylinder (K := complete X) _ _ (completeMap_reads (Simplicial.Map.identity X))
  map_comp f g := extension_unique cylinder (K := complete _) _ _ (by
    change (unit _).thenMap (completeMap (f.thenMap g)) = ((unit _).thenMap (completeMap f)).thenMap (completeMap g)
    rw [completeMap_reads, completeMap_reads]
    change f.thenMap (g.thenMap (unit _)) = f.thenMap ((unit _).thenMap (completeMap g))
    rw [completeMap_reads])

/-- The cylinder law compares extensions of a given homotopy,
    without replacing its original simplicial time. -/
def completeHomotopy {f g : Simplicial.Map X Y} (h : Homotopy f g) :
    Homotopy (completeMap f) (completeMap g) :=
  cylinder (K := complete Y) _ _
    ((completeMap_reads f).symm ▸ (completeMap_reads g).symm ▸
      SignatureSimplicialHomotopyCategory.Homotopy.postcompose h (unit Y))

theorem completion_homotopy {f g : Simplicial.Map X Y} (h : Homotopy f g) :
    (completion cylinder).map f = (completion cylinder).map g :=
  homotopic (completeHomotopy cylinder h)

def completedHomotopy : Functor SignatureSimplicialHomotopyCategory.category.{u} category.{u} :=
  descend (completion cylinder) (fun h => completion_homotopy cylinder h)

/-- On a Kan complex the actual completion unit has a simplicial
    retraction, and its other composite is the identity up to homotopy. -/
def completeKanInverse (K : KanComplex.{u}) :
    Inverse (E := category) (a := K) (b := complete K.val) (homClass (unit K.val)) :=
  let back := extend (K := K) (Simplicial.Map.identity K.val)
  ⟨homClass back, congrArg homClass (extend_reads (K := K) (Simplicial.Map.identity K.val)),
    extension_unique cylinder (X := K.val) (K := complete K.val) (back.thenMap (unit K.val))
      (Simplicial.Map.identity _) (congrArg (fun f => f.thenMap (unit K.val))
        (extend_reads (K := K) (Simplicial.Map.identity K.val)))⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory
