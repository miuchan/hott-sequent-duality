import CubicalSignatureSimplicialFunctorialHornCompletion
import CubicalSignatureNativePathArityLocalization
import SyntacticCwFHammockFunctoriality

namespace NatCubical.Glue.Sections.SignatureNativeArityHammocks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativeVaryingEndpointRealization (elementMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFunctorialHornCompletion (strictCompletion strictCompletion_realized completeStrict_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection (composeInverse)
open SyntacticCwF.Hammock (Marking mappingSpace mapMappingSpace)

universe u v w z

noncomputable section

private abbrev homotopy := SignatureSimplicialKanHomotopyCategory.category.{u+1}
private abbrev kan := SignatureSimplicialKanHomotopyCategory.simplicial.{u+1}
private abbrev quotient := SignatureSimplicialKanHomotopyCategory.quotient.{u+1}

variable {B : Context.{u}} {P : Prefix B} (S : Shape P.paths)

private def inputs : Functor P.models SignatureCubicalElements.presheaves where
  obj := S.space
  map := S.change
  map_id := S.change_id
  map_comp := S.change_comp

abbrev simplices : Functor P.models Simplicial.category.{u+1} :=
  (inputs S).comp (SignatureCubicalElements.functor.comp Simplicial.nerves)

/-- The original native arity evaluated as the actual completed Kan
    nerve of its cubical elements, before quotienting its maps. -/
def strictArity : Functor P.models kan :=
  (simplices S).comp strictCompletion

theorem strictArity_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (SignatureSimplicialKanHomotopyCategory.unit ((simplices S).obj X)).thenMap ((strictArity S).map f) =
      (elementMap (S.change f)).thenMap (SignatureSimplicialKanHomotopyCategory.unit ((simplices S).obj Y)) :=
  completeStrict_reads ((simplices S).map f)

theorem strictArity_realized :
    (strictArity S).comp quotient = SignatureNativePathArityLocalization.realized S :=
  congrArg (fun F => (simplices S).comp F) strictCompletion_realized

private def arityMorphism {T : Shape P.paths} (m : Morphism S T) : Transformation (inputs S) (inputs T) :=
  ⟨m.map, fun f => (m.natural f).symm⟩

/-- Morphisms of actual evaluated shapes induce commuting squares in
    the strict Kan diagram, with their original maps on the unit. -/
def strictArityMorphism {T : Shape P.paths} (m : Morphism S T) :
    Transformation (strictArity S) (strictArity T) :=
  GuardedCarrierReflection.LocalizedEquivalence.postcomp (arityMorphism S m)
    (SignatureCubicalElements.functor.comp (Simplicial.nerves.comp strictCompletion))

def nativeMarks (P : Prefix B) : Marking P.models :=
  ⟨P.Marked, P.identityMarked, fun first next => P.composeMarked first next⟩

def kanMarks : Marking kan where
  weak f := Nonempty (Inverse (E := homotopy) (quotient.map f))
  identity X :=
    ⟨⟨homotopy.id X, homotopy.id_then _, homotopy.id_then _⟩⟩
  compose {_ _ _} {f g} first next :=
    ⟨(quotient.map_comp f g).symm ▸ composeInverse (Classical.choice first) (Classical.choice next)⟩

theorem strictArity_marked (uniform : UniformArity (P := P) S) {X Y : P.models.Obj}
    (f : P.models.Hom X Y) (marked : P.Marked f) : kanMarks.{u}.weak ((strictArity S).map f) := by
  change Nonempty (Inverse ((strictArity S).comp quotient |>.map f))
  rw [strictArity_realized]
  exact ⟨SignatureCubicalElements.inverse (S.change f) (Classical.choice (uniform f marked)).contractedFibres nativeRealization⟩

namespace Widen

/-- Full copies whose data are unchanged. The sole purpose of the lifts
    is to place both input and output in the same hammock universe. -/
def category (C : SortCategory.{v,w}) : SortCategory.{max v z,max w z} where
  Obj := ULift.{z} C.Obj
  Hom a b := ULift.{z} (C.Hom a.down b.down)
  id a := ⟨C.id a.down⟩
  thenDo f g := ⟨C.thenDo f.down g.down⟩
  id_then f := congrArg ULift.up (C.id_then f.down)
  then_id f := congrArg ULift.up (C.then_id f.down)
  assoc f g h := congrArg ULift.up (C.assoc f.down g.down h.down)

def marking {C : SortCategory.{v,w}} (M : Marking C) : Marking (category.{v,w,z} C) where
  weak f := M.weak f.down
  identity X := M.identity X.down
  compose {_ _ _} {_ _} first next := M.compose first next

def functor {C : SortCategory.{v,w}} {D : SortCategory.{v',w'}} (F : Functor C D) :
    Functor (category.{v,w,z} C) (category.{v',w',z} D) where
  obj X := ⟨F.obj X.down⟩
  map f := ⟨F.map f.down⟩
  map_id X := congrArg ULift.up (F.map_id X.down)
  map_comp f g := congrArg ULift.up (F.map_comp f.down g.down)

end Widen

abbrev WiderNative (P : Prefix B) : SortCategory.{u+2,u+2} := Widen.category.{u+1,u+1,u+2} P.models
abbrev WiderKan : SortCategory.{u+2,u+2} := Widen.category.{u+2,u+1,u+2} kan.{u}

abbrev widerNativeMarks (P : Prefix B) : Marking (WiderNative P) := Widen.marking (nativeMarks P)
abbrev widerKanMarks : Marking WiderKan.{u} := Widen.marking kanMarks.{u}
abbrev widerArity : Functor (WiderNative P) WiderKan.{u} := Widen.functor (strictArity S)

/-- Send complete original native hammocks through a strict
    Kan-valued diagram which carries the original marks to equivalences. -/
def hammockOf (F : Functor P.models kan)
    (keeps : ∀ {X Y} (f : P.models.Hom X Y), P.Marked f → kanMarks.{u}.weak (F.map f))
    (X Y : P.models.Obj) :
    Simplicial.Map (mappingSpace (widerNativeMarks P) ⟨X⟩ ⟨Y⟩)
      (mappingSpace widerKanMarks ⟨F.obj X⟩ ⟨F.obj Y⟩) :=
  mapMappingSpace widerKanMarks (Widen.functor F) (fun f mark => keeps f.down mark) ⟨X⟩ ⟨Y⟩

/-- A marked arity acts on complete reduced hammocks. Every row and
    signed column is mapped through the same literal strict diagram. -/
def arityHammock (uniform : UniformArity (P := P) S) (X Y : P.models.Obj) :
    Simplicial.Map (mappingSpace (widerNativeMarks P) ⟨X⟩ ⟨Y⟩)
      (mappingSpace widerKanMarks ((widerArity S).obj ⟨X⟩) ((widerArity S).obj ⟨Y⟩)) :=
  hammockOf (strictArity S) (strictArity_marked S uniform) X Y

theorem arityHammock_unit (uniform : UniformArity (P := P) S) (X : P.models.Obj) :
    (SyntacticCwF.Hammock.unit (widerNativeMarks P) ⟨X⟩).thenMap (arityHammock S uniform X X) =
      SyntacticCwF.Hammock.unit widerKanMarks ((widerArity S).obj ⟨X⟩) :=
  SyntacticCwF.Hammock.mapMappingSpace_unit widerKanMarks (widerArity S)
    (fun f mark => strictArity_marked S uniform f.down mark) ⟨X⟩

theorem arityHammock_comp (uniform : UniformArity (P := P) S) {X Y Z : P.models.Obj} {n : Nat}
    (f : SyntacticCwF.Hammock.Grade (widerNativeMarks P) n ⟨X⟩ ⟨Y⟩)
    (g : SyntacticCwF.Hammock.Grade (widerNativeMarks P) n ⟨Y⟩ ⟨Z⟩) :
    (arityHammock S uniform X Z).apply
        ((SyntacticCwF.Hammock.composition (widerNativeMarks P) ⟨X⟩ ⟨Y⟩ ⟨Z⟩).apply (f, g)) =
      (SyntacticCwF.Hammock.composition widerKanMarks ((widerArity S).obj ⟨X⟩)
        ((widerArity S).obj ⟨Y⟩) ((widerArity S).obj ⟨Z⟩)).apply
        ((arityHammock S uniform X Y).apply f, (arityHammock S uniform Y Z).apply g) :=
  SyntacticCwF.Hammock.mapMappingSpace_composition widerKanMarks (widerArity S)
    (fun f mark => strictArity_marked S uniform f.down mark) f g

end
end NatCubical.Glue.Sections.SignatureNativeArityHammocks
