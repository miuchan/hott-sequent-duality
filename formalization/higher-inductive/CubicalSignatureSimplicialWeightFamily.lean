import CubicalSignatureSimplicialWeightSkeleta

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightFamily

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableWeight (Weight diagram space)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo subobjectInclusion intoSubobject)

universe u v
noncomputable section

variable {C : SortCategory.{u,u}} {I : Type v} (W : Weight C) (L : I → Subobject W.shapes)

/-- The actual union of the indexing shapes, with each original
    represented arrow retained. -/
def union : Subobject W.shapes where
  holds x := ∃ i, (L i).holds x
  restrict a x named := by
    obtain ⟨i, fits⟩ := named
    exact ⟨i, (L i).restrict a x fits⟩

def into (i : I) : Transformation (restrictTo W (L i)) (restrictTo W (union W L)) :=
  subobjectInclusion W fun _ h => ⟨i, h⟩

theorem into_reads (i : I) : compose (into W L i) (intoSubobject W (union W L)) = intoSubobject W (L i) := rfl

variable {F : Diagram.{u,u} C}

/-- Agreement on the same raw represented name wherever two family
    members contain its shape. -/
abbrev Agreement (named : ∀ i, Transformation (restrictTo W (L i)) F) :=
  ∀ (Y : C.Obj) {n : Nat} (i j : I) (x : (space W Y).grade n)
    (inI : (L i).holds x.1) (inJ : (L j).holds x.1),
    ((named i).component Y).apply ⟨x, inI⟩ = ((named j).component Y).apply ⟨x, inJ⟩

/-- Maps out of the union agree when their full restrictions agree
    on every original family member. -/
theorem ext {first next : Transformation (restrictTo W (union W L)) F}
    (reads : ∀ i, compose (into W L i) first = compose (into W L i) next) : first = next := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  obtain ⟨i, member⟩ := x.property
  exact congrArg (fun t => (t.component Y).apply (n := n) ⟨x.val, member⟩) (reads i)

variable (named : ∀ i, Transformation (restrictTo W (L i)) F)

private def indexAt {Y : C.Obj} {n : Nat} (x : ((restrictTo W (union W L)).obj Y).grade n) : I :=
  Classical.choose x.property

private theorem indexAt_reads {Y : C.Obj} {n : Nat} (x : ((restrictTo W (union W L)).obj Y).grade n) :
    (L (indexAt W L x)).holds x.val.1 := Classical.choose_spec x.property

private def value (Y : C.Obj) {n : Nat} (x : ((restrictTo W (union W L)).obj Y).grade n) : (F.obj Y).grade n :=
  ((named (indexAt W L x)).component Y).apply ⟨x.val, indexAt_reads W L x⟩

variable (same : Agreement W L named)

include same in
private theorem value_reads (Y : C.Obj) {n : Nat} (x : ((restrictTo W (union W L)).obj Y).grade n)
    (i : I) (h : (L i).holds x.val.1) : value W L named Y x = ((named i).component Y).apply ⟨x.val, h⟩ :=
  same Y (indexAt W L x) i x.val (indexAt_reads W L x) h

/-- Glue all the supplied maps along their literal shape overlaps.
    The only choice is the family member used to read a name. -/
def glue : Transformation (restrictTo W (union W L)) F where
  component Y := ⟨value W L named Y, fun a x => by
    let i := indexAt W L x
    let chosen : ((restrictTo W (L i)).obj Y).grade _ := ⟨x.val, indexAt_reads W L x⟩
    let restricted := ((restrictTo W (L i)).obj Y).restrict a chosen
    exact (value_reads W L named same Y (((restrictTo W (union W L)).obj Y).restrict a x) i restricted.property).trans
      ((((named i).component Y).natural a chosen).trans
        (congrArg ((F.obj Y).restrict a) (value_reads W L named same Y x i chosen.property).symm))⟩
  natural {Y Z} f := Simplicial.Map.ext fun x => by
    let i := indexAt W L x
    let chosen : ((restrictTo W (L i)).obj Y).grade _ := ⟨x.val, indexAt_reads W L x⟩
    let changed := ((restrictTo W (L i)).map f).apply chosen
    exact (value_reads W L named same Z (((restrictTo W (union W L)).map f).apply x) i changed.property).trans
      ((congrArg (fun t => t.apply chosen) ((named i).natural f)).trans
        (congrArg (F.map f).apply (value_reads W L named same Y x i chosen.property).symm))

theorem glue_reads (i : I) : compose (into W L i) (glue W L named same) = named i :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => value_reads W L named same Y (((into W L i).component Y).apply x) i x.property

/-- The exact ambient projection of the glued map follows from the
    given projection equations on all its original charts. -/
theorem glue_over {G : Diagram.{u,u} C} (move : Transformation F G) (bottom : Transformation (diagram W) G)
    (over : ∀ i, compose (named i) move = compose (intoSubobject W (L i)) bottom) :
    compose (glue W L named same) move = compose (intoSubobject W (union W L)) bottom :=
  ext W L fun i => (congrArg (fun t => compose t move) (glue_reads W L named same i)).trans (over i)

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightFamily
