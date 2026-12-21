import CubicalSignatureSimplicialWeightSkeleta
import CubicalSignatureSimplicialOrdinalFactorization

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightUnion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableWeight (Weight)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo subobjectInclusion)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) (L R : Subobject W.shapes)

/-- Membership is reflected by a degenerate naming simplex, since its
    surjective ordinal map admits an order-preserving section. -/
theorem reflectsSurjection {m n : Nat} (a : Nerve.OrdinalMap m n)
    (onto : Function.Surjective a.value) (x : W.shapes.grade n) (h : L.holds (W.shapes.restrict a x)) :
    L.holds x := by
  let s := SignatureSimplicialOrdinals.chooseSection a onto
  have arc : s.comp a = Nerve.OrdinalMap.identity n :=
    SignatureSimplicialOrdinals.chooseSection_comp a onto
  have reads := (W.shapes.comp s a x).trans ((congrArg (fun b => W.shapes.restrict b x) arc).trans (W.shapes.ident x))
  exact reads ▸ L.restrict s _ h

/-- The ordinary union of two indexing subobjects, with the full
    covariant representable over each indexing simplex. -/
def union : Subobject W.shapes :=
  ⟨fun x => L.holds x ∨ R.holds x, fun a x old => old.imp (L.restrict a x) (R.restrict a x)⟩

abbrev includeLeft : Transformation (restrictTo W L) (restrictTo W (union W L R)) :=
  subobjectInclusion W fun _ h => Or.inl h

abbrev includeRight : Transformation (restrictTo W R) (restrictTo W (union W L R)) :=
  subobjectInclusion W fun _ h => Or.inr h

variable {F : Diagram.{u,u} C}
  (left : Transformation (restrictTo W L) F)
  (right : Transformation (restrictTo W R) F)

/-- Equality on the actual intersection, for every original represented
    arrow. No quotient of source names is involved. -/
abbrev Agreement := ∀ (Y : C.Obj) {n : Nat}
    (x : (SignatureSimplicialRepresentableWeight.space W Y).grade n)
    (inL : L.holds x.1) (inR : R.holds x.1),
    (left.component Y).apply ⟨x, inL⟩ = (right.component Y).apply ⟨x, inR⟩

private def value (Y : C.Obj) {n : Nat}
    (x : ((restrictTo W (union W L R)).obj Y).grade n) : (F.obj Y).grade n :=
  open Classical in
  if inL : L.holds x.val.1 then (left.component Y).apply ⟨x.val, inL⟩
  else (right.component Y).apply ⟨x.val, x.property.resolve_left inL⟩

private theorem value_left (Y : C.Obj) {n : Nat} (x : ((restrictTo W (union W L R)).obj Y).grade n)
    (inL : L.holds x.val.1) : value W L R left right Y x = (left.component Y).apply ⟨x.val, inL⟩ := by
  unfold value
  rw [dite_eq_left inL]

variable (same : Agreement W L R left right)

include same in
private theorem value_right (Y : C.Obj) {n : Nat} (x : ((restrictTo W (union W L R)).obj Y).grade n)
    (inR : R.holds x.val.1) : value W L R left right Y x = (right.component Y).apply ⟨x.val, inR⟩ := by
  classical
  by_cases inL : L.holds x.val.1
  · exact (value_left W L R left right Y x inL).trans (same Y x.val inL inR)
  · unfold value
    rw [dite_eq_right inL]

/-- Glue the two prescribed maps on their actual represented subobjects.
    Agreement on the shared indexing and arrow data controls restriction
    even when a simplex changes which piece it belongs to. -/
def glue : Transformation (restrictTo W (union W L R)) F where
  component Y := ⟨value W L R left right Y, fun a x => by
    classical
    let y := ((restrictTo W (union W L R)).obj Y).restrict a x
    by_cases inL : L.holds x.val.1
    · exact (value_left W L R left right Y y (L.restrict a x.val.1 inL)).trans
        (((left.component Y).natural a ⟨x.val, inL⟩).trans
          (congrArg ((F.obj Y).restrict a) (value_left W L R left right Y x inL).symm))
    · let inR := x.property.resolve_left inL
      exact (value_right W L R left right same Y y (R.restrict a x.val.1 inR)).trans
        (((right.component Y).natural a ⟨x.val, inR⟩).trans
          (congrArg ((F.obj Y).restrict a) (value_right W L R left right same Y x inR).symm))⟩
  natural {Y Z} f := by
    classical
    apply Simplicial.Map.ext
    intro n x
    let y := ((restrictTo W (union W L R)).map f).apply x
    by_cases inL : L.holds x.val.1
    · exact (value_left W L R left right Z y inL).trans
        ((congrArg (fun t => t.apply ⟨x.val, inL⟩) (left.natural f)).trans
          (congrArg (F.map f).apply (value_left W L R left right Y x inL).symm))
    · let inR := x.property.resolve_left inL
      exact (value_right W L R left right same Z y inR).trans
        ((congrArg (fun t => t.apply ⟨x.val, inR⟩) (right.natural f)).trans
          (congrArg (F.map f).apply (value_right W L R left right same Y x inR).symm))

theorem glue_left : compose (includeLeft W L R) (glue W L R left right same) = left :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    value_left W L R left right Y ((includeLeft W L R).component Y |>.apply x) x.property

theorem glue_right : compose (includeRight W L R) (glue W L R left right same) = right :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    value_right W L R left right same Y ((includeRight W L R).component Y |>.apply x) x.property

/-- A map on the union is determined by its two entire restrictions. -/
theorem ext {a b : Transformation (restrictTo W (union W L R)) F}
    (left_eq : compose (includeLeft W L R) a = compose (includeLeft W L R) b)
    (right_eq : compose (includeRight W L R) a = compose (includeRight W L R) b) : a = b :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    x.property.elim
      (fun inL => congrArg (fun t => (t.component Y).apply ⟨x.val, inL⟩) left_eq)
      (fun inR => congrArg (fun t => (t.component Y).apply ⟨x.val, inR⟩) right_eq)

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightUnion
