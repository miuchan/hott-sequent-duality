import CubicalSignatureNativeDiscreteSpanProfiles

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteSpanHammocks

open SignatureIdentityCompiler (Context)
open SignatureNativeDiscreteTransportComponent (ends transportBit graphCompatible_iff permutation permutationInverse)
open SignatureNativeDiscreteSpanProfiles (Profile profiles profile profileMarks toProfile profile_keeps profileHammockInverse profile_is)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SignatureNativeFixedCodeLineTransport (Line transportSpan)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeReedyEndpointSpans (transport)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SyntacticCwF.Hammock
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {A : Context.{u}}

private abbrev discrete {n : Nat} := Column (profileMarks A) n

private theorem hom_heq {X Y X' Y' : Profile A} (left : X = X') (right : Y = Y')
    (f : (profiles A).Hom X Y) (g : (profiles A).Hom X' Y') : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (Subsingleton.elim _ _)

private theorem arrow_eq {n : Nat} {X Y : discrete (A := A) (n := n)} (f : Column.Hom X Y) : X = Y :=
  Column.ext (Functor.ext_pointwise (fun i => (f.component i).down.down) (fun {a b} vertical =>
    hom_heq (f.component a).down.down (f.component b).down.down
      (X.diagram.map vertical) (Y.diagram.map vertical)))

private theorem edge_eq {n : Nat} {X Y : discrete (A := A) (n := n)} {sign : Direction}
    (f : Edge (Column.marking (profileMarks A) n) sign X Y) : X = Y := by
  cases sign with
  | forward => exact arrow_eq f
  | backward => exact (arrow_eq f.val).symm

private theorem edge_identity {n : Nat} {X : discrete (A := A) (n := n)} {sign : Direction}
    (f : Edge (Column.marking (profileMarks A) n) sign X X) :
    f = Edge.identity (Column.marking (profileMarks A) n) sign X := by
  cases sign with
  | forward => exact Column.hom_ext fun _ => Subsingleton.elim _ _
  | backward => exact Subtype.ext (Column.hom_ext fun _ => Subsingleton.elim _ _)

private theorem word_eq {n : Nat} {X Y : discrete (A := A) (n := n)}
    (w : Word (Column.marking (profileMarks A) n) X Y) : X = Y :=
  Word.rec (motive := fun X Y _ => X = Y) (fun _ => rfl)
    (fun _ f _ tail => (edge_eq f).trans tail) w

private theorem reduced_zero {n : Nat} {X Y : discrete (A := A) (n := n)}
    (w : Word (Column.marking (profileMarks A) n) X Y)
    (reduced : w.IsReduced) : w.length = 0 :=
  Word.casesOn (motive := fun _ _ w => w.IsReduced → w.length = 0) w
    (fun _ _ => rfl) (fun direction f tail reduced => by
    cases edge_eq f
    cases edge_identity f
    exact False.elim (reduced tail (.drop direction tail))) reduced

private theorem zero_identity {n : Nat} {X Y : discrete (A := A) (n := n)}
    (w : Word (Column.marking (profileMarks A) n) X Y) (zero : w.length = 0) :
    HEq w (Word.nil (M := Column.marking (profileMarks A) n) X) :=
  Word.casesOn (motive := fun X _ w => w.length = 0 → HEq w (Word.nil (M := Column.marking (profileMarks A) n) X))
    w (fun _ _ => HEq.rfl) (fun _ _ tail zero => False.elim (Nat.succ_ne_zero tail.length zero)) zero

/-- The full reduced hammock of a strict transport profile at itself
is literally the one-point simplicial set in every degree. -/
def discretePoint (X : Profile A) :
    Inverse (E := Simplicial.category) (Simplicial.point (mappingSpace (profileMarks A) X X)) where
  inv := unit (profileMarks A) X
  forward_inv := Simplicial.Map.ext fun w =>
    Subtype.ext (eq_of_heq (zero_identity w.val (reduced_zero w.val w.property)).symm)
  inv_forward := rfl

/-- This is the actual full reduced hammock with the original marks,
including arbitrary finite alternating words of every vertical
degree. Equality of strict transport profiles makes it contractible. -/
def originalPoint (X Y : ReedySpan (ends A)) (same : profile X.span = profile Y.span) :
    Inverse (nativeRealization.functor.map
      (Simplicial.point (mappingSpace (originalMarks (ends A)) X Y))) := by
  let actual := mapMappingSpace (profileMarks A) toProfile profile_keeps X Y
  have target : Inverse (nativeRealization.functor.map
      (Simplicial.point (mappingSpace (profileMarks A) (profile X.span) (profile Y.span)))) :=
    same ▸ GuardedCarrierReflection.mapInverse nativeRealization.functor (discretePoint (profile X.span))
  have reads : actual.thenMap (Simplicial.point _) = Simplicial.point _ := rfl
  exact reads ▸ nativeRealization.composed (profileHammockInverse X Y) target

/-- Any actual hammock simplex between original spans forces their
whole transport profiles to coincide. Thus distinct profiles have
no connecting hammock in any degree. -/
theorem profile_of_simplex {n : Nat} (X Y : ReedySpan (ends A))
    (simplex : Grade (originalMarks (ends A)) n X Y) : profile X.span = profile Y.span :=
  congrArg (fun column => column.diagram.obj 0)
    (word_eq ((mapMappingSpace (profileMarks A) toProfile profile_keeps X Y).apply simplex).val)

private def fixed (twist : Bool) : Profile A := ⟨permutation A twist, ⟨permutationInverse A twist⟩⟩

/-- At a fixed original old model, the two original signed lines
have contractible full unsaturated span hammocks when their measured
transport lies in the same prescribed Boolean component. -/
def originalTransportedPoint (twist : Bool) (X Y : Line (ends A))
    (first : ∀ point, transportBit (transportSpan (ends A) X) point = twist)
    (next : ∀ point, transportBit (transportSpan (ends A) Y) point = twist) :
    Inverse (nativeRealization.functor.map (Simplicial.point (mappingSpace (originalMarks (ends A))
      ((transport (ends A)).obj X) ((transport (ends A)).obj Y)))) :=
  originalPoint _ _
    ((profile_is _ (fixed twist) ((graphCompatible_iff twist _).mpr first)).trans
      (profile_is _ (fixed twist) ((graphCompatible_iff twist _).mpr next)).symm)

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteSpanHammocks
