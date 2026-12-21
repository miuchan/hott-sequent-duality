import CubicalSignatureBisimplicialRelativeAttachment
import CubicalSignatureSimplicialFiltrationLifting

namespace NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion external externalMap)
open SignatureBisimplicialRelativeAttachment (previously stage attachingDomain attachingInclusion relative_preimage)

universe u

noncomputable section

variable {X : Simplicial.{u}}

structure Subobject (X : Simplicial.{u}) where
  holds : ∀ {k}, X.grade k → Prop
  restrict : ∀ {m n} (a : PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve.OrdinalMap m n)
    (x : X.grade n), holds x → holds (X.restrict a x)

namespace Subobject

variable (C : Subobject X)

def domain : Simplicial.{u} where
  grade n := {x : X.grade n // C.holds x}
  restrict a x := ⟨X.restrict a x.1, C.restrict a x.1 x.2⟩
  ident x := Subtype.ext (X.ident x.1)
  comp a b x := Subtype.ext (X.comp a b x.1)

def include_ : Simplicial.Map C.domain X := ⟨Subtype.val, fun _ _ => rfl⟩

end Subobject

variable (n : Nat) (C : Subobject X)

abbrev total := (external (SignatureBisimplicialSkeletalAttachment.representable n) X).diagonal
abbrev intersection := (external (boundary n) C.domain).diagonal
abbrev boundaryPart := (external (boundary n) X).diagonal
abbrev innerPart := (external (SignatureBisimplicialSkeletalAttachment.representable n) C.domain).diagonal

def box : Subobject (total (X := X) n) where
  holds x := (¬ Function.Surjective x.1.down.value) ∨ C.holds x.2
  restrict a x inside := inside.imp
    (fun old => ((boundary n).restrict a ⟨x.1, old⟩).property) (C.restrict a x.2)

def intersectionToBoundary : Simplicial.Map (intersection n C) (boundaryPart (X := X) n) :=
  (externalMap (Simplicial.Map.identity _) C.include_).diagonal

def intersectionToInner : Simplicial.Map (intersection n C) (innerPart n C) :=
  (externalMap (boundaryInclusion n) (Simplicial.Map.identity _)).diagonal

def takeBoundary : Simplicial.Map (boundaryPart (X := X) n) (box n C).domain where
  apply x := ⟨⟨x.1.val, x.2⟩, .inl x.1.property⟩
  natural _ _ := rfl

def takeInner : Simplicial.Map (innerPart n C) (box n C).domain where
  apply x := ⟨⟨x.1, x.2.val⟩, .inr x.2.property⟩
  natural _ _ := rfl

section Glue

variable {Y : Simplicial.{u}} (base : Simplicial.Map (boundaryPart (X := X) n) Y)
  (inside : Simplicial.Map (innerPart n C) Y)
  (agrees : (intersectionToBoundary n C).thenMap base = (intersectionToInner n C).thenMap inside)

private def glueValue {k : Nat} (x : (box n C).domain.grade k) : Y.grade k := by
  classical
  exact if outer : ¬ Function.Surjective x.1.1.down.value then base.apply ⟨⟨x.1.1, outer⟩, x.1.2⟩
    else inside.apply ⟨x.1.1, ⟨x.1.2, x.2.resolve_left outer⟩⟩

private theorem glue_boundary {k : Nat} (x : (boundaryPart (X := X) n).grade k) :
    glueValue n C base inside ((takeBoundary n C).apply x) = base.apply x := by
  classical
  dsimp only [glueValue, takeBoundary]
  rw [dite_eq_left x.1.property]
  exact congrArg (fun y : (boundaryPart (X := X) n).grade k => base.apply y) (Prod.ext (Subtype.ext rfl) rfl)

include agrees in
private theorem glue_inner {k : Nat} (x : (innerPart n C).grade k) :
    glueValue n C base inside ((takeInner n C).apply x) = inside.apply x := by
  classical
  unfold glueValue
  split
  · rename_i boundaryProof
    exact congrArg (fun map : Simplicial.Map (intersection n C) Y => map.apply (n := k) (⟨⟨x.1, boundaryProof⟩, x.2⟩ :
      (intersection n C).grade k)) agrees
  · rfl

def glueBox : Simplicial.Map (box n C).domain Y where
  apply := glueValue n C base inside
  natural a x := by
    rcases x.property with boundaryProof | innerProof
    · let part : (boundaryPart (X := X) n).grade _ := ⟨⟨x.1.1, boundaryProof⟩, x.1.2⟩
      have reads : (takeBoundary n C).apply part = x := Subtype.ext rfl
      rw [← reads]
      exact (congrArg (glueValue n C base inside) ((takeBoundary n C).natural a part)).trans
        ((glue_boundary n C base inside ((boundaryPart (X := X) n).restrict a part)).trans
          ((base.natural a part).trans (congrArg (Y.restrict a) (glue_boundary n C base inside part).symm)))
    · let part : (innerPart n C).grade _ := ⟨x.1.1, ⟨x.1.2, innerProof⟩⟩
      have reads : (takeInner n C).apply part = x := Subtype.ext rfl
      rw [← reads]
      exact (congrArg (glueValue n C base inside) ((takeInner n C).natural a part)).trans
        ((glue_inner n C base inside agrees ((innerPart n C).restrict a part)).trans
          ((inside.natural a part).trans (congrArg (Y.restrict a) (glue_inner n C base inside agrees part).symm)))

end Glue

/-- The union of the boundary part and the specified inner part is the
    actual pushout product domain of their two subobject inclusions. -/
def boxPushout : Pushout (intersectionToBoundary n C) (intersectionToInner n C) (takeBoundary n C) (takeInner n C) where
  square := rfl
  glue base inside agrees := glueBox n C base inside agrees
  readsLeft base inside _ := Simplicial.Map.ext (glue_boundary n C base inside)
  readsRight base inside agrees := Simplicial.Map.ext (glue_inner n C base inside agrees)
  unique first second agreesBoundary agreesInner := by
    apply Simplicial.Map.ext
    intro k x
    rcases x.property with boundaryProof | innerProof
    · exact congrArg (fun map : Simplicial.Map (boundaryPart (X := X) n) _ =>
        map.apply (n := k) ⟨⟨x.1.1, boundaryProof⟩, x.1.2⟩) agreesBoundary
    · exact congrArg (fun map : Simplicial.Map (innerPart n C) _ =>
        map.apply (n := k) ⟨x.1.1, ⟨x.1.2, innerProof⟩⟩) agreesInner

variable {A B : Bisimplicial.{u}} (f : Bisimplicial.Map A B)

def latchingSubobject : Subobject (B.row n) where
  holds := previously f n
  restrict a x inside := ((stage f n).row n |>.restrict a ⟨x, inside⟩).property

def attachmentChart : Simplicial.Map (attachingDomain f n).diagonal (box n (latchingSubobject n f)).domain where
  apply x := ⟨x.val, (relative_preimage f n x.val).mp x.property⟩
  natural _ _ := rfl

def attachmentChartBack : Simplicial.Map (box n (latchingSubobject n f)).domain (attachingDomain f n).diagonal where
  apply x := ⟨x.val, (relative_preimage f n x.val).mpr x.property⟩
  natural _ _ := rfl

theorem attachmentChart_split : (attachmentChart n f).thenMap (attachmentChartBack n f) = Simplicial.Map.identity _ := rfl

theorem attachmentChartBack_split : (attachmentChartBack n f).thenMap (attachmentChart n f) = Simplicial.Map.identity _ := rfl

theorem attachmentChart_reads : (attachmentChart n f).thenMap (box n (latchingSubobject n f)).include_ =
    (attachingInclusion f n).diagonal := rfl

end
end NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct
