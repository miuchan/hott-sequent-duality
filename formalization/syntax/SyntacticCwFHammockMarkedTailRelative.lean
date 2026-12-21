import SyntacticCwFHammockMarkedTail
import CubicalSignatureSimplicialRestrictedBarChange
import CubicalSignatureSimplicialWeightRestriction

namespace SyntacticCwF.Hammock.MarkedTailRelative

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor pre pre_comp transformation_ext)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialBarWeight (weight)
open SignatureSimplicialWeightSkeleta (intoSubobject)
open SignatureSimplicialRestrictedBarChange (barOn names namesInverse)
open SignatureSimplicialDiagramPathNames (endpoint preMotion)
open SignatureSimplicialFibrantReduction (nativeRealization)
open MarkedTail

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (M : Marking C) (P : Functor J C)
  (preserves : ∀ {a b} (f : J.Hom a b), M.weak (P.map f))
  (S : Subobject (Simplicial.nerve (category M P)))

/-- The subobject includes every actual identity-tail chain. -/
abbrev ContainsIdentity :=
  ∀ {n : Nat} (q : Nerve.Simplex J n), S.holds (q.comp (identityTail M P preserves))

/-- The actual mixed-time collapse remains in the specified shape
    subobject. No invariance of coefficients is assumed here. -/
abbrev Stable :=
  ∀ {n : Nat} (q : Nerve.Simplex (category M P) n) (time : Nerve.OrdinalMap n 1),
    S.holds q → S.holds (Nerve.homotopy (toIdentity M P preserves) q time)

abbrev tailOn := barOn S (domains M P)
private abbrev cutOn := barOn S (retained M P)

abbrev inclusion := intoSubobject (weight (domains M P)) S
private abbrev cutInclusion := intoSubobject (weight (retained M P)) S

variable (hasIdentity : ContainsIdentity M P preserves S) (stable : Stable M P preserves S)

/-- Insert the entire literal identity-tail bar in this subobject,
    with all original represented arrows. -/
def includeIdentityOn : Transformation (prefixBar P) (tailOn M P S) where
  component i := ⟨fun x => ⟨((includeIdentity M P preserves).component i).apply x, hasIdentity x.1⟩,
    fun a x => Subtype.ext (((includeIdentity M P preserves).component i).natural a x)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun map => map.apply x) ((includeIdentity M P preserves).natural f))

theorem includeIdentity_reads :
    compose (includeIdentityOn M P preserves S hasIdentity) (inclusion M P S) =
      includeIdentity M P preserves := rfl

private def collapseOn : Transformation (cutOn M P S) (prefixBar P) :=
  compose (cutInclusion M P S) (collapse M P)

private def sectionOn : Transformation (prefixBar P) (cutOn M P S) where
  component i := ⟨fun x => ⟨((sectionMap M P preserves).component i).apply x, hasIdentity x.1⟩,
    fun a x => Subtype.ext (((sectionMap M P preserves).component i).natural a x)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun m => m.apply x) ((sectionMap M P preserves).natural f))

private abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

private def motionOn : Transformation (tensor (cutOn M P S) interval) (cutOn M P S) where
  component i := ⟨fun x => ⟨((motion M P preserves).component i).apply (x.1.val, x.2),
      stable x.1.val.1 x.2.down x.1.property⟩,
    fun a x => Subtype.ext (((motion M P preserves).component i).natural a (x.1.val, x.2))⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun m => m.apply (x.1.val, x.2)) ((motion M P preserves).natural f))

private theorem motionZero (H : Diagram.{u,u} C) :
    pre (G := H) (endpoint (motionOn M P preserves S stable) false) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n row
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m x
  exact congrArg (fun z => (row.component Y).apply (z, x.2)) (Subtype.ext
    (SignatureSimplicialBarIndexMotion.zero (retained M P) (toIdentity M P preserves)
      (motion_fixed M P preserves) x.1.val))

private theorem motionOne :
    endpoint (motionOn M P preserves S stable) true =
      compose (collapseOn M P S) (sectionOn M P preserves S hasIdentity) :=
  transformation_ext fun _ => Simplicial.Map.ext fun x => Subtype.ext
    (SignatureSimplicialBarIndexMotion.one_read (retained M P) (toIdentity M P preserves)
      (motion_fixed M P preserves) x.val _ rfl HEq.rfl)

private theorem sectionCollapse (H : Diagram.{u,u} C) :
    (pre (G := H) (collapseOn M P S)).thenMap (pre (G := H) (sectionOn M P preserves S hasIdentity)) =
      Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

private abbrev R := nativeRealization.functor

private def sectionInverse (H : Diagram.{u,u} C) :
    Inverse (R.map (pre (G := H) (sectionOn M P preserves S hasIdentity))) := by
  let up := pre (G := H) (collapseOn M P S)
  let down := pre (G := H) (sectionOn M P preserves S hasIdentity)
  have homotopy := preMotion (J := H) (motionOn M P preserves S stable)
  have reads : Simplicial.Homotopy (Simplicial.Map.identity _) (down.thenMap up) := by
    rw [pre_comp (G := H) (collapseOn M P S) (sectionOn M P preserves S hasIdentity)]
    simpa only [motionZero, motionOne M P preserves S hasIdentity stable] using homotopy
  exact ⟨R.map up,
    (R.map_comp down up).symm.trans ((nativeRealization.homotopy reads).symm.trans (R.map_id _)),
    (R.map_comp up down).symm.trans ((congrArg R.map (sectionCollapse M P preserves S hasIdentity H)).trans (R.map_id _))⟩

private theorem namesSection :
    compose (sectionOn M P preserves S hasIdentity) (names S (matchPrefix M P)) =
      includeIdentityOn M P preserves S hasIdentity :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    Subtype.ext (Sigma.ext rfl (heq_of_eq (C.id_then x.2)))

/-- The strict identity-tail chart computes the subweight when its
    actual indexed normalization keeps that subweight invariant. -/
def includeIdentityOnInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map (H.map f))) :
    Inverse (R.map (pre (G := H) (includeIdentityOn M P preserves S hasIdentity))) :=
  let left := namesInverse S H (matchPrefix M P) kan (fun x => locality x.back x.marked)
  let right := sectionInverse M P preserves S hasIdentity stable H
  have reads : (pre (G := H) (names S (matchPrefix M P))).thenMap
      (pre (G := H) (sectionOn M P preserves S hasIdentity)) =
      pre (G := H) (includeIdentityOn M P preserves S hasIdentity) :=
    (pre_comp (sectionOn M P preserves S hasIdentity) (names S (matchPrefix M P))).trans
      (congrArg (pre (G := H)) (namesSection M P preserves S hasIdentity))
  reads ▸ nativeRealization.composed left right

/-- The full tail bar and any such invariant subweight agree as
    strict mapping diagrams into local pointwise Kan coefficients. -/
def restrictionInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map (H.map f))) :
    Inverse (R.map (pre (G := H) (inclusion M P S))) := by
  let restrict := pre (G := H) (inclusion M P S)
  let on := pre (G := H) (includeIdentityOn M P preserves S hasIdentity)
  let whole := pre (G := H) (includeIdentity M P preserves)
  have same : restrict.thenMap on = whole :=
    (pre_comp (includeIdentityOn M P preserves S hasIdentity) (inclusion M P S)).trans
      (congrArg (pre (G := H)) (includeIdentity_reads M P preserves S hasIdentity))
  have inv := MarkedTail.includeIdentityInverse M P preserves H kan locality
  have square := (R.map_comp restrict on).symm.trans (congrArg R.map same)
  exact InvertibleSquare.top (square.trans (SignatureSimplicialKanHomotopyCategory.category.id_then (R.map whole)).symm)
    ⟨_, SignatureSimplicialKanHomotopyCategory.category.id_then _, SignatureSimplicialKanHomotopyCategory.category.id_then _⟩
    (includeIdentityOnInverse M P preserves S hasIdentity stable H kan locality) inv

/-- The true relative restriction has all monomorphism lifts with
    the specified maps on the whole original shape subobject. -/
def restrictionTrivial (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map (H.map f))) :
    SignatureSimplicialTrivialExtension.Trivial (pre (G := H) (inclusion M P S)) :=
  SignatureSimplicialWeightRestriction.preTrivial (weight (domains M P)) S H kan
    (restrictionInverse M P preserves S hasIdentity stable H kan locality)

end
end SyntacticCwF.Hammock.MarkedTailRelative
