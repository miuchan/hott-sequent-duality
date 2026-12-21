import CubicalSignatureSimplicialWeightVertex

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightZeroSkeleton

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialRepresentableWeight (Weight diagram)
open SignatureSimplicialWeightSkeleta (lastSource stage cell cellValue intoWeight present)
open SignatureSimplicialWeightCellGluing (glue onCell)
open SignatureSimplicialWeightVertex (summand zeroOrdinal zeroOrdinal_unique)
open SignatureSimplicialWeightLifting (ontoZero)
open SignatureSimplicialNondegenerate (Nondegenerate)
open SignatureSimplicialMappingObject (product)

universe u
noncomputable section

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {C : SortCategory.{u,u}} (W : Weight C)

/-- The whole represented summand of a vertex inside the zero
    skeleton, including all of its original degeneracies. -/
def name (q : W.shapes.grade 0) : Transformation (homDiagram (lastSource W q)) (stage W 1) where
  component Y := ⟨fun {n} f => ⟨cellValue W q f (zeroOrdinal n),
    Nat.lt_succ_of_le (SignatureSimplicialNondegenerate.dimension_le_of_restrict (zeroOrdinal n) q)⟩,
    fun a f => Subtype.ext ((congrArg (fun b => cellValue W q f b)
      (zeroOrdinal_unique (a.comp (zeroOrdinal _))).symm).trans
        (((SignatureSimplicialRepresentableWeight.space W Y).comp a (zeroOrdinal _) ⟨q, f⟩).symm))⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext
    (((SignatureSimplicialRepresentableWeight.post W f).natural (zeroOrdinal _) ⟨q, x⟩).symm)

theorem name_reads (q : W.shapes.grade 0) : compose (name W q) (intoWeight W 1) = summand W q :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

variable {F : Diagram.{u,u} C} (family : ∀ q : W.shapes.grade 0, Transformation (homDiagram (lastSource W q)) F)

private def cells : SignatureSimplicialWeightCellGluing.Data W F Simplicial.Point 0 where
  old := ⟨fun _ => ⟨fun x => (Nat.not_lt_zero _ x.1.property).elim, fun _ x => (Nat.not_lt_zero _ x.1.property).elim⟩,
    fun _ => Simplicial.Map.ext fun x => (Nat.not_lt_zero _ x.1.property).elim⟩
  fresh q _ := ⟨fun _ => ((family q).component (lastSource W q)).apply (C.id _), fun a _ =>
    ((family q).component (lastSource W q)).natural a (C.id _)⟩
  boundary _ _ {_} shape wall _ := (wall (ontoZero shape)).elim

/-- Maps specified on all represented vertices assemble on the actual
    zero skeleton without changing their simplicial degeneracies. -/
def assemble : Transformation (stage W 1) F where
  component Y := ⟨fun x => (glue W F Simplicial.Point 0 (cells W family)).component Y |>.apply (x, PUnit.unit),
    fun a x => ((glue W F Simplicial.Point 0 (cells W family)).component Y).natural a (x, PUnit.unit)⟩
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (x, PUnit.unit)) ((glue W F Simplicial.Point 0 (cells W family)).natural f)

theorem assemble_reads (q : W.shapes.grade 0) : compose (name W q) (assemble W family) = family q := by
  have active : Nondegenerate W.shapes q :=
    (SignatureSimplicialNondegenerate.nondegenerate_iff q).mpr
      (Nat.eq_zero_of_le_zero (SignatureSimplicialNondegenerate.Form.normalize q).degree_le)
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n f
  have reads := congrArg (fun m => m.apply (n := n) (C.id (lastSource W q))) ((family q).natural f)
  exact (onCell W F Simplicial.Point 0 (cells W family) Y q active f (zeroOrdinal n) PUnit.unit).trans
    (reads.symm.trans (congrArg ((family q).component Y).apply (C.id_then f)))

/-- Equality of two maps on the zero skeleton is determined by the
    entire represented summands of its degree-zero generators. -/
theorem ext {a b : Transformation (stage W 1) F}
    (same : ∀ q, compose (name W q) a = compose (name W q) b) : a = b := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  let named := present W x.val (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.property))
  have rep : ((name W named.chain).component Y).apply (n := n) named.name = x :=
    Subtype.ext ((congrArg (fun z => cellValue W named.chain named.name z) (zeroOrdinal_unique named.index).symm).trans named.reads)
  exact (congrArg (a.component Y).apply rep).symm.trans
    ((congrArg (fun t => (t.component Y).apply (n := n) named.name) (same named.chain)).trans
      (congrArg (b.component Y).apply rep))

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightZeroSkeleton
