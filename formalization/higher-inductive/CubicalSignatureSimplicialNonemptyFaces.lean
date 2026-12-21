import CubicalSignatureSimplicialHorn
import CubicalSignatureSimplicialMappingObject

namespace NatCubical.Glue.Sections.SignatureSimplicialNonemptyFaces

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialHorn (omitVertex omit_avoids omit_hits)
open SignatureSimplicialOrdinals (strict_of_injective)
open SignatureSimplicialMappingObject (simplexMap)

universe u

variable {n : Nat}

/-- A nonempty ordered face is presented by the actual finite ordinal
    of its retained vertices and its injective order map. -/
structure Chart (kept : Fin (n+1) → Prop) where
  dimension : Nat
  inclusion : OrdinalMap dimension n
  injective : Function.Injective inclusion.value
  image (j : Fin (n+1)) : (∃ i, inclusion.value i = j) ↔ kept j

private theorem omit_injective {m : Nat} (face : Fin (m+2)) : Function.Injective (omitVertex face).value := by
  intro i j same
  have equal := congrArg Fin.val same
  change (if i.val < face.val then i.val else i.val+1) = (if j.val < face.val then j.val else j.val+1) at equal
  apply Fin.ext
  split at equal <;> split at equal <;> omega

/-- Enumerate any nonempty retained set by deleting omitted vertices,
    including arbitrary intersections of actual simplex faces. -/
noncomputable def choose (kept : Fin (n+1) → Prop) (nonempty : ∃ j, kept j) : Chart kept := by
  classical
  induction n with
  | zero =>
    refine ⟨0, OrdinalMap.identity _, fun _ _ same => same, fun rhs => ?_⟩
    obtain ⟨j, existsKept⟩ := nonempty
    have same : j = rhs := Fin.ext (by have := j.isLt; have := rhs.isLt; omega)
    exact ⟨fun _ => same ▸ existsKept, fun _ => ⟨rhs, rfl⟩⟩
  | succ m smaller =>
    by_cases all : ∀ j, kept j
    · exact ⟨m+1, OrdinalMap.identity _, fun _ _ same => same,
        fun j => ⟨fun _ => all j, fun _ => ⟨j, rfl⟩⟩⟩
    · have missing : ∃ j, ¬ kept j := Classical.not_forall.mp all
      let face := Classical.choose missing
      have notKept : ¬ kept face := Classical.choose_spec missing
      have available : ∃ j, kept ((omitVertex face).value j) := by
        obtain ⟨j, keep⟩ := nonempty
        have different : j ≠ face := fun same => notKept (same ▸ keep)
        obtain ⟨i, hits⟩ := omit_hits different
        exact ⟨i, hits.symm ▸ keep⟩
      let smallerFace := smaller (fun i => kept ((omitVertex face).value i)) available
      refine ⟨smallerFace.dimension, smallerFace.inclusion.comp (omitVertex face),
        (omit_injective face).comp smallerFace.injective, ?_⟩
      intro j
      constructor
      · rintro ⟨i, hits⟩
        exact hits ▸ (smallerFace.image (smallerFace.inclusion.value i)).mp ⟨i, rfl⟩
      · intro keep
        have different : j ≠ face := fun same => notKept (same ▸ keep)
        obtain ⟨small, hits⟩ := omit_hits different
        obtain ⟨i, named⟩ := (smallerFace.image small).mpr (hits.symm ▸ keep)
        exact ⟨i, (congrArg (omitVertex face).value named).trans hits⟩

variable {kept : Fin (n+1) → Prop} (chart : Chart kept)

def face (kept : Fin (n+1) → Prop) : Subobject (SignatureBisimplicialSkeletalAttachment.representable.{u} n) where
  holds point := ∀ j, kept (point.down.value j)
  restrict shape _ within := fun j => within (shape.value j)

private noncomputable def pick {m : Nat} (a : OrdinalMap m n) (lands : ∀ j, kept (a.value j)) :
    (i : Fin (m+1)) → {j : Fin (chart.dimension+1) // chart.inclusion.value j = a.value i} :=
  fun i => ⟨Classical.choose ((chart.image (a.value i)).mpr (lands i)),
    Classical.choose_spec ((chart.image (a.value i)).mpr (lands i))⟩

/-- The actual unique ordinal factor through the retained vertices. -/
noncomputable def factor {m : Nat} (a : OrdinalMap m n) (lands : ∀ j, kept (a.value j)) :
    OrdinalMap m chart.dimension where
  value i := (pick chart a lands i).val
  mono {i j} order := by
    have upper := a.mono order
    rw [← (pick chart a lands i).property, ← (pick chart a lands j).property] at upper
    by_cases good : (pick chart a lands i).val ≤ (pick chart a lands j).val
    · exact good
    · have reversed : (pick chart a lands j).val < (pick chart a lands i).val := Nat.lt_of_not_ge good
      exact False.elim (Nat.not_lt_of_ge upper (strict_of_injective chart.inclusion chart.injective reversed))

theorem factor_reads {m : Nat} (a : OrdinalMap m n) (lands : ∀ j, kept (a.value j)) :
    (factor chart a lands).comp chart.inclusion = a :=
  SignatureSimplicialOrdinals.ext (fun i => (pick chart a lands i).property)

/-- A horn-face intersection has the strict simplicial chart of its
    entire retained simplex, with its original inclusion. -/
def name : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable.{u} chart.dimension) (face.{u} kept).domain where
  apply point := ⟨⟨point.down.comp chart.inclusion⟩, fun j =>
    (chart.image (chart.inclusion.value (point.down.value j))).mp ⟨_, rfl⟩⟩
  natural _ _ := rfl

theorem name_include :
    (name.{u} chart).thenMap (face.{u} kept).include_ = simplexMap chart.inclusion := rfl

noncomputable def read : Simplicial.Map (face.{u} kept).domain (SignatureBisimplicialSkeletalAttachment.representable.{u} chart.dimension) where
  apply point := ⟨factor chart point.val.down point.property⟩
  natural shape point := by
    apply congrArg ULift.up
    apply SignatureSimplicialOrdinals.ext
    intro i
    apply chart.injective
    exact ((pick chart ((shape.comp point.val.down)) (fun j => point.property (shape.value j)) i).property).trans
      (pick chart point.val.down point.property (shape.value i)).property.symm

noncomputable def inverse : Inverse (E := Simplicial.category) (name.{u} chart) where
  inv := read.{u} chart
  forward_inv := Simplicial.Map.ext fun _point => congrArg ULift.up (SignatureSimplicialOrdinals.ext fun i =>
    chart.injective (congrArg (fun map => map.value i) (factor_reads chart _ _)))
  inv_forward := Simplicial.Map.ext fun point => Subtype.ext (congrArg ULift.up (factor_reads chart point.val.down point.property))

end NatCubical.Glue.Sections.SignatureSimplicialNonemptyFaces
