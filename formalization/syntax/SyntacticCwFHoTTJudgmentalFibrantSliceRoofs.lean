import SyntacticCwFHoTTJudgmentalFibrantSlice
import SyntacticCwFHoTTJudgmentalSectionRoofs

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (SectionRoof sections)

variable {B : TelescopeContext}

/-- A cocycle in the fibrant slice has a fixed terminal domain, namely the
    identity on the original base. -/
abbrev SliceRoof (target : Object B) := Cocycle (D := category B) Marked (terminal B) target

abbrev AmbientSectionRoof (target : Object B) := SectionRoof (D := Judgmental.category) RoofDenominator (over := target.projection)

private theorem readsTerminal {X : Object B} (f : Arrow X (terminal B)) : f.value = X.projection :=
  (Judgmental.category.then_id f.value).symm.trans f.over

/-- The marked left leg determines the actual displayed base map of the apex. -/
def readSectionRoof {target : Object B} (roof : AmbientSectionRoof target) : SliceRoof target where
  apex := ⟨roof.val.apex, roof.val.left, roof.val.cover.1⟩
  left := ⟨roof.val.left, Judgmental.category.then_id roof.val.left⟩
  right := ⟨roof.val.right, roof.property⟩
  cover := (roofDenominator_iff_acyclic roof.val.left).mp roof.val.cover

def writeSectionRoof {target : Object B} (roof : SliceRoof target) : AmbientSectionRoof target :=
  ⟨⟨roof.apex.total, roof.left.value, roof.right.value, (roofDenominator_iff_acyclic roof.left.value).mpr roof.cover⟩,
    roof.right.over.trans (readsTerminal roof.left).symm⟩

@[simp] theorem write_readSectionRoof {target : Object B} (roof : AmbientSectionRoof target) :
    writeSectionRoof (readSectionRoof roof) = roof := rfl

@[simp] theorem read_writeSectionRoof {target : Object B} (roof : SliceRoof target) :
    readSectionRoof (writeSectionRoof roof) = roof := by
  obtain ⟨⟨total, projection, displayed⟩, ⟨left, over⟩, ⟨right, rightOver⟩, marked⟩ := roof
  have same : left = projection := (Judgmental.category.then_id left).symm.trans over
  subst left
  rfl

/-- The identification preserves the actual refinements as well as the
    chosen two legs. -/
def readSectionRoofs (target : Object B) :
    Functor (sections (D := Judgmental.category) RoofDenominator (over := target.projection))
      (Cocycle.category (D := category B) Marked (terminal B) target) where
  obj := readSectionRoof
  map f := ⟨⟨f.value, f.left⟩, Arrow.ext f.left, Arrow.ext f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def writeSectionRoofs (target : Object B) :
    Functor (Cocycle.category (D := category B) Marked (terminal B) target)
      (sections (D := Judgmental.category) RoofDenominator (over := target.projection)) where
  obj := writeSectionRoof
  map f := ⟨f.value.value, congrArg Arrow.value f.left, congrArg Arrow.value f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem sliceRoofMap_heq {target : Object B} {first next first' next' : SliceRoof target}
    (source : first = first') (destination : next = next')
    {f : Cocycle.Refinement (D := category B) Marked first next}
    {g : Cocycle.Refinement (D := category B) Marked first' next'}
    (same : HEq f.value.value g.value.value) : HEq f g := by
  cases source
  cases destination
  have eq : f.value = g.value := Arrow.ext (eq_of_heq same)
  exact heq_of_eq (Cocycle.Refinement.ext (D := category B) Marked (one := f) (two := g) eq)

private theorem ambientRoofMap_heq {target : Object B} {first next first' next' : AmbientSectionRoof target}
    (source : first = first') (destination : next = next')
    {f : Cocycle.Refinement (D := Judgmental.category) RoofDenominator first.val next.val}
    {g : Cocycle.Refinement (D := Judgmental.category) RoofDenominator first'.val next'.val}
    (same : HEq f.value g.value) : HEq f g := by
  cases source
  cases destination
  exact heq_of_eq (Cocycle.Refinement.ext (D := Judgmental.category) RoofDenominator (one := f) (two := g) (eq_of_heq same))

/-- Reading and writing strict section roofs are inverse functors. -/
theorem sectionRoofs_read_write (target : Object B) :
    (writeSectionRoofs target).comp (readSectionRoofs target) = Nerve.identity (Cocycle.category (D := category B) Marked (terminal B) target) := by
  apply Functor.ext_pointwise read_writeSectionRoof
  intro a b map
  exact sliceRoofMap_heq (read_writeSectionRoof a) (read_writeSectionRoof b) HEq.rfl

theorem sectionRoofs_write_read (target : Object B) :
    (readSectionRoofs target).comp (writeSectionRoofs target) =
      Nerve.identity (sections (D := Judgmental.category) RoofDenominator (over := target.projection)) := by
  apply Functor.ext_pointwise write_readSectionRoof
  intro a b map
  exact ambientRoofMap_heq (write_readSectionRoof a) (write_readSectionRoof b) HEq.rfl

theorem read_write_simplex {target : Object B} {degree : Nat}
    (simplex : Nerve.Simplex (Cocycle.category (D := category B) Marked (terminal B) target) degree) :
    Nerve.map (readSectionRoofs target) (Nerve.map (writeSectionRoofs target) simplex) = simplex :=
  congrArg (Nerve.map · simplex) (sectionRoofs_read_write target)

theorem write_read_simplex {target : Object B} {degree : Nat}
    (simplex : Nerve.Simplex (sections (D := Judgmental.category) RoofDenominator (over := target.projection)) degree) :
    Nerve.map (writeSectionRoofs target) (Nerve.map (readSectionRoofs target) simplex) = simplex :=
  congrArg (Nerve.map · simplex) (sectionRoofs_write_read target)

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice
