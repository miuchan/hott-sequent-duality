import CubicalRelativeEquivalenceComposition
import CubicalRussellPathEquivalencePull

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w x y

namespace Data.GlueComparison

/-- All computational data of the comparison are the two component maps. -/
theorem ext_components {small : Presheaf.{v}} {large : Presheaf.{w}}
    {smallFace : Face small} {largeFace : Face large}
    {first : Data.{v,u} small smallFace} {next : Data.{w,x} large largeFace} {change : Map small large}
    {left right : GlueComparison first next change} (base : left.base = right.base) (part : left.part = right.part) :
    left = right := by
  cases left
  cases right
  cases base
  cases part
  rfl

end Data.GlueComparison

namespace RelativeEquivalence

variable {base : Presheaf.{v}} {middle : Presheaf.{w}} {small : Presheaf.{x}}
variable {source target : Fibrant.{v,u} base} (original : RelativeEquivalence source target)

def relabel {base : Presheaf.{v}} {first next source target : Fibrant.{v,u} base}
    (sameSource : first = source) (sameTarget : next = target) (equivalence : RelativeEquivalence first next) :
    RelativeEquivalence source target := by
  subst source target
  exact equivalence

theorem relabel_heq {base : Presheaf.{v}} {first next source target : Fibrant.{v,u} base}
    (sameSource : first = source) (sameTarget : next = target) (equivalence : RelativeEquivalence first next) :
    HEq (relabel sameSource sameTarget equivalence) equivalence := by
  subst source target
  rfl

/-- A relative presentation which projects literal members and preserves
    the original extension is the canonical pullback, even if initially
    typed through different but equal endpoint codes. -/
theorem relabel_eq_of_comparison {change : Map small base}
    {localSource localTarget : Fibrant.{x,u} small}
    (sourceEq : localSource = source.reindex change) (targetEq : localTarget = target.reindex change)
    (model : RelativeEquivalence localSource localTarget)
    (comparison : Data.GlueComparison (Data.fullFibreData model.forward) (Data.fullFibreData original.forward) change)
    (partLiteral : ∀ {e} (member : localSource.family.total.At e),
      HEq (comparison.part.value.apply member).2 member.2)
    (baseLiteral : ∀ {e} (member : localTarget.family.total.At e),
      HEq (comparison.base.value.apply member).2 member.2)
    (preserves : comparison.PreservesFibreExtension model.fibreExtension original.fibreExtension) :
    relabel sourceEq targetEq model = original.reindex change := by
  subst localSource localTarget
  have parts : comparison.part = source.family.reindexFamilyMap change := by
    apply FamilyMap.equal_of_value_eq
    intro e member
    exact Sigma.ext (comparison.part.over member) (partLiteral member)
  have bases : comparison.base = target.family.reindexFamilyMap change := by
    apply FamilyMap.equal_of_value_eq
    intro e member
    exact Sigma.ext (comparison.base.over member) (baseLiteral member)
  have agrees : ∀ {e : Nat} (member : (source.reindex change).family.total.At e),
      (target.family.reindexFamilyMap change).value.apply (model.forward.value.apply member) =
      original.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member) := by
    intro e member
    exact (congrArg (fun map => map.value.apply (model.forward.value.apply member)) bases).symm.trans
      ((comparison.forward member).trans
        (congrArg original.forward.value.apply
          (congrArg (fun (map : FamilyMap (source.reindex change).family.projection source.family.projection change) =>
            map.value.apply member) parts)))
  let canonical := original.comparisonOver change model agrees
  have comparisons : comparison = canonical := Data.GlueComparison.ext_components bases parts
  have keeps : canonical.PreservesFibreExtension model.fibreExtension original.fibreExtension := by
    rw [← comparisons]
    exact preserves
  exact original.reindex_eq_of_preserves change model agrees keeps

variable (change : Map middle base) (further : Map small middle)

theorem reindex_compose :
    relabel (source.reindex_compose change further) (target.reindex_compose change further)
      ((original.reindex change).reindex further) = original.reindex (further.thenMap change) :=
  original.relabel_eq_of_comparison (source.reindex_compose change further) (target.reindex_compose change further)
    ((original.reindex change).reindex further)
    (((original.reindex change).reindexComparison further).thenComparison (original.reindexComparison change))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl) (original.reindex_twice_preservesExtension change further)

theorem reindex_compose_heq :
    HEq ((original.reindex change).reindex further) (original.reindex (further.thenMap change)) :=
  (relabel_heq (source.reindex_compose change further) (target.reindex_compose change further)
    ((original.reindex change).reindex further)).symm.trans (heq_of_eq (original.reindex_compose change further))

end RelativeEquivalence

end NatCubical.Glue.Sections
