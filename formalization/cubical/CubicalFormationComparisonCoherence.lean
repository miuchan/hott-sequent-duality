import CubicalDependentCutElimination

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)
open ReflectedTelescope.DependentPiSigma (Section)

variable {original middle new : Presheaf.{0}}
variable {type : Small original} {middleType : Small middle} {newType : Small new}
variable {outer : Map middle original} {change : Map new middle}

/-- Interpret the inverse of the first rebuilt presentation as a
Cartesian comparison over the identity of the middle context. -/
private def inversePresentation (first : Comparison middleType type outer) :
    FamilyMap.Presentation middleType.family.projection (type.reindex outer).family.projection :=
  ⟨first.iso.backward, first.iso.forward, first.iso.forward_backward, first.iso.backward_forward⟩

private theorem inverse_projects (first : Comparison middleType type outer)
    {d : Nat} (value : (type.reindex outer).family.total.At d) :
    first.map.value.apply (first.iso.backward.value.apply value) =
      (type.family.reindexFamilyMap outer).value.apply value := by
  have projected := Fibrant.reindexIso_forward_project first.map first.lift first.preserves
    (first.iso.backward.value.apply value)
  change (type.family.reindexFamilyMap outer).value.apply
    (first.iso.forward.value.apply (first.iso.backward.value.apply value)) = _ at projected
  rw [first.iso.forward_backward] at projected
  exact projected.symm

private theorem factor_projects (next : Comparison newType type (change.thenMap outer))
    {d : Nat} (value : newType.family.total.At d) :
    (type.family.reindexFamilyMap outer).value.apply ((Comparison.factor outer change next).map.value.apply value) =
      next.map.value.apply value := by
  exact (type.family.reindexLift outer).lift_value _ _ (next.map.over value)

/-- Compare two actual Cartesian presentations above the same
original family at composable context maps. The intermediate type
is the selected rebuilt type, including its chosen Kan operations. -/
def compareAlong (first : Comparison middleType type outer)
    (next : Comparison newType type (change.thenMap outer)) :
    Comparison newType middleType change :=
  let factored := Comparison.factor outer change next
  let reversed := inversePresentation first
  ⟨factored.map.thenFamily reversed.encode, factored.lift.thenLift reversed.exactLift,
    FamilyMap.Preserves.thenFamily factored.preserves first.iso.backward_preserves⟩

theorem compareAlong_projects (first : Comparison middleType type outer)
    (next : Comparison newType type (change.thenMap outer)) {d : Nat} (value : newType.family.total.At d) :
    first.map.value.apply ((first.compareAlong next).map.value.apply value) = next.map.value.apply value :=
  (inverse_projects first ((Comparison.factor outer change next).map.value.apply value)).trans (factor_projects next value)

theorem compareAlong_totalMap (first : Comparison middleType type outer)
    (next : Comparison newType type (change.thenMap outer)) :
    (first.compareAlong next).map.value.thenMap first.map.value = next.map.value :=
  Map.equal_of_apply_eq (fun value => compareAlong_projects first next value)

/-- Independently acquired sections compare over the intermediate
presentation when they both project to the actual original section. -/
theorem compareAlong_sections (first : Comparison middleType type outer)
    (next : Comparison newType type (change.thenMap outer))
    {source : Section type} {middleSection : Section middleType} {newSection : Section newType}
    (firstAgrees : Section.Compares first source middleSection)
    (nextAgrees : Section.Compares next source newSection) :
    Section.Compares (first.compareAlong next) middleSection newSection := by
  intro d site
  apply first.lift.ext
  · exact (((first.compareAlong next).map.over (newSection.member.apply site)).trans
      (congrArg change.apply (newSection.indexed site))).trans (middleSection.indexed (change.apply site)).symm
  · exact (compareAlong_projects first next (newSection.member.apply site)).trans
      ((nextAgrees site).trans (firstAgrees (change.apply site)).symm)

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.FormationCompiler.Derivation

open ScheduledRussellProducts (Small)
open ReflectedTelescope.DependentPiSigma (Section)

/-- The actual type reconstructed directly above the final context
compares to the actual type reconstructed above the intermediate one. -/
def rebuildAlong {original middle new : Presheaf.{0}} {type : Small original}
    (form : Derivation original type) (outer : Map middle original) (change : Map new middle) :
    Comparison (form.rebuild (change.thenMap outer)).value (form.rebuild outer).value change :=
  (form.rebuild outer).comparison.compareAlong (form.rebuild (change.thenMap outer)).comparison

theorem rebuildAlong_sections {original middle new : Presheaf.{0}} {type : Small original}
    (form : Derivation original type) (outer : Map middle original) (change : Map new middle)
    (member : Section type) :
    Section.Compares (form.rebuildAlong outer change) (member.rebuilt form outer)
      (member.rebuilt form (change.thenMap outer)) :=
  Comparison.compareAlong_sections (form.rebuild outer).comparison (form.rebuild (change.thenMap outer)).comparison
    (Section.recover_compares _ member) (Section.recover_compares _ member)

section DependentBinder

variable {original middle new : Presheaf.{0}} {domain : Small original} {codomain : Small domain.family.total}
variable (head : Derivation original domain) (tail : Derivation _ codomain)

abbrev rebuildCodomain (outer : Map middle original) :=
  tail.rebuild (head.rebuild outer).comparison.map.value

/-- The two codomain presentations compare over the actual map of
rebuilt domains, hence over the dependency selected by the binder. -/
def rebuildCodomainAlong (outer : Map middle original) (change : Map new middle) :
    Comparison (rebuildCodomain head tail (change.thenMap outer)).value (rebuildCodomain head tail outer).value
      (head.rebuildAlong outer change).map.value :=
  let incidence := Comparison.compareAlong_totalMap (head.rebuild outer).comparison
    (head.rebuild (change.thenMap outer)).comparison
  (rebuildCodomain head tail outer).comparison.compareAlong
    (incidence.symm ▸ (rebuildCodomain head tail (change.thenMap outer)).comparison)

private theorem transported_valueMap {first next : Map new original} {oldType : Small original} {newType : Small new}
    (same : first = next) (comparison : Comparison newType oldType first) :
    (same ▸ comparison : Comparison newType oldType next).map.value = comparison.map.value := by
  subst next
  rfl

theorem rebuildCodomainAlong_totalMap (outer : Map middle original) (change : Map new middle) :
    (head.rebuildCodomainAlong tail outer change).map.value.thenMap
      (rebuildCodomain head tail outer).comparison.map.value =
        (rebuildCodomain head tail (change.thenMap outer)).comparison.map.value := by
  unfold rebuildCodomainAlong
  exact (Comparison.compareAlong_totalMap _ _).trans
    (transported_valueMap _ (rebuildCodomain head tail (change.thenMap outer)).comparison)

end DependentBinder

end NatCubical.Glue.Sections.FormationCompiler.Derivation
