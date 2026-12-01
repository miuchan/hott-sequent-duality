import CubicalDisplayedGlueBaseChange
import CubicalRelativeEquivalenceCoherence

namespace NatCubical.Glue.Sections

universe u v w

namespace Data.GlueComparison

def identity {context : Presheaf.{0}} {face : Face context} (data : Data.{0,u} context face) :
    GlueComparison data data (Map.identityMap context) where
  face _ := Iff.rfl
  base := FamilyMap.identityFamily data.baseOver
  part := FamilyMap.identityFamily data.partOver
  forward _ := rfl

theorem identity_familyMap {context : Presheaf.{0}} {face : Face context} (data : Data.{0,u} context face) :
    (identity data).familyMap = FamilyMap.identityFamily data.contextMap := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  exact Sigma.ext rfl (heq_of_eq (Data.Value.ext_components rfl (fun _ _ => rfl)))

theorem identity_preservesExtension {context : Presheaf.{0}} {face : Face context}
    {data : Data.{0,u} context face}
    (extension : Data.FibreExtension (data := data) (cof := cof)) :
    (identity data).PreservesFibreExtension extension extension := by
  intro d base extent active nextActive allowed boundary
  have same : (identity data).mapFibreBoundary boundary = boundary :=
    eq_of_heq (Data.FibreBoundary.heq_fields rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  change (_, _) = ((extension.extend base extent active allowed ((identity data).mapFibreBoundary boundary)).piece,
    (extension.extend base extent active allowed ((identity data).mapFibreBoundary boundary)).path)
  rw [same]
  rfl

end Data.GlueComparison

namespace DisplayedGlueInput

variable {source middle old : Presheaf.{0}}
  {first : DisplayedGlueInput.{u} source} {between : DisplayedGlueInput.{v} middle} {last : DisplayedGlueInput.{w} old}
  {initialChange : Map source middle} {finalChange : Map middle old}

/-- The actual comparison on normalized carriers, via both presentations
of the full raw value. -/
def normalizedComparison {change : Map source old}
    (comparison : Data.GlueComparison first.glueData last.glueData change) :
    FamilyMap first.normalizedGlueFamily.projection last.normalizedGlueFamily.projection change :=
  (first.normalizedPresentation.encode.thenFamily comparison.familyMap).thenFamily last.normalizedPresentation.decode

theorem normalizedComparison_identity (input : DisplayedGlueInput.{u} source) :
    normalizedComparison (Data.GlueComparison.identity input.glueData) =
      FamilyMap.identityFamily input.normalizedGlueFamily.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  have same := congrArg (fun map => map.value.apply (input.normalizedGlueEncode.apply value))
    (Data.GlueComparison.identity_familyMap input.glueData)
  exact (congrArg input.normalizedGlueDecode.apply same).trans (input.normalizedPresentation.decode_encode value)

/-- Composition agrees on every normalized value, including its complete
partial section when the root itself is inactive. -/
theorem normalizedComparison_then
    (initial : Data.GlueComparison first.glueData between.glueData initialChange)
    (final : Data.GlueComparison between.glueData last.glueData finalChange) :
    normalizedComparison (initial.thenGlue final) =
      (normalizedComparison initial).thenFamily (normalizedComparison final) := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  let raw := first.normalizedGlueEncode.apply value
  let atMiddle := initial.familyMap.value.apply raw
  exact (congrArg last.normalizedGlueDecode.apply (initial.value_then final raw)).trans
    (congrArg (fun a => last.normalizedGlueDecode.apply (final.familyMap.value.apply a))
      (between.normalizedGlueEncode_decode atMiddle).symm)

end DisplayedGlueInput

namespace DisplayedGlueInput

variable {source old : Presheaf.{0}} (input : DisplayedGlueInput.{u} old)

private theorem tests_equal {context : Presheaf.{0}} {face : Face context} {first last : face.Test}
    (equal : ∀ {d} (p : context.At d), first.exposed p = last.exposed p) : first = last := by
  cases first
  cases last
  rw [Face.Test.mk.injEq]
  exact funext fun _ => funext fun p => equal p

/-- Once the component types and tests are identified, a forward square
projecting literal component members determines the pulled input. -/
private theorem reindex_eq_of_comparison (change : Map source old) (model : DisplayedGlueInput.{u} source)
    (faces : model.face = input.face.pull change)
    (bases : model.base = input.base.reindex change)
    (parts : HEq model.part (input.part.reindex (input.face.contextMap change)))
    (tests : ∀ {d} (p : source.At d), model.test.exposed p = input.test.exposed (change.apply p))
    (compare : Data.GlueComparison model.glueData input.glueData change)
    (baseMembers : ∀ {d} (value : model.base.family.total.At d), HEq (compare.base.value.apply value).2 value.2)
    (partMembers : ∀ {d} (value : model.part.family.total.At d), HEq (compare.part.value.apply value).2 value.2) :
    model = input.reindex change := by
  rcases model with ⟨face, base, part, forward, over, test, presented⟩
  change face = input.face.pull change at faces
  subst face
  change base = input.base.reindex change at bases
  subst base
  change HEq part (input.part.reindex (input.face.contextMap change)) at parts
  have partsEq := eq_of_heq parts
  subst part
  let canonical := input.reindexComparison change
  have sameBase : compare.base.value = canonical.base.value := by
    apply Map.equal_of_apply_eq
    intro d value
    exact Sigma.ext (compare.base.over value) (baseMembers value)
  have samePart : compare.part.value = canonical.part.value := by
    apply Map.equal_of_apply_eq
    intro d value
    exact Sigma.ext (Subtype.ext (compare.part.over value)) (partMembers value)
  have forwardEq : forward = (input.reindex change).forward := by
    apply Map.equal_of_apply_eq
    intro d value
    apply (input.base.family.reindexLift change).ext
    · exact (over value).trans (((input.reindex change).over value).symm)
    have before := congrArg (fun map => map.apply (forward.apply value)) sameBase
    have index := congrArg (fun map => map.apply value) samePart
    exact before.symm.trans ((compare.forward value).trans
      ((congrArg input.forward.apply index).trans (canonical.forward value).symm))
  have testsEq : test = (input.reindex change).test := tests_equal tests
  cases forwardEq
  cases testsEq
  rfl

theorem reindex_identity :
    input.reindex (Map.identityMap old) = input :=
  (input.reindex_eq_of_comparison (Map.identityMap old) input rfl input.base.reindex_identity.symm
    (heq_of_eq input.part.reindex_identity.symm) (fun _ => rfl) (Data.GlueComparison.identity input.glueData)
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)).symm

theorem reindex_compose {middle : Presheaf.{0}} (change : Map middle old) (further : Map source middle) :
    (input.reindex change).reindex further = input.reindex (further.thenMap change) :=
  input.reindex_eq_of_comparison (further.thenMap change) ((input.reindex change).reindex further)
    rfl (input.base.reindex_compose change further)
    (heq_of_eq (input.part.reindex_compose (input.face.contextMap change)
      ((input.face.pull change).contextMap further)))
    (fun _ => rfl) (((input.reindex change).reindexComparison further).thenGlue (input.reindexComparison change))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

private theorem comparison_relabel {model : DisplayedGlueInput.{u} source}
    (change : Map source old) (same : model = input.reindex change)
    (compare : Data.GlueComparison model.glueData input.glueData change)
    (baseMembers : ∀ {d} (value : model.base.family.total.At d), HEq (compare.base.value.apply value).2 value.2)
    (partMembers : ∀ {d} (value : model.part.family.total.At d), HEq (compare.part.value.apply value).2 value.2) :
    HEq compare (input.reindexComparison change) := by
  subst model
  apply heq_of_eq
  apply Data.GlueComparison.ext_components
  · apply FamilyMap.equal_of_value_eq
    intro d value
    exact Sigma.ext (compare.base.over value) (baseMembers value)
  · apply FamilyMap.equal_of_value_eq
    intro d value
    exact Sigma.ext (Subtype.ext (compare.part.over value)) (partMembers value)

theorem reindexComparison_identity :
    HEq (input.reindexComparison (Map.identityMap old)) (Data.GlueComparison.identity input.glueData) :=
  (input.comparison_relabel (Map.identityMap old) input.reindex_identity.symm
    (Data.GlueComparison.identity input.glueData) (fun _ => HEq.rfl) (fun _ => HEq.rfl)).symm

theorem reindexComparison_then {middle : Presheaf.{0}} (change : Map middle old) (further : Map source middle) :
    HEq (input.reindexComparison (further.thenMap change))
      (((input.reindex change).reindexComparison further).thenGlue (input.reindexComparison change)) :=
  (input.comparison_relabel (further.thenMap change) (input.reindex_compose change further)
    (((input.reindex change).reindexComparison further).thenGlue (input.reindexComparison change))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)).symm

private theorem normalizedComparison_relabel {model next : DisplayedGlueInput.{u} source}
    {change : Map source old} (same : model = next)
    {firstCompare : Data.GlueComparison model.glueData input.glueData change}
    {nextCompare : Data.GlueComparison next.glueData input.glueData change}
    (comparisons : HEq firstCompare nextCompare) :
    HEq (normalizedComparison firstCompare) (normalizedComparison nextCompare) := by
  subst next
  cases comparisons
  rfl

/-- The comparison over the identity is itself the identity after the
literal identification of the input records. -/
theorem normalizedGlueReindexMap_identity :
    HEq (input.normalizedGlueReindexMap (Map.identityMap old))
      (FamilyMap.identityFamily input.normalizedGlueFamily.projection) :=
  (input.normalizedComparison_relabel input.reindex_identity input.reindexComparison_identity).trans
    (heq_of_eq (normalizedComparison_identity input))

/-- Reindexing directly and in two steps induces the same actual
comparison on the entire normalized carrier after identifying the inputs. -/
theorem normalizedGlueReindexMap_then {middle : Presheaf.{0}} (change : Map middle old) (further : Map source middle) :
    HEq (input.normalizedGlueReindexMap (further.thenMap change))
      (((input.reindex change).normalizedGlueReindexMap further).thenFamily (input.normalizedGlueReindexMap change)) :=
  (input.normalizedComparison_relabel (input.reindex_compose change further).symm
    (input.reindexComparison_then change further)).trans
    (heq_of_eq (normalizedComparison_then ((input.reindex change).reindexComparison further)
      (input.reindexComparison change)))

private theorem extension_relabel {model : DisplayedGlueInput.{u} source}
    (change : Map source old) (same : model = input.reindex change)
    (compare : Data.GlueComparison model.glueData input.glueData change)
    (comparisonEq : HEq compare (input.reindexComparison change))
    (extension : Data.FibreExtension (data := input.glueData) (cof := cof))
    (selected : Data.FibreExtension (data := model.glueData) (cof := cof))
    (keeps : compare.PreservesFibreExtension selected extension) :
    HEq selected (input.reindexExtension change extension) := by
  subst model
  cases comparisonEq
  exact heq_of_eq ((input.reindexComparison change).extension_unique (input.reindexBaseLift change) (input.reindexPartLift change)
    extension keeps (input.reindexExtension_preserves change extension))

theorem reindexExtension_identity (extension : Data.FibreExtension (data := input.glueData) (cof := cof)) :
    HEq (input.reindexExtension (Map.identityMap old) extension) extension :=
  (input.extension_relabel (Map.identityMap old) input.reindex_identity.symm
    (Data.GlueComparison.identity input.glueData) input.reindexComparison_identity.symm
    extension extension (Data.GlueComparison.identity_preservesExtension extension)).symm

theorem reindexExtension_then {middle : Presheaf.{0}} (change : Map middle old) (further : Map source middle)
    (extension : Data.FibreExtension (data := input.glueData) (cof := cof)) :
    HEq ((input.reindex change).reindexExtension further (input.reindexExtension change extension))
      (input.reindexExtension (further.thenMap change) extension) :=
  input.extension_relabel (further.thenMap change) (input.reindex_compose change further)
    (((input.reindex change).reindexComparison further).thenGlue (input.reindexComparison change))
    (input.reindexComparison_then change further).symm extension
    ((input.reindex change).reindexExtension further (input.reindexExtension change extension))
    (((input.reindex change).reindexComparison further).preservesExtension_then (input.reindexComparison change)
      ((input.reindex change).reindexExtension_preserves further (input.reindexExtension change extension))
      (input.reindexExtension_preserves change extension))

private theorem normalizedCode_relabel {context : Presheaf.{0}} {first next : DisplayedGlueInput.{u} context}
    (same : first = next)
    {before : Data.FibreExtension (data := first.glueData) (cof := Cofibrations.original)}
    {after : Data.FibreExtension (data := next.glueData) (cof := Cofibrations.original)}
    (chosen : HEq before after) :
    first.normalizedGlueCode before = next.normalizedGlueCode after := by
  subst next
  cases chosen
  rfl

theorem normalizedGlueCode_reindex_identity (extension : Data.FibreExtension (data := input.glueData)
    (cof := Cofibrations.original)) :
    (input.reindex (Map.identityMap old)).normalizedGlueCode
        (input.reindexExtension (Map.identityMap old) extension) = input.normalizedGlueCode extension :=
  normalizedCode_relabel input.reindex_identity (input.reindexExtension_identity extension)

/-- Rebuilding after two parameter changes gives the same normalized code
as rebuilding once after their composite, including the chosen Kan. -/
theorem normalizedGlueCode_reindex_then {middle : Presheaf.{0}} (change : Map middle old) (further : Map source middle)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    ((input.reindex change).reindex further).normalizedGlueCode
        ((input.reindex change).reindexExtension further (input.reindexExtension change extension)) =
      (input.reindex (further.thenMap change)).normalizedGlueCode
        (input.reindexExtension (further.thenMap change) extension) :=
  normalizedCode_relabel (input.reindex_compose change further) (input.reindexExtension_then change further extension)

end DisplayedGlueInput

end NatCubical.Glue.Sections
