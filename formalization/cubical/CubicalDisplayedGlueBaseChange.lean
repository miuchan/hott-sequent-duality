import CubicalRelativeEquivalenceReindex
import CubicalRussellConnectionPresentation
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.DisplayedGlueInput

open BoundSides (CubeSub Dimension)

universe u

variable {old new : Presheaf.{0}} (input : DisplayedGlueInput.{u} old) (change : Map new old)

private abbrev changedPart := input.part.reindex (input.face.contextMap change)
private abbrev changedBase := input.base.reindex change
private abbrev partProjection := input.part.family.reindexFamilyMap (input.face.contextMap change)
private abbrev baseProjection := input.base.family.reindexFamilyMap change

private abbrev projectedForward : Map (changedPart input change).family.total input.base.family.total :=
  (partProjection input change).value.thenMap input.forward

private theorem forwardAt (value : (changedPart input change).family.total.At d) :
    ((projectedForward input change).apply value).1 = change.apply value.1.val :=
  input.over ((partProjection input change).value.apply value)

private def reindexForward : Map (changedPart input change).family.total (changedBase input change).family.total where
  apply value := (input.base.family.reindexLift change).lift value.1.val
    ((projectedForward input change).apply value) (forwardAt input change value)
  natural value sub := by
    let lifted := (input.base.family.reindexLift change).lift value.1.val
      ((projectedForward input change).apply value) (forwardAt input change value)
    let moved := (changedPart input change).family.total.restrict value sub
    refine (input.base.family.reindexLift change).ext rfl ?_
    exact ((baseProjection input change).value.natural lifted sub).symm.trans
      ((congrArg (fun out => input.base.family.total.restrict out sub)
        ((input.base.family.reindexLift change).lift_value _ _ _)).trans
        (((projectedForward input change).natural value sub).trans
          ((input.base.family.reindexLift change).lift_value moved.1.val _ _).symm))

private theorem reindexPresented (parameter : new.At d) :
    ∃ guard : Dimension d, Extent.atParameter (input.face.pull change) parameter = Extent.formula guard := by
  obtain ⟨guard, presented⟩ := input.presented (change.apply parameter)
  refine ⟨guard, ?_⟩
  apply Extent.ext_holds
  intro e sub
  change input.face.holds (change.apply (new.restrict parameter sub)) ↔ (Extent.formula guard).holds sub
  rw [← change.natural]
  exact (congrArg (fun extent => extent.holds sub) presented).to_iff

/-- Pull back both displayed inputs and the forward map, at each actual
parameter and each generalized cube of its face. -/
def reindex : DisplayedGlueInput.{u} new where
  face := input.face.pull change
  base := changedBase input change
  part := changedPart input change
  forward := reindexForward input change
  over _ := rfl
  test := Face.Test.baseChange input.face change input.test
  presented := reindexPresented input change

def reindexComparison : Data.GlueComparison (input.reindex change).glueData input.glueData change where
  face _ := Iff.rfl
  base := baseProjection input change
  part := ⟨(partProjection input change).value, fun _ => rfl⟩
  forward value := (input.base.family.reindexLift change).lift_value value.1.val _ (forwardAt input change value)

def reindexBaseLift : (input.reindexComparison change).base.Lift :=
  input.base.family.reindexLift change

private theorem partVisible {parameter : new.At d} {value : input.part.family.total.At d}
    (same : value.1.val = change.apply parameter) : (input.face.pull change).holds parameter := by
  change input.face.holds (change.apply parameter)
  exact same ▸ value.1.property

def reindexPartLift : (input.reindexComparison change).part.Lift where
  lift parameter value same :=
    (input.part.family.reindexLift (input.face.contextMap change)).lift
      ⟨parameter, partVisible input change same⟩ value (Subtype.ext same)
  lift_parameter _ _ _ := rfl
  lift_value _ _ _ := (input.part.family.reindexLift (input.face.contextMap change)).lift_value _ _ _
  ext names pieces := (input.part.family.reindexLift (input.face.contextMap change)).ext (Subtype.ext names) pieces

def reindexExtension {cof : Cofibrations} (extension : Data.FibreExtension (data := input.glueData) (cof := cof)) :
    Data.FibreExtension (data := (input.reindex change).glueData) (cof := cof) :=
  (input.reindexComparison change).liftExtension (input.reindexBaseLift change) (input.reindexPartLift change) extension

theorem reindexExtension_preserves {cof : Cofibrations}
    (extension : Data.FibreExtension (data := input.glueData) (cof := cof)) :
    (input.reindexComparison change).PreservesFibreExtension (input.reindexExtension change extension) extension :=
  (input.reindexComparison change).liftExtension_preserves (input.reindexBaseLift change)
    (input.reindexPartLift change) extension

private abbrev chosenRaw (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :=
  input.glueData.cchmGlueKan input.base.kan input.part.kan input.test input.presented extension

theorem reindex_raw_preserves (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    (input.reindexComparison change).familyMap.Preserves
      (chosenRaw (input.reindex change) (input.reindexExtension change extension)) (chosenRaw input extension) :=
  (input.reindexComparison change).cchmGlueKan_preserves (input.reindex change).base.kan input.base.kan
    (input.reindex change).part.kan input.part.kan (input.base.reindex_preserves change)
    (input.part.reindex_preserves (input.face.contextMap change))
    (input.reindex change).test input.test (input.reindex change).presented input.presented
    (input.reindexExtension change extension) extension (input.reindexExtension_preserves change extension)

def normalizedGlueReindexMap :
    FamilyMap (input.reindex change).normalizedGlueFamily.projection input.normalizedGlueFamily.projection change :=
  (((input.reindex change).normalizedPresentation.encode.thenFamily (input.reindexComparison change).familyMap).thenFamily
    input.normalizedPresentation.decode)

def normalizedGlueReindexLift : (input.normalizedGlueReindexMap change).Lift :=
  let previous := input.normalizedPresentation
  let inverse : FamilyMap.Presentation input.normalizedGlueFamily.projection input.glueData.contextMap :=
    { encode := previous.decode
      decode := previous.encode
      encode_decode := previous.decode_encode
      decode_encode := previous.encode_decode }
  ((input.reindex change).normalizedPresentation.exactLift.thenLift
    ((input.reindexComparison change).familyLift (input.reindexBaseLift change) (input.reindexPartLift change))).thenLift
    inverse.exactLift

theorem normalizedGlueReindex_preserves (extension : Data.FibreExtension (data := input.glueData)
    (cof := Cofibrations.original)) :
    (input.normalizedGlueReindexMap change).Preserves
      ((input.reindex change).normalizedGlueCode (input.reindexExtension change extension)).kan
      (input.normalizedGlueCode extension).kan :=
  FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((input.reindex change).normalizedPresentation.encode_preserves
        (chosenRaw (input.reindex change) (input.reindexExtension change extension)))
      (input.reindex_raw_preserves change extension))
    (input.normalizedPresentation.decode_preserves (chosenRaw input extension))

/-- Changing the external parameter gives the canonical isomorphism of
normalized Glue codes with their actual chosen Kan operations. -/
def normalizedGlueReindexIso (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    FibrantIso ((input.reindex change).normalizedGlueCode (input.reindexExtension change extension))
      ((input.normalizedGlueCode extension).reindex change) :=
  Fibrant.reindexIso (input.normalizedGlueReindexMap change) (input.normalizedGlueReindexLift change)
    (input.normalizedGlueReindex_preserves change extension)

/-- On the active face both presentations are literally the same
partial fibre, including its dependent parameter. -/
theorem normalizedGlueFibre_reindex_active (parameter : new.At d) (active : (input.face.pull change).holds parameter) :
    (input.reindex change).normalizedGlueFibre parameter = input.normalizedGlueFibre (change.apply parameter) :=
  ((input.reindex change).normalizedGlueFibre_active parameter active).trans
    (input.normalizedGlueFibre_active (change.apply parameter) active).symm

theorem normalizedGlueReindexMap_active {parameter : new.At d} (active : (input.face.pull change).holds parameter)
    (before : (input.reindex change).normalizedGlueFibre parameter)
    (after : input.normalizedGlueFibre (change.apply parameter)) (same : HEq before after) :
    (input.normalizedGlueReindexMap change).value.apply ⟨parameter, before⟩ = ⟨change.apply parameter, after⟩ := by
  let source := input.reindex change
  let compare := input.reindexComparison change
  let oldParameter := change.apply parameter
  let sourceMember := cast (source.normalizedGlueFibre_active parameter active) before
  let targetMember := cast (input.normalizedGlueFibre_active oldParameter active) after
  let sourcePart : source.glueData.PartAt parameter := ⟨⟨⟨parameter, active⟩, sourceMember⟩, rfl⟩
  let targetPart : input.glueData.PartAt oldParameter := ⟨⟨⟨oldParameter, active⟩, targetMember⟩, rfl⟩
  have pieces : compare.mapPartAt sourcePart = targetPart := by
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext (compare.part.over sourcePart.val)
    · exact (cast_heq _ _).trans (same.trans (cast_heq _ _).symm)
  have beforeRaw : source.normalizedGlueEncode.apply ⟨parameter, before⟩ =
      ⟨parameter, source.glueData.fromPart sourcePart⟩ :=
    Sigma.ext rfl (heq_of_eq (source.normalizedGlueEncodeAt_active before active))
  have afterRaw : input.normalizedGlueEncode.apply ⟨oldParameter, after⟩ =
      ⟨oldParameter, input.glueData.fromPart targetPart⟩ :=
    Sigma.ext rfl (heq_of_eq (input.normalizedGlueEncodeAt_active after active))
  have rawEq : compare.familyMap.value.apply ⟨parameter, source.glueData.fromPart sourcePart⟩ =
      ⟨oldParameter, input.glueData.fromPart targetPart⟩ :=
    Sigma.ext rfl (heq_of_eq ((compare.map_fromPart sourcePart).trans (congrArg input.glueData.fromPart pieces)))
  have encoded := (congrArg compare.familyMap.value.apply beforeRaw).trans (rawEq.trans afterRaw.symm)
  exact (congrArg input.normalizedGlueDecode.apply encoded).trans
    (input.normalizedPresentation.decode_encode ⟨oldParameter, after⟩)

/-- After reindexing, the isomorphism is exactly the cast along the
displayed partial-fibre equation on every active cube. -/
theorem normalizedGlueReindexIso_active (extension : Data.FibreExtension (data := input.glueData)
    (cof := Cofibrations.original)) {parameter : new.At d} (active : (input.face.pull change).holds parameter)
    (before : (input.reindex change).normalizedGlueFibre parameter) :
    (input.normalizedGlueReindexIso change extension).forward.value.apply ⟨parameter, before⟩ =
      ⟨parameter, cast (input.normalizedGlueFibre_reindex_active change parameter active) before⟩ := by
  let after := cast (input.normalizedGlueFibre_reindex_active change parameter active) before
  let iso := input.normalizedGlueReindexIso change extension
  apply (input.normalizedGlueFamily.reindexLift change).ext
  · exact iso.forward.over ⟨parameter, before⟩
  · exact (Fibrant.reindexIso_forward_project
      (source := (input.reindex change).normalizedGlueCode (input.reindexExtension change extension))
      (target := input.normalizedGlueCode extension) (input.normalizedGlueReindexMap change)
      (input.normalizedGlueReindexLift change) (input.normalizedGlueReindex_preserves change extension)
      ⟨parameter, before⟩).trans
      (input.normalizedGlueReindexMap_active change active before after (cast_heq _ _).symm)

end NatCubical.Glue.Sections.DisplayedGlueInput
