import CubicalParameterDecoratedGlueEta
import CubicalRawGlueReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open MixedSubstitution (Code)
open FormationCompiler (Comparison Derivation)

variable {context : Presheaf.{0}} {scope : Telescope context count}

private def equalityIso {before after : Small context} (same : before = after) : FibrantIso before after :=
  same ▸ FibrantIso.identity before

private theorem converted_fibre {before after : Small context} (same : before = after)
    (value : before.family.total.At d) : HEq ((equalityIso same).forward.value.apply value).2 value.2 := by
  subst after
  rfl

private theorem second_heq {A : Type} {B : A → Type} {left right : Sigma B} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem encoded_on_face {input : DisplayedGlueInput.{0} context} {parameter : context.At d}
    (site : input.face.context.At d) (aligned : parameter = site.val)
    (value : input.normalizedGlueFibre parameter) :
    HEq (((cast (congrArg input.glueData.Value aligned) (input.normalizedGlueEncodeAt value)).openAt site.property).val).2
      value := by
  subst parameter
  change HEq ((input.normalizedGlueEncodeAt value).openAt site.property).val.2 value
  rw [input.normalizedGlueEncodeAt_active value site.property, input.glueData.openAt_fromPart]
  exact cast_heq _ _

namespace Raw

/-- The typed conversion from a Glue type restricted to its face is the specified equality
of the full fibrant codes, including their Kan operation. -/
def glueFaceIso (formed : DependentGlue.Formation context) :
    FibrantIso (formed.type.reindex formed.input.includeFace) formed.input.part :=
  equalityIso (formed.input.normalizedGlueCode_reindex_face formed.extension)

/-- Restricting the original term and converting by the Glue face equation reads the
actual local section, including at all reindexed face sites. -/
theorem glueFaceIso_reads (formed : DependentGlue.Formation context) (member : Section formed.type) :
    convert (glueFaceIso formed) (member.pull formed.input.includeFace) = DependentGlue.restrictPart member := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let pulled := member.pull formed.input.includeFace
  let checked := convert (glueFaceIso formed) pulled
  let facePart := DependentGlue.restrictPart member
  have pulledField : HEq (pulled.member.apply site).2 (member.member.apply site.val).2 :=
    second_heq (Section.recover_value (Comparison.canonical formed.type formed.input.includeFace)
      (member.along formed.input.includeFace) site)
  have sourceField : HEq (facePart.member.apply site).2 (member.member.apply site.val).2 :=
    encoded_on_face site (member.indexed site.val) (member.member.apply site.val).2
  refine Sigma.ext ((checked.indexed site).trans (facePart.indexed site).symm) ?_
  exact ((converted_fibre (formed.input.normalizedGlueCode_reindex_face formed.extension)
    (pulled.member.apply site)).trans pulledField).trans sourceField.symm

/-- The written η expansion has an unglue operand and uses the actual restriction of the
original term as its partial operand. -/
def glueEtaExpansion (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
    (term : Raw scope) : Raw scope :=
  .glue formed agreement (.unglue term)
    (.substitute (.face scope formed.input.face) (Code.factor scope formed.input.includeFace) term)

/-- The host offers the literal identity and full-face conversions at the exact queried formations. -/
structure GlueEtaQueries (registry : Conversions) (formed : DependentGlue.Formation context) : Prop where
  base : registry.query formed.base formed.base = some (FibrantIso.identity formed.input.base)
  part : registry.query (.pull formed.tree formed.input.includeFace) formed.part = some (glueFaceIso formed)

private def pullReading {target : Presheaf.{0}} (change : Map target context) (original : InferredMember context) :
    InferredMember target :=
  ⟨_, original.member.pull change, .pull original.formation change⟩

private theorem checked_unglue (formed : DependentGlue.Formation context) (input : Typed scope)
    (member : Section formed.type) (reading : input.inferredMember = ⟨formed.type, member, formed.tree⟩) :
    input.unglueValue = some (Typed.given formed.base (DependentGlue.unglue formed.input member)) := by
  have direct : Typed.readGlueHead scope input.checked.derivation.formation input.checked.member =
      some (Typed.given formed.base (DependentGlue.unglue formed.input member)) :=
    congrArg (fun observed : InferredMember context => Typed.readGlueHead scope observed.formation observed.member) reading
  unfold Typed.unglueValue
  dsimp only
  rw [direct]

private theorem coerces_member {registry : Conversions} {type : Small context} (input : Typed scope)
    (form : Derivation context type) (inferred : InferredMember context) (reading : input.inferredMember = inferred)
    (iso : FibrantIso inferred.type type) (offers : registry.query inferred.formation form = some iso) :
    ∃ checked, input.coerceTo registry form = some checked ∧ checked.member = convert iso inferred.member := by
  have projected : (input.coerceTo registry form).map TypedAt.member =
      (registry.query input.inferredMember.formation form).map (fun iso => convert iso input.inferredMember.member) := by
    unfold Typed.coerceTo
    rw [Option.map_map]
    rfl
  rw [reading, offers, Option.map_some] at projected
  obtain ⟨checked, accepted, same⟩ := Option.map_eq_some_iff.mp projected
  exact ⟨checked, accepted, same⟩

/-- An independently rechecked written η expansion has the same exact inferred member and
formation. The face and unglue premises are rechecked as actual source syntax. -/
theorem recheck_glue_eta {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input) (queries : GlueEtaQueries registry formed)
    {term : Raw scope} {input : Typed scope} (accepted : Elaborates registry term input)
    (member : Section formed.type) (reading : input.inferredMember = ⟨formed.type, member, formed.tree⟩) :
    ∃ result, Elaborates registry (glueEtaExpansion formed agreement term) result ∧
      result.inferredMember = input.inferredMember := by
  let base := DependentGlue.unglue formed.input member
  let rawBase : Typed scope := .given formed.base base
  have baseRead : Elaborates registry (.unglue term) rawBase := .unglue accepted (checked_unglue formed input member reading)
  let faceScope := Telescope.face scope formed.input.face
  let faceSub := Code.factor scope formed.input.includeFace
  let rawPart := Typed.substitute faceScope faceSub input
  have partRead : Elaborates registry (.substitute faceScope faceSub term) rawPart := .substitute faceScope faceSub accepted
  have literalPart := congrArg (pullReading formed.input.includeFace) reading
  obtain ⟨checkedBase, baseFits, baseEq⟩ := coerces_member rawBase formed.base rawBase.inferredMember rfl _ queries.base
  obtain ⟨checkedPart, partFits, partEq⟩ := coerces_member rawPart formed.part _ literalPart _ queries.part
  have baseSelected : checkedBase.member = base := baseEq.trans (section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl))
  have partSelected : checkedPart.member = DependentGlue.restrictPart member := partEq.trans (glueFaceIso_reads formed member)
  have boundary : DependentGlue.Compatible formed.input checkedBase.member checkedPart.member := by
    rw [baseSelected, partSelected]
    exact DependentGlue.restrictPart_compatible member
  let checked := (agreement.exact _ _).mpr boundary
  refine ⟨_, .glue formed agreement baseRead partRead baseFits partFits checked, ?_⟩
  have eta : DependentGlue.introduce formed.input formed.extension checkedBase.member checkedPart.member
      ((agreement.exact _ _).mp checked) = member := by
    simpa only [baseSelected, partSelected] using DependentGlue.introduce_eta member
  exact (congrArg (fun value => InferredMember.mk formed.type value formed.tree) eta).trans reading.symm

/-- On its whole face an accepted Glue introduction reduces to the original written partial operand.
Each side uses an actual ascription check at the same partial formation. -/
theorem recheck_glue_full_face {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input)
    (faceQuery : registry.query (.pull formed.tree formed.input.includeFace) formed.part = some (glueFaceIso formed))
    {base : Raw scope} {part : Raw (.face scope formed.input.face)} {input : Typed scope}
    (accepted : Elaborates registry (.glue formed agreement base part) input) :
    let faceScope := Telescope.face scope formed.input.face
    let written := Code.factor scope formed.input.includeFace
    let restricted := Raw.substitute faceScope written (.glue formed agreement base part)
    ∃ left right, Elaborates registry (.ascribe formed.part restricted) left ∧
      Elaborates registry (.ascribe formed.part part) right ∧ left.inferredMember = right.inferredMember := by
  cases accepted with
  | glue _ _ baseRead partRead baseFits partFits boundary =>
    rename_i baseChecked partChecked
    dsimp only
    let fit := (agreement.exact _ _).mp boundary
    let faceScope := Telescope.face scope formed.input.face
    let written := Code.factor scope formed.input.includeFace
    let prior := Typed.glueValue formed baseChecked partChecked fit
    let pulled := Typed.substitute faceScope written prior
    let castPart : TypedAt faceScope formed.input.part :=
      ⟨convert (glueFaceIso formed) pulled.checked.member,
        .convert formed.part (glueFaceIso formed) pulled.checked.derivation⟩
    have selected : pulled.coerceTo registry formed.part = some castPart :=
      (pulled.coerceTo_exact registry formed.part castPart).mpr ⟨_, faceQuery, rfl⟩
    refine ⟨_, _, .ascribe formed.part (.substitute faceScope written
      (.glue formed agreement baseRead partRead baseFits partFits boundary)) selected,
      .ascribe formed.part partRead partFits, ?_⟩
    have terms : castPart.member = partChecked.member :=
      (glueFaceIso_reads formed prior.checked.member).trans (DependentGlue.restrictPart_beta _ _ fit)
    have partForm : partChecked.derivation.formation = formed.part := by
      obtain ⟨_, _, rfl⟩ := (Typed.coerceTo_exact _ registry formed.part _).mp partFits
      rfl
    exact (congrArg (fun value => InferredMember.mk formed.input.part value formed.part) terms).trans
      (congrArg (InferredMember.mk formed.input.part partChecked.member) partForm.symm)

/-- The typed source η rule can be used with any accepted term having the actual Glue head. -/
inductive GlueEtaStep (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop
  | contract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (queries : GlueEtaQueries registry formed) {term : Raw scope} {input : Typed scope}
      (accepted : Elaborates registry term input) (member : Section formed.type)
      (reading : input.inferredMember = ⟨formed.type, member, formed.tree⟩) :
      GlueEtaStep registry (glueEtaExpansion formed agreement term) term

namespace GlueEtaStep

variable {registry : Conversions} {first next : Raw scope}

theorem replay (step : GlueEtaStep registry first next) :
    ∃ left right, Elaborates registry first left ∧ Elaborates registry next right ∧
      left.inferredMember = right.inferredMember := by
  cases step with
  | contract formed agreement queries accepted member reading =>
    obtain ⟨result, checked, same⟩ := recheck_glue_eta formed agreement queries accepted member reading
    exact ⟨result, _, checked, accepted, same⟩

theorem readings_eq (step : GlueEtaStep registry first next) {left right : Typed scope}
    (leftRead : Elaborates registry first left) (rightRead : Elaborates registry next right) :
    left.inferredMember = right.inferredMember := by
  obtain ⟨leftValue, rightValue, firstRead, nextRead, same⟩ := step.replay
  rw [leftRead.unique firstRead, rightRead.unique nextRead]
  exact same

/-- An actual mixed cut on each side still yields the same checked formed member. -/
theorem recheck_mixed (step : GlueEtaStep registry first next) {target : Presheaf.{0}}
    (targetScope : Telescope target targetCount) {change : Map target context} (written : Code target scope change) :
    ((Raw.substitute targetScope written first).infer registry).map Typed.inferredMember =
      ((Raw.substitute targetScope written next).infer registry).map Typed.inferredMember := by
  obtain ⟨left, right, leftRead, rightRead, same⟩ := step.replay
  rw [(Raw.infer_iff _ _ _).mpr (.substitute targetScope written leftRead),
    (Raw.infer_iff _ _ _).mpr (.substitute targetScope written rightRead)]
  exact congrArg some (congrArg (pullReading change) same)

end GlueEtaStep

end Raw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
