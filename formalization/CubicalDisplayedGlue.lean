import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

universe u

/-- Data for Glue with both its ambient and partial types given as small
    displayed families. The ambient context has small cube sets. -/
structure DisplayedGlueInput (context : Presheaf.{0}) where
  face : Face context
  base : Fibrant.{0,u} context
  part : Fibrant.{0,u} face.context
  forward : Map part.family.total base.family.total
  over : ∀ {e : Nat} (value : part.family.total.At e), (forward.apply value).1 = value.1.val
  test : face.Test
  presented : ∀ {e : Nat} (parameter : context.At e),
    ∃ guard : Dimension e, Extent.atParameter face parameter = Extent.formula guard

namespace DisplayedGlueInput

variable {context : Presheaf.{0}} (input : DisplayedGlueInput.{u} context)

def includeFace : Map input.face.context context :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def glueData : Data.{0,u} context input.face where
  Base := input.base.family.total
  Part := input.part.family.total
  baseOver := input.base.family.projection
  partOver := input.part.family.projection.thenMap input.includeFace
  supported value := value.1.property
  forward := input.forward
  over := input.over

private def activeDecision {e : Nat} (parameter : context.At e) :
    Decidable (input.face.holds parameter) :=
  if exposed : (input.test).exposed parameter = true then
    .isTrue (((input.test).exposed_iff parameter).mp exposed)
  else
    .isFalse (fun active => exposed (((input.test).exposed_iff parameter).mpr active))

/-- Use the literal displayed upper fibre on the face, with no second
    copy of its parameter or projection equality in the type. -/
def normalizedGlueFibre {e : Nat} (parameter : context.At e) : Type u :=
  letI := input.activeDecision parameter
  if active : input.face.holds parameter then
    input.part.family.fibre ⟨parameter, active⟩
  else
    input.glueData.Value parameter

theorem normalizedGlueFibre_active {e : Nat} (parameter : context.At e)
    (active : input.face.holds parameter) :
    input.normalizedGlueFibre parameter = input.part.family.fibre ⟨parameter, active⟩ := by
  unfold normalizedGlueFibre
  rw [dite_eq_left active]

private def toPartAt {e : Nat} {parameter : context.At e}
    (active : input.face.holds parameter)
    (member : input.part.family.fibre ⟨parameter, active⟩) :
    input.glueData.PartAt parameter :=
  ⟨⟨⟨parameter, active⟩, member⟩, rfl⟩

private def fromPartAt {e : Nat} {parameter : context.At e}
    (active : input.face.holds parameter) (value : input.glueData.PartAt parameter) :
    input.part.family.fibre ⟨parameter, active⟩ :=
  cast (congrArg input.part.family.fibre (Subtype.ext value.property)) value.val.2

private theorem toPartAt_fromPartAt {e : Nat} {parameter : context.At e}
    (active : input.face.holds parameter) (value : input.glueData.PartAt parameter) :
    input.toPartAt active (input.fromPartAt active value) = value := by
  rcases value with ⟨⟨⟨source, supported⟩, member⟩, exposed⟩
  change source = parameter at exposed
  subst source
  rfl

private theorem normalizedGlueFibre_inactive {e : Nat} (parameter : context.At e)
    (inactive : ¬ input.face.holds parameter) :
    input.normalizedGlueFibre parameter = input.glueData.Value parameter := by
  unfold normalizedGlueFibre
  rw [dite_eq_right inactive]

def normalizedGlueEncodeAt {e : Nat} {parameter : context.At e}
    (member : input.normalizedGlueFibre parameter) : input.glueData.Value parameter :=
  letI := input.activeDecision parameter
  if active : input.face.holds parameter then
    input.glueData.fromPart (input.toPartAt active (cast (input.normalizedGlueFibre_active parameter active) member))
  else
    cast (input.normalizedGlueFibre_inactive parameter active) member

def normalizedGlueDecodeAt {e : Nat} {parameter : context.At e}
    (value : input.glueData.Value parameter) : input.normalizedGlueFibre parameter :=
  letI := input.activeDecision parameter
  if active : input.face.holds parameter then
    cast (input.normalizedGlueFibre_active parameter active).symm (input.fromPartAt active (value.openAt active))
  else
    cast (input.normalizedGlueFibre_inactive parameter active).symm value

theorem normalizedGlueEncodeAt_active {e : Nat} {parameter : context.At e}
    (member : input.normalizedGlueFibre parameter) (active : input.face.holds parameter) :
    input.normalizedGlueEncodeAt member =
      input.glueData.fromPart (input.toPartAt active (cast (input.normalizedGlueFibre_active parameter active) member)) := by
  unfold normalizedGlueEncodeAt
  rw [dite_eq_left active]

theorem normalizedGlueDecodeAt_active {e : Nat} {parameter : context.At e}
    (value : input.glueData.Value parameter) (active : input.face.holds parameter) :
    cast (input.normalizedGlueFibre_active parameter active) (input.normalizedGlueDecodeAt value) =
      input.fromPartAt active (value.openAt active) := by
  unfold normalizedGlueDecodeAt
  rw [dite_eq_left active]
  simp

private theorem encode_decode {e : Nat} {parameter : context.At e}
    (value : input.glueData.Value parameter) :
    input.normalizedGlueEncodeAt (input.normalizedGlueDecodeAt value) = value := by
  by_cases active : input.face.holds parameter
  · rw [input.normalizedGlueEncodeAt_active _ active, input.normalizedGlueDecodeAt_active _ active,
      input.toPartAt_fromPartAt, input.glueData.fromPart_openAt]
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decode_encode {e : Nat} {parameter : context.At e}
    (member : input.normalizedGlueFibre parameter) :
    input.normalizedGlueDecodeAt (input.normalizedGlueEncodeAt member) = member := by
  by_cases active : input.face.holds parameter
  · unfold normalizedGlueDecodeAt
    rw [dite_eq_left active, input.normalizedGlueEncodeAt_active _ active, input.glueData.openAt_fromPart]
    change cast (input.normalizedGlueFibre_active parameter active).symm
      (cast (input.normalizedGlueFibre_active parameter active) member) = member
    simp
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decodeAt_heq {e : Nat} {first next : context.At e}
    (parameters : first = next) {left : input.glueData.Value first}
    {right : input.glueData.Value next} (same : HEq left right) :
    HEq (input.normalizedGlueDecodeAt left) (input.normalizedGlueDecodeAt right) := by
  subst next
  cases same
  rfl

def normalizedGlueFamily : Displayed.{0,u} context where
  fibre := input.normalizedGlueFibre
  restrict member sub := input.normalizedGlueDecodeAt ((input.normalizedGlueEncodeAt member).restrict sub)
  identity member := by
    have identity := (input.normalizedGlueEncodeAt member).restrict_identity
    exact (input.decodeAt_heq (context.identity _) identity).trans
      (heq_of_eq (input.decode_encode member))
  compose member first next := by
    rw [input.encode_decode]
    exact input.decodeAt_heq (context.compose _ first next)
      ((input.normalizedGlueEncodeAt member).restrict_compose first next)
  congruent := by
    intro e f parameter member first next same
    exact input.decodeAt_heq (context.congruent _ same)
      ((input.normalizedGlueEncodeAt member).restrict_congruent same)

def normalizedGlueEncode : Map input.normalizedGlueFamily.total input.glueData.glued where
  apply value := ⟨value.1, input.normalizedGlueEncodeAt value.2⟩
  natural value sub := by
    refine Sigma.ext ?_ ?_
    · rfl
    · exact heq_of_eq (input.encode_decode _).symm

def normalizedGlueDecode : Map input.glueData.glued input.normalizedGlueFamily.total where
  apply value := ⟨value.1, input.normalizedGlueDecodeAt value.2⟩
  natural value sub := by
    refine Sigma.ext ?_ ?_
    · rfl
    · change HEq (input.normalizedGlueDecodeAt ((input.normalizedGlueEncodeAt (input.normalizedGlueDecodeAt value.2)).restrict sub))
        (input.normalizedGlueDecodeAt (value.2.restrict sub))
      rw [input.encode_decode]

/-- Reading and re-encoding a displayed Glue value returns all of its
    stored partial sections, even on a proper face. -/
theorem normalizedGlueEncode_decode {e : Nat} (value : input.glueData.glued.At e) :
    input.normalizedGlueEncode.apply (input.normalizedGlueDecode.apply value) = value :=
  Sigma.ext rfl (heq_of_eq (input.encode_decode value.2))

def normalizedGlueCode (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    Fibrant.{0,u} context where
  family := input.normalizedGlueFamily
  kan := (input.glueData.cchmGlueKan input.base.kan input.part.kan
    (input.test) (input.presented) extension).transfer
    input.normalizedGlueEncode input.normalizedGlueDecode (fun _ => rfl) (fun _ => rfl)
    (fun value => Sigma.ext rfl (heq_of_eq (input.decode_encode value.2)))

section Active

private def activeValue {e : Nat} (value : input.normalizedGlueFamily.total.At e)
    (active : input.face.holds value.1) : input.part.family.total.At e :=
  (input.toPartAt active (cast (input.normalizedGlueFibre_active value.1 active) value.2)).val

private theorem activeValue_encode {e : Nat} (value : input.normalizedGlueFamily.total.At e)
    (active : input.face.holds value.1) :
    ((input.normalizedGlueEncode.apply value).2.openAt active).val = input.activeValue value active := by
  change ((input.normalizedGlueEncodeAt value.2).openAt active).val = _
  exact (congrArg (fun stored : input.glueData.Value value.1 => (stored.openAt active).val)
    (input.normalizedGlueEncodeAt_active value.2 active)).trans
    (congrArg Subtype.val (input.glueData.openAt_fromPart _ active))

private theorem activeValue_decode {e : Nat} (value : input.glueData.glued.At e)
    (active : input.face.holds value.1) :
    input.activeValue (input.normalizedGlueDecode.apply value) active = (value.2.openAt active).val := by
  change (input.toPartAt active
    (cast (input.normalizedGlueFibre_active value.1 active) (input.normalizedGlueDecodeAt value.2))).val = _
  rw [input.normalizedGlueDecodeAt_active _ active, input.toPartAt_fromPartAt]

private theorem activeValue_natural {e f : Nat} (value : input.normalizedGlueFamily.total.At e)
    (sub : CubeSub e f) (active : input.face.holds value.1) :
    input.part.family.total.restrict (input.activeValue value active) sub =
      input.activeValue (input.normalizedGlueFamily.total.restrict value sub) (input.face.stable active sub) := by
  change input.glueData.Part.restrict _ sub = input.activeValue
    (input.normalizedGlueDecode.apply (input.glueData.glued.restrict (input.normalizedGlueEncode.apply value) sub))
    (input.face.stable active sub)
  refine ((congrArg (fun atRoot : input.glueData.Part.At e => input.glueData.Part.restrict atRoot sub)
    (input.activeValue_encode value active).symm).trans ?_).trans (input.activeValue_decode _ _).symm
  let saved := (input.normalizedGlueEncode.apply value).2
  change input.glueData.Part.restrict (saved.openAt active).val sub =
    ((saved.restrict sub).openAt (input.face.stable active sub)).val
  refine (saved.natural CubeSub.identity sub _ (input.face.stable active (CubeSub.identity.thenDo sub))).trans ?_
  exact (saved.pieces_congr (cube_left_identity sub) _ _).trans
    (saved.openAt_restrict sub (input.face.stable active sub)).symm

private def activeProjection : FamilyMap
    (input.normalizedGlueFamily.reindex input.includeFace).projection
    input.part.family.projection (Map.identityMap input.face.context) where
  value :=
    { apply := fun value => input.activeValue ⟨value.1.val, value.2⟩ value.1.property
      natural := by
        intro e f value sub
        exact input.activeValue_natural ⟨value.1.val, value.2⟩ sub value.1.property }
  over _ := rfl

private theorem cast_heq {A B : Type u} (same : A = B) (value : A) : HEq (cast same value) value := by
  subst B
  rfl

private theorem second_heq {index : Type} {fibre : index → Type u} {first next : Sigma fibre}
    (same : first = next) : HEq first.2 next.2 := by
  cases same
  rfl

private theorem activeProjection_member {e : Nat} (parameter : input.face.context.At e)
    (member : (input.normalizedGlueFamily.reindex input.includeFace).fibre parameter) :
    HEq (input.activeProjection.value.apply ⟨parameter, member⟩).2 member :=
  cast_heq _ _

private def activeProjectionLift : input.activeProjection.Lift where
  lift parameter value over :=
    ⟨parameter, cast ((input.normalizedGlueFibre_active parameter.val parameter.property).symm)
      (cast (congrArg input.part.family.fibre over) value.2)⟩
  lift_parameter _ _ _ := rfl
  lift_value := by
    intro e parameter value over
    refine Sigma.ext over.symm ?_
    exact (input.activeProjection_member parameter _).trans ((cast_heq _ _).trans (cast_heq _ _))
  ext := by
    intro e left right parameters fields
    refine Sigma.ext parameters ?_
    exact (input.activeProjection_member left.1 left.2).symm.trans
      ((second_heq fields).trans (input.activeProjection_member right.1 right.2))

theorem normalizedGlueFamily_reindex_face :
    input.normalizedGlueFamily.reindex input.includeFace = input.part.family := by
  apply Displayed.ext_fields
    (left := input.normalizedGlueFamily.reindex input.includeFace) (right := input.part.family)
    (fun parameter => input.normalizedGlueFibre_active parameter.val parameter.property)
  intro e f parameter left right same sub
  let first := input.activeProjection.value.apply ⟨parameter, left⟩
  have members : HEq first.2 right := (input.activeProjection_member parameter left).trans same
  have natural := input.activeProjection.value.natural ⟨parameter, left⟩ sub
  have relation := second_heq natural
  exact (input.activeProjection_member _ _).symm.trans
    (relation.symm.trans (input.part.family.restrict_heq rfl members sub))

private theorem pull_identity {X : Presheaf} {Y : Presheaf.{u}} {over : Map Y X}
    {n : Nat} (box : Box over n) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change X.restrict box.parameter CubeSub.identity.lift = box.parameter
    rw [cube_lift_identity]
    exact X.identity box.parameter
  · apply Extent.ext_holds
    intro e sub
    change box.extent.holds (CubeSub.identity.thenDo sub) ↔ box.extent.holds sub
    rw [cube_left_identity]
  · exact Y.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

private def rawKan
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    Kan Cofibrations.original input.glueData.contextMap :=
  input.glueData.cchmGlueKan input.base.kan input.part.kan (input.test)
    (input.presented) extension

private theorem openAt_congr {e : Nat} {left right : input.glueData.glued.At e}
    (same : left = right) (before : input.face.holds left.1) (after : input.face.holds right.1) :
    (left.2.openAt before).val = (right.2.openAt after).val := by
  subst right
  rfl

private theorem projectPart_equal {e : Nat} {old next : Box input.glueData.contextMap e}
    (same : old = next)
    (whole : input.face.holds old.parameter) (moved : input.face.holds next.parameter) :
    Data.projectPart old whole = Data.projectPart next moved := by
  subst next
  rfl

private theorem rawKan_on_face {e : Nat}
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (box : Box input.glueData.contextMap e) (allowed : Cofibrations.original.allows box.extent)
    (whole : input.face.holds box.parameter)
    (active : input.face.holds ((input.rawKan extension).compose box allowed).1) :
    (((input.rawKan extension).compose box allowed).2.openAt active).val =
      input.part.kan.compose (Data.projectPart box whole) allowed := by
  let output := (input.rawKan extension).compose box allowed
  have moved : (Data.wholeExtent box).holds CubeSub.identity := by
    change input.face.holds (box.pull CubeSub.identity).parameter
    rw [pull_identity]
    exact whole
  have exactOutput := input.glueData.cchmGlueKan_on_whole input.base.kan input.part.kan
    (input.test) (input.presented) extension
    box allowed CubeSub.identity moved
  exact (input.openAt_congr (input.glueData.glued.identity output).symm active _).trans
    (exactOutput.trans (input.part.kan.compose_equal (input.projectPart_equal (pull_identity box) moved whole) _ allowed))


private theorem activeValue_congr {e : Nat} {left right : input.normalizedGlueFamily.total.At e}
    (same : left = right) (before : input.face.holds left.1) (after : input.face.holds right.1) :
    input.activeValue left before = input.activeValue right after := by
  subst right
  rfl

private theorem activeProjection_preserves
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    input.activeProjection.Preserves ((input.normalizedGlueCode extension).reindex input.includeFace).kan
      input.part.kan := by
  intro e box allowed
  let code := input.normalizedGlueCode extension
  let change := input.includeFace
  let moved := code.family.reindexFamilyMap change
  let rawBox : Box input.glueData.contextMap e := (moved.mapBox box).map input.normalizedGlueEncode (fun _ => rfl)
  let actual := (code.reindex change).kan.compose box allowed
  let output := (input.rawKan extension).compose rawBox allowed
  have sameOutput : moved.value.apply actual = input.normalizedGlueDecode.apply output :=
    code.reindex_preserves change box allowed
  have activeOutput : input.face.holds output.1 := by
    have sameParameter := congrArg Sigma.fst sameOutput
    change actual.1.val = output.1 at sameParameter
    exact sameParameter ▸ actual.1.property
  have whole : input.face.holds rawBox.parameter := box.parameter.property
  have sameBoxes : Data.projectPart rawBox whole = input.activeProjection.mapBox box := by
    apply Box.ext_components
    · rfl
    · rfl
    · exact input.activeValue_encode (moved.value.apply box.cap) _
    · intro f sub before after
      exact input.activeValue_encode (moved.value.apply (box.side.value sub after)) _
  change input.activeValue (moved.value.apply actual) actual.1.property =
    input.part.kan.compose (input.activeProjection.mapBox box) allowed
  exact (input.activeValue_congr sameOutput actual.1.property activeOutput).trans
    ((input.activeValue_decode output activeOutput).trans
      ((input.rawKan_on_face extension rawBox allowed whole activeOutput).trans
        (input.part.kan.compose_equal sameBoxes _ _)))

/-- On the exterior face both the literal types and their selected
    composition operations are those of the actual partial family. -/
theorem normalizedGlueCode_reindex_face
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    (input.normalizedGlueCode extension).reindex input.includeFace = input.part := by
  refine input.part.equal_over input.normalizedGlueFamily_reindex_face input.activeProjection
    (FamilyMap.identityFamily input.part.family.projection) ?_ input.activeProjectionLift
    (input.activeProjection_preserves extension) (FamilyMap.identity_preserves input.part.kan)
  intro e parameter first next same
  exact Sigma.ext rfl ((input.activeProjection_member parameter first).trans same)


end Active

end DisplayedGlueInput

end NatCubical.Glue.Sections
