import CubicalRussellCompositionData

namespace NatCubical.Glue.Sections.Russell.CompositionInput

open BoundSides (CubeSub)

universe u

variable {d : Nat} (input : CompositionInput.{u} d)

abbrev glueFace := input.extent.asFace

private def activeDecision {e : Nat} (parameter : (representable d).At e) :
    Decidable (input.glueFace.holds parameter) :=
  if exposed : (input.extent.faceTest input.test).exposed parameter = true then
    .isTrue (((input.extent.faceTest input.test).exposed_iff parameter).mp exposed)
  else
    .isFalse (fun active => exposed (((input.extent.faceTest input.test).exposed_iff parameter).mpr active))

/-- Use the literal displayed upper fibre on the face, with no second
    copy of its parameter or projection equality in the type. -/
def normalizedGlueFibre {e : Nat} (parameter : (representable d).At e) : Type u :=
  letI := input.activeDecision parameter
  if active : input.glueFace.holds parameter then
    input.upperType.family.fibre ⟨parameter, active⟩
  else
    input.glueData.Value parameter

theorem normalizedGlueFibre_active {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter) :
    input.normalizedGlueFibre parameter = input.upperType.family.fibre ⟨parameter, active⟩ := by
  unfold normalizedGlueFibre
  rw [dite_eq_left active]

private def toPartAt {e : Nat} {parameter : (representable d).At e}
    (active : input.glueFace.holds parameter)
    (member : input.upperType.family.fibre ⟨parameter, active⟩) :
    input.glueData.PartAt parameter :=
  ⟨⟨⟨parameter, active⟩, member⟩, rfl⟩

private def fromPartAt {e : Nat} {parameter : (representable d).At e}
    (active : input.glueFace.holds parameter) (value : input.glueData.PartAt parameter) :
    input.upperType.family.fibre ⟨parameter, active⟩ :=
  cast (congrArg input.upperType.family.fibre (Subtype.ext value.property)) value.val.2

private theorem toPartAt_fromPartAt {e : Nat} {parameter : (representable d).At e}
    (active : input.glueFace.holds parameter) (value : input.glueData.PartAt parameter) :
    input.toPartAt active (input.fromPartAt active value) = value := by
  rcases value with ⟨⟨⟨source, supported⟩, member⟩, exposed⟩
  change source = parameter at exposed
  subst source
  rfl

private theorem normalizedGlueFibre_inactive {e : Nat} (parameter : (representable d).At e)
    (inactive : ¬ input.glueFace.holds parameter) :
    input.normalizedGlueFibre parameter = input.glueData.Value parameter := by
  unfold normalizedGlueFibre
  rw [dite_eq_right inactive]

def normalizedGlueEncodeAt {e : Nat} {parameter : (representable d).At e}
    (member : input.normalizedGlueFibre parameter) : input.glueData.Value parameter :=
  letI := input.activeDecision parameter
  if active : input.glueFace.holds parameter then
    input.glueData.fromPart (input.toPartAt active (cast (input.normalizedGlueFibre_active parameter active) member))
  else
    cast (input.normalizedGlueFibre_inactive parameter active) member

def normalizedGlueDecodeAt {e : Nat} {parameter : (representable d).At e}
    (value : input.glueData.Value parameter) : input.normalizedGlueFibre parameter :=
  letI := input.activeDecision parameter
  if active : input.glueFace.holds parameter then
    cast (input.normalizedGlueFibre_active parameter active).symm (input.fromPartAt active (value.openAt active))
  else
    cast (input.normalizedGlueFibre_inactive parameter active).symm value

theorem normalizedGlueEncodeAt_active {e : Nat} {parameter : (representable d).At e}
    (member : input.normalizedGlueFibre parameter) (active : input.glueFace.holds parameter) :
    input.normalizedGlueEncodeAt member =
      input.glueData.fromPart (input.toPartAt active (cast (input.normalizedGlueFibre_active parameter active) member)) := by
  unfold normalizedGlueEncodeAt
  rw [dite_eq_left active]

theorem normalizedGlueDecodeAt_active {e : Nat} {parameter : (representable d).At e}
    (value : input.glueData.Value parameter) (active : input.glueFace.holds parameter) :
    cast (input.normalizedGlueFibre_active parameter active) (input.normalizedGlueDecodeAt value) =
      input.fromPartAt active (value.openAt active) := by
  unfold normalizedGlueDecodeAt
  rw [dite_eq_left active]
  simp

private theorem encode_decode {e : Nat} {parameter : (representable d).At e}
    (value : input.glueData.Value parameter) :
    input.normalizedGlueEncodeAt (input.normalizedGlueDecodeAt value) = value := by
  by_cases active : input.glueFace.holds parameter
  · rw [input.normalizedGlueEncodeAt_active _ active, input.normalizedGlueDecodeAt_active _ active,
      input.toPartAt_fromPartAt, input.glueData.fromPart_openAt]
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decode_encode {e : Nat} {parameter : (representable d).At e}
    (member : input.normalizedGlueFibre parameter) :
    input.normalizedGlueDecodeAt (input.normalizedGlueEncodeAt member) = member := by
  by_cases active : input.glueFace.holds parameter
  · unfold normalizedGlueDecodeAt
    rw [dite_eq_left active, input.normalizedGlueEncodeAt_active _ active, input.glueData.openAt_fromPart]
    change cast (input.normalizedGlueFibre_active parameter active).symm
      (cast (input.normalizedGlueFibre_active parameter active) member) = member
    simp
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decodeAt_heq {e : Nat} {first next : (representable d).At e}
    (parameters : first = next) {left : input.glueData.Value first}
    {right : input.glueData.Value next} (same : HEq left right) :
    HEq (input.normalizedGlueDecodeAt left) (input.normalizedGlueDecodeAt right) := by
  subst next
  cases same
  rfl

def normalizedGlueFamily : Displayed.{0,u} (representable d) where
  fibre := input.normalizedGlueFibre
  restrict member sub := input.normalizedGlueDecodeAt ((input.normalizedGlueEncodeAt member).restrict sub)
  identity member := by
    have identity := (input.normalizedGlueEncodeAt member).restrict_identity
    exact (input.decodeAt_heq ((representable d).identity _) identity).trans
      (heq_of_eq (input.decode_encode member))
  compose member first next := by
    rw [input.encode_decode]
    exact input.decodeAt_heq ((representable d).compose _ first next)
      ((input.normalizedGlueEncodeAt member).restrict_compose first next)
  congruent := by
    intro e f parameter member first next same
    exact input.decodeAt_heq ((representable d).congruent _ same)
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

def normalizedGlueCode (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    RussellCode.{u} d where
  family := input.normalizedGlueFamily
  kan := (input.glueData.cchmGlueKan input.cap.kan input.upperType.kan
    (input.extent.faceTest input.test) (input.extent.original_presentation input.allowed) extension).transfer
    input.normalizedGlueEncode input.normalizedGlueDecode (fun _ => rfl) (fun _ => rfl)
    (fun value => Sigma.ext rfl (heq_of_eq (input.decode_encode value.2)))

section Active

private def activeValue {e : Nat} (value : input.normalizedGlueFamily.total.At e)
    (active : input.glueFace.holds value.1) : input.upperType.family.total.At e :=
  (input.toPartAt active (cast (input.normalizedGlueFibre_active value.1 active) value.2)).val

private theorem activeValue_encode {e : Nat} (value : input.normalizedGlueFamily.total.At e)
    (active : input.glueFace.holds value.1) :
    ((input.normalizedGlueEncode.apply value).2.openAt active).val = input.activeValue value active := by
  change ((input.normalizedGlueEncodeAt value.2).openAt active).val = _
  exact (congrArg (fun stored : input.glueData.Value value.1 => (stored.openAt active).val)
    (input.normalizedGlueEncodeAt_active value.2 active)).trans
    (congrArg Subtype.val (input.glueData.openAt_fromPart _ active))

private theorem activeValue_decode {e : Nat} (value : input.glueData.glued.At e)
    (active : input.glueFace.holds value.1) :
    input.activeValue (input.normalizedGlueDecode.apply value) active = (value.2.openAt active).val := by
  change (input.toPartAt active
    (cast (input.normalizedGlueFibre_active value.1 active) (input.normalizedGlueDecodeAt value.2))).val = _
  rw [input.normalizedGlueDecodeAt_active _ active, input.toPartAt_fromPartAt]

private theorem activeValue_natural {e f : Nat} (value : input.normalizedGlueFamily.total.At e)
    (sub : CubeSub e f) (active : input.glueFace.holds value.1) :
    input.upperType.family.total.restrict (input.activeValue value active) sub =
      input.activeValue (input.normalizedGlueFamily.total.restrict value sub) (input.glueFace.stable active sub) := by
  change input.glueData.Part.restrict _ sub = input.activeValue
    (input.normalizedGlueDecode.apply (input.glueData.glued.restrict (input.normalizedGlueEncode.apply value) sub))
    (input.glueFace.stable active sub)
  refine ((congrArg (fun atRoot : input.glueData.Part.At e => input.glueData.Part.restrict atRoot sub)
    (input.activeValue_encode value active).symm).trans ?_).trans (input.activeValue_decode _ _).symm
  let saved := (input.normalizedGlueEncode.apply value).2
  change input.glueData.Part.restrict (saved.openAt active).val sub =
    ((saved.restrict sub).openAt (input.glueFace.stable active sub)).val
  refine (saved.natural CubeSub.identity sub _ (input.glueFace.stable active (CubeSub.identity.thenDo sub))).trans ?_
  exact (saved.pieces_congr (cube_left_identity sub) _ _).trans
    (saved.openAt_restrict sub (input.glueFace.stable active sub)).symm

private def activeProjection : FamilyMap
    (input.normalizedGlueFamily.reindex input.extent.includeFace).projection
    input.upperType.family.projection (Map.identityMap input.exterior) where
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

private theorem activeProjection_member {e : Nat} (parameter : input.exterior.At e)
    (member : (input.normalizedGlueFamily.reindex input.extent.includeFace).fibre parameter) :
    HEq (input.activeProjection.value.apply ⟨parameter, member⟩).2 member :=
  cast_heq _ _

private def activeProjectionLift : input.activeProjection.Lift where
  lift parameter value over :=
    ⟨parameter, cast ((input.normalizedGlueFibre_active parameter.val parameter.property).symm)
      (cast (congrArg input.upperType.family.fibre over) value.2)⟩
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
    input.normalizedGlueFamily.reindex input.extent.includeFace = input.upperType.family := by
  apply Displayed.ext_fields
    (left := input.normalizedGlueFamily.reindex input.extent.includeFace) (right := input.upperType.family)
    (fun parameter => input.normalizedGlueFibre_active parameter.val parameter.property)
  intro e f parameter left right same sub
  let first := input.activeProjection.value.apply ⟨parameter, left⟩
  have members : HEq first.2 right := (input.activeProjection_member parameter left).trans same
  have natural := input.activeProjection.value.natural ⟨parameter, left⟩ sub
  have relation := second_heq natural
  exact (input.activeProjection_member _ _).symm.trans
    (relation.symm.trans (input.upperType.family.restrict_heq rfl members sub))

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
  input.glueData.cchmGlueKan input.cap.kan input.upperType.kan (input.extent.faceTest input.test)
    (input.extent.original_presentation input.allowed) extension

private theorem openAt_congr {e : Nat} {left right : input.glueData.glued.At e}
    (same : left = right) (before : input.glueFace.holds left.1) (after : input.glueFace.holds right.1) :
    (left.2.openAt before).val = (right.2.openAt after).val := by
  subst right
  rfl

private theorem projectPart_equal {e : Nat} {old next : Box input.glueData.contextMap e}
    (same : old = next)
    (whole : input.glueFace.holds old.parameter) (moved : input.glueFace.holds next.parameter) :
    Data.projectPart old whole = Data.projectPart next moved := by
  subst next
  rfl

private theorem rawKan_on_face {e : Nat}
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (box : Box input.glueData.contextMap e) (allowed : Cofibrations.original.allows box.extent)
    (whole : input.glueFace.holds box.parameter)
    (active : input.glueFace.holds ((input.rawKan extension).compose box allowed).1) :
    (((input.rawKan extension).compose box allowed).2.openAt active).val =
      input.upperType.kan.compose (Data.projectPart box whole) allowed := by
  let output := (input.rawKan extension).compose box allowed
  have moved : (Data.wholeExtent box).holds CubeSub.identity := by
    change input.glueFace.holds (box.pull CubeSub.identity).parameter
    rw [pull_identity]
    exact whole
  have exactOutput := input.glueData.cchmGlueKan_on_whole input.cap.kan input.upperType.kan
    (input.extent.faceTest input.test) (input.extent.original_presentation input.allowed) extension
    box allowed CubeSub.identity moved
  exact (input.openAt_congr (input.glueData.glued.identity output).symm active _).trans
    (exactOutput.trans (input.upperType.kan.compose_equal (input.projectPart_equal (pull_identity box) moved whole) _ allowed))


private theorem activeValue_congr {e : Nat} {left right : input.normalizedGlueFamily.total.At e}
    (same : left = right) (before : input.glueFace.holds left.1) (after : input.glueFace.holds right.1) :
    input.activeValue left before = input.activeValue right after := by
  subst right
  rfl

private theorem activeProjection_preserves
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    input.activeProjection.Preserves ((input.normalizedGlueCode extension).reindex input.extent.includeFace).kan
      input.upperType.kan := by
  intro e box allowed
  let code := input.normalizedGlueCode extension
  let change := input.extent.includeFace
  let moved := code.family.reindexFamilyMap change
  let rawBox : Box input.glueData.contextMap e := (moved.mapBox box).map input.normalizedGlueEncode (fun _ => rfl)
  let actual := (code.reindex change).kan.compose box allowed
  let output := (input.rawKan extension).compose rawBox allowed
  have sameOutput : moved.value.apply actual = input.normalizedGlueDecode.apply output :=
    code.reindex_preserves change box allowed
  have activeOutput : input.glueFace.holds output.1 := by
    have sameParameter := congrArg Sigma.fst sameOutput
    change actual.1.val = output.1 at sameParameter
    exact sameParameter ▸ actual.1.property
  have whole : input.glueFace.holds rawBox.parameter := box.parameter.property
  have sameBoxes : Data.projectPart rawBox whole = input.activeProjection.mapBox box := by
    apply Box.ext_components
    · rfl
    · rfl
    · exact input.activeValue_encode (moved.value.apply box.cap) _
    · intro f sub before after
      exact input.activeValue_encode (moved.value.apply (box.side.value sub after)) _
  change input.activeValue (moved.value.apply actual) actual.1.property =
    input.upperType.kan.compose (input.activeProjection.mapBox box) allowed
  exact (input.activeValue_congr sameOutput actual.1.property activeOutput).trans
    ((input.activeValue_decode output activeOutput).trans
      ((input.rawKan_on_face extension rawBox allowed whole activeOutput).trans
        (input.upperType.kan.compose_equal sameBoxes _ _)))

/-- On the exterior face both the literal types and their selected
    composition operations are those of the actual upper endpoint. -/
theorem normalizedGlueCode_reindex_face
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    (input.normalizedGlueCode extension).reindex input.extent.includeFace = input.upperType := by
  refine input.upperType.equal_over input.normalizedGlueFamily_reindex_face input.activeProjection
    (FamilyMap.identityFamily input.upperType.family.projection) ?_ input.activeProjectionLift
    (input.activeProjection_preserves extension) (FamilyMap.identity_preserves input.upperType.kan)
  intro e parameter first next same
  exact Sigma.ext rfl ((input.activeProjection_member parameter first).trans same)


/-- Restriction of the normalized Glue code along each actual exterior
    cube is the given upper wall code, including its chosen Kan data. -/
theorem normalizedGlueCode_onSide
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict (input.normalizedGlueCode extension) sub =
      (input.side.endpoint true).value sub active := by
  let code := input.normalizedGlueCode extension
  let parameter : input.exterior.At e := ⟨Quot.mk _ sub, active⟩
  have name : (nameMap parameter).thenMap input.extent.includeFace = cubeMap sub :=
    nameMap_natural input.extent.includeFace parameter
  have restricted : russellUniverse.restrict code sub = (code.reindex input.extent.includeFace).classify.apply parameter := by
    change code.reindex (cubeMap sub) = (code.reindex input.extent.includeFace).reindex (nameMap parameter)
    rw [code.reindex_compose, name]
  refine restricted.trans ((congrArg (fun family : Fibrant.{0,u} input.exterior => family.classify.apply parameter)
    (input.normalizedGlueCode_reindex_face extension)).trans ?_)
  let decodedFamily : Fibrant.{u+1,u} russellUniverse.{u} := ⟨decoded, decodedKan⟩
  have codeMap : input.upperType.classify = (input.extent.endMap true).thenMap (input.side.lineMap input.test) := by
    change ((decodedFamily.reindex (input.side.lineMap input.test)).reindex (input.extent.endMap true)).classify = _
    rw [decodedFamily.reindex_compose]
    exact classify_decodeFibrant _
  exact (congrArg (fun map => map.apply parameter) codeMap).trans (input.side.lineMap_end input.test sub active true)


end Active

end NatCubical.Glue.Sections.Russell.CompositionInput
