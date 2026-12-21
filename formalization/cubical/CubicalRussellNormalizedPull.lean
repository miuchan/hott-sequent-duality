import CubicalRussellNormalizedGlue
import CubicalRussellCompositionPull

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w x z

namespace Fibrant

private theorem member_cast {A B : Type u} (same : A = B) (value : A) : HEq (cast same value) value := by
  subst B
  rfl

private theorem second_heq {I : Type v} {family : I → Type u} {first next : Sigma family}
    (same : first = next) : HEq first.2 next.2 := by
  subst next
  rfl

/-- For a specified strict map over the parameter change, exact agreement
    of the displayed members determines their restrictions and the chosen
    compositions. -/
theorem reindex_equal_of_fibres {old : Presheaf.{w}} {new : Presheaf.{x}} (change : Map new old)
    (original : Fibrant.{w,u} old) (candidate : Fibrant.{x,u} new)
    (project : FamilyMap candidate.family.projection original.family.projection change)
    (compares : project.Preserves candidate.kan original.kan)
    (fibres : ∀ {d} (parameter : new.At d), original.family.fibre (change.apply parameter) = candidate.family.fibre parameter)
    (members : ∀ {d} (parameter : new.At d) (left : original.family.fibre (change.apply parameter))
      (right : candidate.family.fibre parameter),
      HEq left right → (⟨change.apply parameter, left⟩ : original.family.total.At d) =
        project.value.apply ⟨parameter, right⟩) :
    original.reindex change = candidate := by
  let previous := original.reindex change
  let projection := original.family.reindexFamilyMap change
  let lift := original.family.reindexLift change
  have families : previous.family = candidate.family := by
    apply Displayed.ext_fields
      (left := previous.family) (right := candidate.family) fibres
    intro d e parameter left right equal sub
    let after := new.restrict parameter sub
    let leftEnd := previous.family.restrict left sub
    let rightEnd := candidate.family.restrict right sub
    let returned := cast (fibres after).symm rightEnd
    have matching := members parameter left right equal
    have matchingEnd := members after returned rightEnd (member_cast (fibres after).symm rightEnd)
    have same : projection.value.apply ⟨after, leftEnd⟩ = projection.value.apply ⟨after, returned⟩ :=
      (projection.value.natural ⟨parameter, left⟩ sub).symm.trans
        ((congrArg (fun point => original.family.total.restrict point sub) matching).trans
          ((project.value.natural ⟨parameter, right⟩ sub).trans matchingEnd.symm))
    have total : (⟨after, leftEnd⟩ : previous.family.total.At e) = ⟨after, returned⟩ :=
      lift.ext rfl same
    exact (second_heq total).trans (member_cast (fibres after).symm rightEnd)
  exact original.equal_over families projection project members lift
    (original.reindex_preserves change) compares

end Fibrant

namespace FamilyMap

variable {context : Presheaf.{w}} {raw : Presheaf.{v}} {display : Presheaf.{u}}
variable {rawOver : Map raw context} {over : Map display context}

theorem Lift.proofs_unique {source : Presheaf.{u}} {target : Presheaf.{v}}
    {base : Presheaf.{w}} {changed : Presheaf.{x}}
    {sourceOver : Map source changed} {targetOver : Map target base} {change : Map changed base}
    {map : FamilyMap sourceOver targetOver change} (first next : map.Lift) : first = next := by
  have lifts : @first.lift = @next.lift := by
    funext d parameter value active
    exact first.ext ((first.lift_parameter parameter value active).trans (next.lift_parameter parameter value active).symm)
      ((first.lift_value parameter value active).trans (next.lift_value parameter value active).symm)
  cases first
  cases next
  cases lifts
  rfl


/-- A strict isomorphism presenting the same relative Kan operation on two
    total presheaves. -/
structure Presentation (rawOver : Map raw context) (over : Map display context) where
  encode : FamilyMap over rawOver (Map.identityMap context)
  decode : FamilyMap rawOver over (Map.identityMap context)
  decode_encode : ∀ {d} (member : display.At d), decode.value.apply (encode.value.apply member) = member
  encode_decode : ∀ {d} (member : raw.At d), encode.value.apply (decode.value.apply member) = member

namespace Presentation

variable (presentation : Presentation rawOver over)

def kan (original : Kan cof rawOver) : Kan cof over :=
  original.transfer presentation.encode.value presentation.decode.value
    presentation.encode.over presentation.decode.over presentation.decode_encode

theorem encodeBox (box : Box over d) :
    box.map presentation.encode.value presentation.encode.over = presentation.encode.mapBox box := by
  apply Box.ext_components rfl rfl rfl
  intros
  rfl

theorem encode_preserves (original : Kan cof rawOver) :
    presentation.encode.Preserves (presentation.kan original) original := by
  intro d box allowed
  exact (presentation.encode_decode _).trans
    (original.compose_equal (presentation.encodeBox box) _ _)

theorem decode_preserves (original : Kan cof rawOver) :
    presentation.decode.Preserves original (presentation.kan original) := by
  intro d box allowed
  have boxes : (presentation.decode.mapBox box).map presentation.encode.value presentation.encode.over = box := by
    apply Box.ext_components
    · rfl
    · rfl
    · exact presentation.encode_decode box.cap
    · intro e sub before after
      exact presentation.encode_decode (box.side.value sub after)
  exact congrArg presentation.decode.value.apply (original.compose_equal boxes.symm _ _)

end Presentation

end FamilyMap

namespace Fibrant

/-- Equality of reindexed fibrant codes from literal fibre equality, a
    preserving map of raw Kan presentations, and equality of the raw
    encodings of corresponding literal members. -/
theorem reindex_equal_of_presentations {old : Presheaf.{w}} {new : Presheaf.{x}} (change : Map new old)
    {oldRaw : Presheaf.{v}} {newRaw : Presheaf.{z}}
    {oldOver : Map oldRaw old} {newOver : Map newRaw new}
    (oldFamily : Displayed.{w,u} old) (newFamily : Displayed.{x,u} new)
    (oldPresentation : FamilyMap.Presentation oldOver oldFamily.projection)
    (newPresentation : FamilyMap.Presentation newOver newFamily.projection)
    (oldKan : Kan Cofibrations.original oldOver) (newKan : Kan Cofibrations.original newOver)
    (comparison : FamilyMap newOver oldOver change) (preserves : comparison.Preserves newKan oldKan)
    (fibres : ∀ {d} (parameter : new.At d), oldFamily.fibre (change.apply parameter) = newFamily.fibre parameter)
    (members : ∀ {d} (parameter : new.At d) (left : oldFamily.fibre (change.apply parameter))
      (right : newFamily.fibre parameter), HEq left right →
      oldPresentation.encode.value.apply ⟨change.apply parameter, left⟩ =
        comparison.value.apply (newPresentation.encode.value.apply ⟨parameter, right⟩)) :
    (Fibrant.mk oldFamily (oldPresentation.kan oldKan)).reindex change =
      Fibrant.mk newFamily (newPresentation.kan newKan) := by
  let encodeMap := newPresentation.encode
  let decodeMap := oldPresentation.decode
  let project : FamilyMap newFamily.projection oldFamily.projection change :=
    ⟨(encodeMap.value.thenMap comparison.value).thenMap decodeMap.value, fun member =>
      (decodeMap.over _).trans ((comparison.over _).trans (congrArg change.apply (encodeMap.over member)))⟩
  have composes : project.Preserves (newPresentation.kan newKan) (oldPresentation.kan oldKan) := by
    intro d box allowed
    let rawBox := encodeMap.mapBox box
    let mappedBox := comparison.mapBox rawBox
    have boxes : decodeMap.mapBox mappedBox = project.mapBox box := by
      apply Box.ext_components rfl rfl rfl
      intros
      rfl
    exact (congrArg (fun value => decodeMap.value.apply (comparison.value.apply value))
      (newPresentation.encode_preserves newKan box allowed)).trans
      ((congrArg decodeMap.value.apply (preserves rawBox allowed)).trans
        ((oldPresentation.decode_preserves oldKan mappedBox allowed).trans
          ((oldPresentation.kan oldKan).compose_equal boxes _ _)))
  apply reindex_equal_of_fibres change _ _ project composes fibres
  intro d parameter left right equal
  exact (oldPresentation.decode_encode _).symm.trans
    (congrArg decodeMap.value.apply (members parameter left right equal))

end Fibrant

namespace Russell.CompositionInput

variable {d : Nat} (input : CompositionInput.{u} d)

/-- A literal type chosen in one cube, with its exact encoding as a
    raw Glue value over that cube. -/
structure FibreChart {e : Nat} (parameter : (representable d).At e) where
  fibre : Type u
  encode : fibre → input.glueData.Value parameter
  decode : input.glueData.Value parameter → fibre
  encode_decode : ∀ value, encode (decode value) = value
  decode_encode : ∀ member, decode (encode member) = member

variable (chart : ∀ {e : Nat} (parameter : (representable d).At e), input.FibreChart parameter)

private theorem chart_decode_heq {e : Nat} {first next : (representable d).At e}
    (parameters : first = next) {left : input.glueData.Value first}
    {right : input.glueData.Value next} (values : HEq left right) :
    HEq ((chart first).decode left) ((chart next).decode right) := by
  subst next
  cases values
  rfl

def chartFamily : Displayed.{0,u} (representable d) where
  fibre parameter := (chart parameter).fibre
  restrict {e f parameter} member sub :=
    (chart ((representable d).restrict parameter sub)).decode (((chart parameter).encode member).restrict sub)
  identity := by
    intro e parameter member
    exact (input.chart_decode_heq chart ((representable d).identity parameter)
      ((chart parameter).encode member).restrict_identity).trans
      (heq_of_eq ((chart parameter).decode_encode member))
  compose := by
    intro e f g parameter member first next
    rw [FibreChart.encode_decode]
    exact input.chart_decode_heq chart ((representable d).compose parameter first next)
      (((chart parameter).encode member).restrict_compose first next)
  congruent := by
    intro e f parameter member first next same
    exact input.chart_decode_heq chart ((representable d).congruent parameter same)
      (((chart parameter).encode member).restrict_congruent same)

def chartPresentation : FamilyMap.Presentation input.glueData.contextMap (input.chartFamily chart).projection where
  encode := ⟨{
    apply := fun member => ⟨member.1, (chart member.1).encode member.2⟩
    natural := by
      intro e f member sub
      refine Sigma.ext ?_ ?_
      · rfl
      · exact heq_of_eq ((chart ((representable d).restrict member.1 sub)).encode_decode _).symm
    }, fun _ => rfl⟩
  decode := ⟨{
    apply := fun value => ⟨value.1, (chart value.1).decode value.2⟩
    natural := by
      intro e f value sub
      refine Sigma.ext ?_ ?_
      · rfl
      · change HEq ((chart ((representable d).restrict value.1 sub)).decode
          (((chart value.1).encode ((chart value.1).decode value.2)).restrict sub))
          ((chart ((representable d).restrict value.1 sub)).decode (value.2.restrict sub))
        rw [(chart value.1).encode_decode]
    }, fun _ => rfl⟩
  encode_decode value := Sigma.ext rfl (heq_of_eq ((chart value.1).encode_decode value.2))
  decode_encode member := Sigma.ext rfl (heq_of_eq ((chart member.1).decode_encode member.2))

def chartCode
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    RussellCode.{u} d where
  family := input.chartFamily chart
  kan := (input.chartPresentation chart).kan
    (input.glueData.cchmGlueKan input.cap.kan input.upperType.kan
      (input.extent.faceTest input.test) (input.extent.original_presentation input.allowed) extension)

private theorem normalizedEncodeAt_roundtrip {e : Nat} {parameter : (representable d).At e}
    (value : input.glueData.Value parameter) :
    input.normalizedGlueEncodeAt (input.normalizedGlueDecodeAt value) = value := by
  by_cases active : input.glueFace.holds parameter
  · rw [input.normalizedGlueEncodeAt_active _ active, input.normalizedGlueDecodeAt_active _ active]
    refine (congrArg input.glueData.fromPart ?_).trans (input.glueData.fromPart_openAt value active)
    let piece := value.openAt active
    change (⟨⟨⟨parameter, active⟩, cast (congrArg input.upperType.family.fibre (Subtype.ext piece.property))
      piece.val.2⟩, rfl⟩ : input.glueData.PartAt parameter) = piece
    rcases piece with ⟨⟨⟨source, supported⟩, member⟩, exposed⟩
    change source = parameter at exposed
    subst source
    rfl
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem normalizedDecodeAt_roundtrip {e : Nat} {parameter : (representable d).At e}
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

def normalizedGluePresentation :
    FamilyMap.Presentation input.glueData.contextMap input.normalizedGlueFamily.projection where
  encode := ⟨input.normalizedGlueEncode, fun _ => rfl⟩
  decode := ⟨input.normalizedGlueDecode, fun _ => rfl⟩
  encode_decode value := Sigma.ext rfl (heq_of_eq (input.normalizedEncodeAt_roundtrip value.2))
  decode_encode member := Sigma.ext rfl (heq_of_eq (input.normalizedDecodeAt_roundtrip member.2))


/-- Restrict all the actual input data to the cube named by a generalized
    parameter. The definition respects equality of names in the cube category. -/
def pointInput {e : Nat} (parameter : (representable d).At e) : CompositionInput.{u} e :=
  Quot.lift (fun sub => input.pull sub) (fun _ _ same => input.pull_congruent same) parameter

theorem pointInput_pull {e f : Nat} (sub : CubeSub d e) (parameter : (representable e).At f) :
    (input.pull sub).pointInput parameter = input.pointInput ((cubeMap sub).apply parameter) := by
  induction parameter using Quot.ind with
  | mk after => exact input.pull_compose sub after

structure LocalRawCharts where
  comparison : ∀ {e : Nat} (parameter : (representable d).At e),
    FamilyMap (input.pointInput parameter).glueData.contextMap input.glueData.contextMap (nameMap parameter)
  lift : ∀ {e : Nat} (parameter : (representable d).At e), (comparison parameter).Lift

section LocalRaw

variable {e : Nat} (parameter : (representable d).At e)
variable (charts : input.LocalRawCharts)

private abbrev localInput := input.pointInput parameter

private def localEncode (value : (input.localInput parameter).glueData.Value (genericCube e)) :
    input.glueData.Value parameter :=
  let member : (input.localInput parameter).glueData.glued.At e := ⟨genericCube e, value⟩
  let total := (charts.comparison parameter).value.apply member
  let atParameter : total.1 = parameter := ((charts.comparison parameter).over member).trans (nameMap_generic parameter)
  cast (congrArg input.glueData.Value atParameter) total.2

private theorem localEncode_total (value : (input.localInput parameter).glueData.Value (genericCube e)) :
    (⟨parameter, input.localEncode parameter charts value⟩ : input.glueData.glued.At e) =
      (charts.comparison parameter).value.apply ⟨genericCube e, value⟩ := by
  refine Sigma.ext ?_ (Fibrant.member_cast _ _)
  exact (((charts.comparison parameter).over
    (⟨genericCube e, value⟩ : (input.localInput parameter).glueData.glued.At e)).trans (nameMap_generic parameter)).symm

private def localLift (value : input.glueData.Value parameter) :
    (input.localInput parameter).glueData.Value (genericCube e) :=
  let lifted := (charts.lift parameter).lift (genericCube e) ⟨parameter, value⟩ (nameMap_generic parameter).symm
  let atParameter : lifted.1 = genericCube e :=
    (charts.lift parameter).lift_parameter (genericCube e) ⟨parameter, value⟩ (nameMap_generic parameter).symm
  cast (congrArg (input.localInput parameter).glueData.Value atParameter) lifted.2

private theorem localLift_total (value : input.glueData.Value parameter) :
    (⟨genericCube e, input.localLift parameter charts value⟩ : (input.localInput parameter).glueData.glued.At e) =
      (charts.lift parameter).lift (genericCube e) ⟨parameter, value⟩ (nameMap_generic parameter).symm := by
  refine Sigma.ext ((charts.lift parameter).lift_parameter (genericCube e) ⟨parameter, value⟩
    (nameMap_generic parameter).symm).symm ?_
  exact Fibrant.member_cast _ _

private theorem localEncode_lift (value : input.glueData.Value parameter) :
    input.localEncode parameter charts (input.localLift parameter charts value) = value := by
  have total : (⟨parameter, input.localEncode parameter charts (input.localLift parameter charts value)⟩ :
      input.glueData.glued.At e) = ⟨parameter, value⟩ :=
    (input.localEncode_total parameter charts _).trans
      ((congrArg (charts.comparison parameter).value.apply (input.localLift_total parameter charts value)).trans
        ((charts.lift parameter).lift_value _ _ _))
  exact eq_of_heq (Fibrant.second_heq total)

private theorem localLift_encode (value : (input.localInput parameter).glueData.Value (genericCube e)) :
    input.localLift parameter charts (input.localEncode parameter charts value) = value := by
  let encoded := input.localEncode parameter charts value
  have total : (⟨genericCube e, input.localLift parameter charts encoded⟩ :
      (input.localInput parameter).glueData.glued.At e) = ⟨genericCube e, value⟩ := by
    refine (charts.lift parameter).ext ?_ ?_
    · rfl
    · exact (congrArg (charts.comparison parameter).value.apply (input.localLift_total parameter charts encoded)).trans
        (((charts.lift parameter).lift_value _ _ _).trans (input.localEncode_total parameter charts value))
  exact eq_of_heq (Fibrant.second_heq total)

def localChart : input.FibreChart parameter where
  fibre := (input.pointInput parameter).normalizedGlueFibre (genericCube e)
  encode member := input.localEncode parameter charts ((input.pointInput parameter).normalizedGlueEncodeAt member)
  decode value := (input.pointInput parameter).normalizedGlueDecodeAt (input.localLift parameter charts value)
  encode_decode value := by
    rw [(input.pointInput parameter).normalizedEncodeAt_roundtrip, input.localEncode_lift]
  decode_encode member := by
    rw [input.localLift_encode, (input.pointInput parameter).normalizedDecodeAt_roundtrip]

theorem localChart_encode_total (member : (input.localChart parameter charts).fibre) :
    (⟨parameter, (input.localChart parameter charts).encode member⟩ : input.glueData.glued.At e) =
      (charts.comparison parameter).value.apply
        ⟨genericCube e, (input.pointInput parameter).normalizedGlueEncodeAt member⟩ :=
  input.localEncode_total parameter charts _

end LocalRaw

def strictGlueCode (charts : input.LocalRawCharts)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    RussellCode.{u} d :=
  input.chartCode (fun parameter => input.localChart parameter charts) extension


def strictGlueRawKan
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    Kan Cofibrations.original input.glueData.contextMap :=
  input.glueData.cchmGlueKan input.cap.kan input.upperType.kan
    (input.extent.faceTest input.test) (input.extent.original_presentation input.allowed) extension

private theorem local_fibre_heq {e : Nat} {first next : CompositionInput.{u} e}
    (same : first = next) {left : first.normalizedGlueFibre (genericCube e)}
    {right : next.normalizedGlueFibre (genericCube e)} (members : HEq left right) :
    HEq (⟨genericCube e, first.normalizedGlueEncodeAt left⟩ : first.glueData.glued.At e)
      (⟨genericCube e, next.normalizedGlueEncodeAt right⟩ : next.glueData.glued.At e) := by
  subst next
  cases members
  rfl

/-- The only remaining conditions for strict pullback are compatibility
    of the named raw charts and preservation of the raw chosen operations. -/
theorem strictGlueCode_pull {e : Nat} (sub : CubeSub d e)
    (oldCharts : input.LocalRawCharts) (newCharts : (input.pull sub).LocalRawCharts)
    (oldExtension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (newExtension : Data.FibreExtension (data := (input.pull sub).glueData) (cof := Cofibrations.original))
    (comparison : FamilyMap (input.pull sub).glueData.contextMap input.glueData.contextMap (cubeMap sub))
    (preserves : comparison.Preserves ((input.pull sub).strictGlueRawKan newExtension) (input.strictGlueRawKan oldExtension))
    (chartsCompose : ∀ {f} (parameter : (representable e).At f)
      (left : (input.pointInput ((cubeMap sub).apply parameter)).glueData.glued.At f)
      (right : ((input.pull sub).pointInput parameter).glueData.glued.At f),
      HEq left right →
        (oldCharts.comparison ((cubeMap sub).apply parameter)).value.apply left =
          comparison.value.apply ((newCharts.comparison parameter).value.apply right)) :
    russellUniverse.restrict (input.strictGlueCode oldCharts oldExtension) sub =
      (input.pull sub).strictGlueCode newCharts newExtension := by
  apply Fibrant.reindex_equal_of_presentations (cubeMap sub)
    (input.chartFamily (fun parameter => input.localChart parameter oldCharts))
    ((input.pull sub).chartFamily (fun parameter => (input.pull sub).localChart parameter newCharts))
    (input.chartPresentation (fun parameter => input.localChart parameter oldCharts))
    ((input.pull sub).chartPresentation (fun parameter => (input.pull sub).localChart parameter newCharts))
    (input.strictGlueRawKan oldExtension) ((input.pull sub).strictGlueRawKan newExtension) comparison preserves
  · intro f parameter
    exact congrArg (fun (chartInput : CompositionInput.{u} f) => chartInput.normalizedGlueFibre (genericCube f))
      (input.pointInput_pull sub parameter).symm
  · intro f parameter left right matching
    exact (input.localChart_encode_total _ oldCharts left).trans
      ((chartsCompose parameter _ _ (local_fibre_heq (input.pointInput_pull sub parameter).symm matching)).trans
        (congrArg comparison.value.apply ((input.pull sub).localChart_encode_total parameter newCharts right).symm))


theorem pointInput_active {e : Nat} (parameter : (representable d).At e) :
    (input.pointInput parameter).glueFace.holds (genericCube e) ↔ input.glueFace.holds parameter := by
  induction parameter using Quot.ind with
  | mk sub =>
    change input.extent.holds (sub.thenDo CubeSub.identity) ↔ input.extent.holds sub
    rw [cube_right_identity]

theorem pointInput_upperFibre {e : Nat} (parameter : (representable d).At e)
    (here : input.glueFace.holds parameter)
    (there : (input.pointInput parameter).glueFace.holds (genericCube e)) :
    (input.pointInput parameter).upperType.family.fibre ⟨genericCube e, there⟩ =
      input.upperType.family.fibre ⟨parameter, here⟩ := by
  revert there here
  induction parameter using Quot.ind with
  | mk sub =>
    intro here there
    have families := congrArg Fibrant.family (input.upperType_pull sub)
    refine (congrArg (fun (family : Displayed.{0,u} (input.pull sub).exterior) =>
      family.fibre ⟨genericCube e, there⟩) families).trans ?_
    apply congrArg input.upperType.family.fibre
    apply Subtype.ext
    exact nameMap_generic (context := representable d) (Quot.mk _ sub)

/-- The raw value determined by one member of the literal upper fibre. -/
def upperRawValue {e : Nat} (parameter : (representable d).At e) (active : input.glueFace.holds parameter)
    (member : input.upperType.family.fibre ⟨parameter, active⟩) : input.glueData.glued.At e :=
  ⟨parameter, input.glueData.fromPart ⟨⟨⟨parameter, active⟩, member⟩, rfl⟩⟩

private theorem normalizedEncode_upper {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter) (member : input.normalizedGlueFibre parameter) :
    input.normalizedGlueEncode.apply ⟨parameter, member⟩ =
      input.upperRawValue parameter active (cast (input.normalizedGlueFibre_active parameter active) member) :=
  Sigma.ext rfl (heq_of_eq (input.normalizedGlueEncodeAt_active member active))

/-- A chart calibrated by the actual endpoint presentation carries the
    literal upper member to its prescribed raw Glue value. -/
def LocalRawCharts.PreservesUpper (charts : input.LocalRawCharts) : Prop :=
  ∀ {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter)
    (localActive : (input.pointInput parameter).glueFace.holds (genericCube e))
    (localMember : (input.pointInput parameter).upperType.family.fibre ⟨genericCube e, localActive⟩)
    (member : input.upperType.family.fibre ⟨parameter, active⟩), HEq localMember member →
      (charts.comparison parameter).value.apply
        ((input.pointInput parameter).upperRawValue (genericCube e) localActive localMember) =
          input.upperRawValue parameter active member

/-- Compatible charts preserve all endpoint codes on the true face,
    including the choice of composition. -/
theorem strictGlueCode_reindex_face (charts : input.LocalRawCharts)
    (onUpper : charts.PreservesUpper)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    (input.strictGlueCode charts extension).reindex input.extent.includeFace = input.upperType := by
  let normal := input.normalizedGlueCode extension
  let strict := input.strictGlueCode charts extension
  let change := input.extent.includeFace
  let normalPresentation := input.normalizedGluePresentation
  let strictPresentation := input.chartPresentation (fun parameter => input.localChart parameter charts)
  let compare := strictPresentation.encode.thenFamily normalPresentation.decode
  let pullMap := strict.family.reindexFamilyMap change
  let projection : FamilyMap (strict.reindex change).family.projection normal.family.projection change :=
    pullMap.thenFamily compare
  have preserves : projection.Preserves (strict.reindex change).kan normal.kan := by
    exact FamilyMap.Preserves.thenFamily (strict.reindex_preserves change)
      (FamilyMap.Preserves.thenFamily (strictPresentation.encode_preserves (input.strictGlueRawKan extension))
        (normalPresentation.decode_preserves (input.strictGlueRawKan extension)))
  have compareFamily : normal.reindex change = strict.reindex change := by
    apply Fibrant.reindex_equal_of_fibres change normal (strict.reindex change) projection preserves
    · intro e parameter
      let active := parameter.property
      let localActive := (input.pointInput_active parameter.val).mpr active
      exact (input.normalizedGlueFibre_active parameter.val active).trans
        (((input.pointInput_upperFibre parameter.val active localActive).symm).trans
          ((input.pointInput parameter.val).normalizedGlueFibre_active (genericCube e) localActive).symm)
    · intro e parameter left right same
      let active := parameter.property
      let localActive := (input.pointInput_active parameter.val).mpr active
      let leftUpper := cast (input.normalizedGlueFibre_active parameter.val active) left
      let rightUpper := cast ((input.pointInput parameter.val).normalizedGlueFibre_active (genericCube e) localActive) right
      have matching : HEq rightUpper leftUpper := (Fibrant.member_cast _ right).trans
        (same.symm.trans (Fibrant.member_cast _ left).symm)
      have encoded : normalPresentation.encode.value.apply ⟨parameter.val, left⟩ =
          strictPresentation.encode.value.apply ⟨parameter.val, right⟩ :=
        (input.normalizedEncode_upper parameter.val active left).trans
          ((onUpper parameter.val active localActive rightUpper leftUpper matching).symm.trans
            ((congrArg (charts.comparison parameter.val).value.apply
              ((input.pointInput parameter.val).normalizedEncode_upper (genericCube e) localActive right)).symm.trans
                (input.localChart_encode_total parameter.val charts right).symm))
      exact (normalPresentation.decode_encode _).symm.trans
        (congrArg normalPresentation.decode.value.apply encoded)
  exact compareFamily.symm.trans (input.normalizedGlueCode_reindex_face extension)

theorem strictGlueCode_onSide (charts : input.LocalRawCharts)
    (onUpper : charts.PreservesUpper)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict (input.strictGlueCode charts extension) sub =
      (input.side.endpoint true).value sub active := by
  let parameter : input.exterior.At e := ⟨Quot.mk _ sub, active⟩
  have name : (nameMap parameter).thenMap input.extent.includeFace = cubeMap sub :=
    nameMap_natural input.extent.includeFace parameter
  have restriction (code : RussellCode.{u} d) :
      russellUniverse.restrict code sub = (code.reindex input.extent.includeFace).classify.apply parameter := by
    change code.reindex (cubeMap sub) = (code.reindex input.extent.includeFace).reindex (nameMap parameter)
    rw [code.reindex_compose, name]
  have compare := (input.strictGlueCode_reindex_face charts onUpper extension).trans
    (input.normalizedGlueCode_reindex_face extension).symm
  exact (restriction _).trans
    ((congrArg (fun (code : Fibrant.{0,u} input.exterior) => code.classify.apply parameter) compare).trans
      ((restriction _).symm.trans (input.normalizedGlueCode_onSide extension sub active)))


section RepresentativeCharts

variable (comparison : ∀ {e : Nat} (sub : CubeSub d e),
  FamilyMap (input.pull sub).glueData.contextMap input.glueData.contextMap (cubeMap sub))
variable (comparesCongruent : ∀ {e : Nat} {first next : CubeSub d e},
  CubeEquivalent first next → HEq (comparison first) (comparison next))

def namedRawComparison {e : Nat} (parameter : (representable d).At e) :
    FamilyMap (input.pointInput parameter).glueData.contextMap input.glueData.contextMap (nameMap parameter) :=
  Quot.hrecOn (motive := fun (point : (representable d).At e) =>
    FamilyMap (input.pointInput point).glueData.contextMap input.glueData.contextMap (nameMap point))
    parameter (fun sub => comparison sub) (fun _ _ same => comparesCongruent same)

variable (lifts : ∀ {e : Nat} (sub : CubeSub d e), (comparison sub).Lift)

/-- Actual charts descend from coherent raw comparison maps on cube
    representatives. The choice of an exact lift is unique. -/
def localRawChartsOf : input.LocalRawCharts where
  comparison parameter := input.namedRawComparison comparison comparesCongruent parameter
  lift {e} parameter :=
    @Quot.recOnSubsingleton (CubeSub d e) CubeEquivalent
      (fun (point : (representable d).At e) => (input.namedRawComparison comparison comparesCongruent point).Lift)
      (fun _ => ⟨FamilyMap.Lift.proofs_unique⟩) parameter (fun sub => lifts sub)

theorem localRawChartsOf_comparison {e : Nat} (sub : CubeSub d e) :
    (input.localRawChartsOf comparison comparesCongruent lifts).comparison (Quot.mk _ sub) = comparison sub := rfl

theorem localRawChartsOf_preservesUpper
    (onRepresentative : ∀ {e : Nat} (sub : CubeSub d e)
      (before : (input.pull sub).glueFace.holds (genericCube e))
      (after : input.glueFace.holds (Quot.mk _ sub))
      (localMember : (input.pull sub).upperType.family.fibre ⟨genericCube e, before⟩)
      (member : input.upperType.family.fibre ⟨Quot.mk _ sub, after⟩),
      HEq localMember member →
        (comparison sub).value.apply ((input.pull sub).upperRawValue (genericCube e) before localMember) =
          input.upperRawValue (Quot.mk _ sub) after member) :
    (input.localRawChartsOf comparison comparesCongruent lifts).PreservesUpper := by
  intro e parameter
  induction parameter using Quot.ind with
  | mk sub =>
    intro active localActive localMember member same
    exact onRepresentative sub localActive active localMember member same

end RepresentativeCharts


theorem rawComparison_upperValue {e : Nat} (sub : CubeSub d e)
    (before : (input.pull sub).glueFace.holds (genericCube e))
    (after : input.glueFace.holds (Quot.mk _ sub))
    (localMember : (input.pull sub).upperType.family.fibre ⟨genericCube e, before⟩)
    (member : input.upperType.family.fibre ⟨Quot.mk _ sub, after⟩)
    (same : HEq localMember member) :
    (input.rawComparison sub).value.apply ((input.pull sub).upperRawValue (genericCube e) before localMember) =
      input.upperRawValue (Quot.mk _ sub) after member := by
  let comparison := input.rawDataComparison sub
  let sourcePart : (input.pull sub).glueData.Part.At e := ⟨⟨genericCube e, before⟩, localMember⟩
  let targetPart : input.glueData.Part.At e := ⟨⟨Quot.mk _ sub, after⟩, member⟩
  have parameters : (cubeMap sub).apply (genericCube e) = (Quot.mk _ sub : (representable d).At e) :=
    nameMap_generic (context := representable d) (Quot.mk _ sub)
  have samePart : comparison.part.value.apply sourcePart = targetPart := by
    refine Sigma.ext (Subtype.ext ((comparison.part.over sourcePart).trans parameters)) ?_
    exact (input.upperRestriction_member sub sourcePart).trans same
  refine Sigma.ext parameters ?_
  refine Data.Value.heq_components parameters ?_ ?_
  · exact (comparison.forward sourcePart).trans (congrArg input.glueData.forward.apply samePart)
  · intro f restrict first next
    exact (comparison.part.value.natural sourcePart restrict).symm.trans
      (congrArg (fun point => input.glueData.Part.restrict point restrict) samePart)

theorem rawCharts_preserve_upper
    (congruent : ∀ {e : Nat} {first next : CubeSub d e},
      CubeEquivalent first next → HEq (input.rawComparison first) (input.rawComparison next)) :
    (input.localRawChartsOf (fun sub => input.rawComparison sub) congruent (fun sub => input.rawLift sub)).PreservesUpper :=
  input.localRawChartsOf_preservesUpper _ congruent _ (fun sub => input.rawComparison_upperValue sub)


/-- Specialization of strict pullback to the raw comparison of actual
    composition inputs. Its chart-composition premise is stated solely
    on cube-substitution representatives. -/
theorem strictGlueCode_pull_of_raw {e : Nat} (sub : CubeSub d e)
    (oldCongruent : ∀ {f : Nat} {first next : CubeSub d f},
      CubeEquivalent first next → HEq (input.rawComparison first) (input.rawComparison next))
    (newCongruent : ∀ {f : Nat} {first next : CubeSub e f},
      CubeEquivalent first next → HEq ((input.pull sub).rawComparison first) ((input.pull sub).rawComparison next))
    (oldExtension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (newExtension : Data.FibreExtension (data := (input.pull sub).glueData) (cof := Cofibrations.original))
    (preserves : (input.rawComparison sub).Preserves ((input.pull sub).strictGlueRawKan newExtension)
      (input.strictGlueRawKan oldExtension))
    (rawCompose : ∀ {f : Nat} (next : CubeSub e f)
      (left : (input.pull (sub.thenDo next)).glueData.glued.At f)
      (right : ((input.pull sub).pull next).glueData.glued.At f),
      HEq left right → (input.rawComparison (sub.thenDo next)).value.apply left =
        (input.rawComparison sub).value.apply (((input.pull sub).rawComparison next).value.apply right)) :
    russellUniverse.restrict
      (input.strictGlueCode (input.localRawChartsOf (fun after => input.rawComparison after) oldCongruent
        (fun after => input.rawLift after)) oldExtension) sub =
      (input.pull sub).strictGlueCode
        ((input.pull sub).localRawChartsOf (fun after => (input.pull sub).rawComparison after) newCongruent
          (fun after => (input.pull sub).rawLift after)) newExtension := by
  apply input.strictGlueCode_pull sub _ _ oldExtension newExtension (input.rawComparison sub) preserves
  intro f parameter
  induction parameter using Quot.ind with
  | mk after => exact rawCompose after


end Russell.CompositionInput

end NatCubical.Glue.Sections
