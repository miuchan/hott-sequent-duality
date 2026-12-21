import CubicalRussellUniverse
import CubicalLiftedBoxes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Displayed

variable {context : Presheaf.{w}} {localContext : Presheaf.{z}}
variable (original : Displayed.{w,u} context) (change : Map localContext context)
variable {actual : Displayed.{z,u} localContext} (agrees : original.reindex change = actual)

def realizedMap : FamilyMap actual.projection original.projection change :=
  agrees ▸ original.reindexFamilyMap change

def realizedLift : (original.realizedMap change agrees).Lift := by
  subst actual
  exact original.reindexLift change

theorem realizedMap_value {d : Nat} (value : actual.total.At d) :
    HEq ((original.realizedMap change agrees).value.apply value).2 value.2 := by
  subst actual
  rfl

end Displayed

theorem nameMap_natural {source : Presheaf.{u}} {target : Presheaf.{v}} (map : Map source target)
    (parameter : source.At d) :
    (nameMap parameter).thenMap map = nameMap (map.apply parameter) := by
  apply Map.equal_of_apply_eq
  intro e cube
  induction cube using Quot.ind with
  | mk sub => exact (map.natural parameter sub).symm

namespace Russell

theorem nameMap_code (code : RussellCode.{u} d) :
    nameMap (context := russellUniverse.{u}) code = code.classify := by
  apply Map.equal_of_apply_eq
  intro e parameter
  induction parameter using Quot.ind with
  | mk sub => rfl

theorem decoded_named (code : RussellCode.{u} d) :
    decoded.reindex (nameMap (context := russellUniverse.{u}) code) = code.family :=
  (congrArg decoded.reindex (nameMap_code code)).trans (decode_classify code)

def chartMap (code : RussellCode.{u} d) :
    FamilyMap code.family.projection decoded.projection (nameMap (context := russellUniverse.{u}) code) :=
  decoded.realizedMap _ (decoded_named code)

def chartLift (code : RussellCode.{u} d) : (chartMap code).Lift :=
  decoded.realizedLift _ (decoded_named code)

theorem chartMap_value (code : RussellCode.{u} d) (value : code.family.total.At e) :
    HEq (((chartMap code).value.apply value).2) value.2 :=
  decoded.realizedMap_value _ (decoded_named code) value

theorem chart_reindex_value (code : RussellCode.{u} d) (sub : CubeSub d e)
    (value : ((russellUniverse.{u}).restrict code sub).family.total.At f) :
    (chartMap code).value.apply ((code.family.reindexFamilyMap (cubeMap sub)).value.apply value) =
      (chartMap ((russellUniverse.{u}).restrict code sub)).value.apply value := by
  apply Sigma.ext
  · let projected := code.family.reindexFamilyMap (cubeMap sub)
    let following := (russellUniverse.{u}).restrict code sub
    have names := (congrArg (fun name => name.apply value.1)
      (nameMap_restrict (context := russellUniverse.{u}) code sub)).symm
    exact ((chartMap code).over (projected.value.apply value)).trans
      ((congrArg (nameMap (context := russellUniverse.{u}) code).apply (projected.over value)).trans
        (names.trans ((chartMap following).over value).symm))
  · exact (chartMap_value code _).trans (chartMap_value ((russellUniverse.{u}).restrict code sub) value).symm

theorem chart_reindex_box (code : RussellCode.{u} d) (sub : CubeSub d e)
    (box : Box ((russellUniverse.{u}).restrict code sub).family.projection f) :
    (chartMap code).mapBox ((code.family.reindexFamilyMap (cubeMap sub)).mapBox box) =
      (chartMap ((russellUniverse.{u}).restrict code sub)).mapBox box := by
  apply Box.ext_components
    (left := (chartMap code).mapBox ((code.family.reindexFamilyMap (cubeMap sub)).mapBox box))
    (right := (chartMap ((russellUniverse.{u}).restrict code sub)).mapBox box)
  · exact (congrArg (fun name => name.apply box.parameter)
      (nameMap_restrict (context := russellUniverse.{u}) code sub)).symm
  · rfl
  · exact chart_reindex_value code sub box.cap
  · intro g next active after
    exact chart_reindex_value code sub (box.side.value next active)

variable (box : Box decoded.{u}.projection d)

/-- Regard the code at the actual box line as a family on its
    representable. Lift the cap and every whole wall to that family. -/
def localBox : Box box.parameter.family.projection d :=
  (chartLift box.parameter).liftBox box (genericCube (d+1))
    (nameMap_generic (context := russellUniverse.{u}) box.parameter)

theorem localBox_projects : (chartMap box.parameter).mapBox (localBox box) = box :=
  (chartLift box.parameter).liftBox_projects box (genericCube (d+1))
    (nameMap_generic (context := russellUniverse.{u}) box.parameter)

theorem localBox_pull (sub : CubeSub d e) :
    (localBox box).pull sub =
      (box.parameter.family.reindexFamilyMap (cubeMap sub.lift)).mapBox (localBox (box.pull sub)) := by
  apply (chartLift box.parameter).boxes_equal
  · exact generic_restrict sub.lift
  · exact ((chartMap box.parameter).mapBox_pull (localBox box) sub).symm.trans
      ((congrArg (·.pull sub) (localBox_projects box)).trans
        ((localBox_projects (box.pull sub)).symm.trans
          (chart_reindex_box box.parameter sub.lift (localBox (box.pull sub))).symm))

/-- To compose in the decoded family, compose in the actual code at the
    generic input line and project its upper member back to the decoder. -/
def decodedComposite (allowed : Cofibrations.original.allows box.extent) : decoded.{u}.total.At d :=
  (chartMap box.parameter).value.apply (box.parameter.kan.compose (localBox box) allowed)

theorem decodedComposite_at (allowed : Cofibrations.original.allows box.extent) :
    decoded.projection.apply (decodedComposite box allowed) = box.upper :=
  ((chartMap box.parameter).over _).trans ((congrArg (nameMap (context := russellUniverse.{u}) box.parameter).apply
    (box.parameter.kan.atUpper (localBox box) allowed)).trans
    (((chartMap box.parameter).mapBox_upper (localBox box)).trans (congrArg Box.upper (localBox_projects box))))

theorem decodedComposite_natural (allowed : Cofibrations.original.allows box.extent) (sub : CubeSub d e) :
    decoded.total.restrict (decodedComposite box allowed) sub =
      decodedComposite (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  let cof := Cofibrations.original
  let code := box.parameter
  let codeAfter := (box.pull sub).parameter
  let after := localBox (box.pull sub)
  let codeMap := chartMap code
  refine (codeMap.value.natural (code.kan.compose (localBox box) allowed) sub).trans ?_
  have moves := (code.kan.natural (localBox box) allowed sub).trans
    (code.kan.compose_equal (localBox_pull box sub) _ (cof.pull allowed sub))
  have projected := (code.reindex_preserves (cubeMap sub.lift)) after (cof.pull allowed sub)
  exact (congrArg codeMap.value.apply (moves.trans projected.symm)).trans
    (chart_reindex_value code sub.lift (codeAfter.kan.compose after (cof.pull allowed sub)))

theorem decodedComposite_full (allowed : Cofibrations.original.allows box.extent)
    (active : box.extent.holds CubeSub.identity) :
    decodedComposite box allowed = (box.side.endpoint true).value CubeSub.identity active := by
  let code := box.parameter
  let old := localBox box
  let project := (chartMap code).value
  let wall := old.side.value CubeSub.identity active
  exact (congrArg project.apply (code.kan.full old allowed active)).trans
    ((project.natural wall (CubeSub.close true)).symm.trans
      (congrArg (fun side => decoded.total.restrict side (CubeSub.close true))
        (Box.side_value_eq (localBox_projects box) CubeSub.identity active active)))

def decodedKan : Kan Cofibrations.original decoded.{u}.projection where
  compose box allowed := decodedComposite box allowed
  atUpper box allowed := decodedComposite_at box allowed
  natural box allowed sub := decodedComposite_natural box allowed sub
  full box allowed active := decodedComposite_full box allowed active

def decodeFibrant {context : Presheaf.{w}} (codes : Map context russellUniverse.{u}) : Fibrant.{w,u} context :=
  (⟨decoded, decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex codes

section Classification

variable {context : Presheaf.{w}} (type : Fibrant.{w,u} context)

def classifyTotal : FamilyMap type.family.projection decoded.projection type.classify :=
  decoded.realizedMap type.classify (decode_classify type)

def classifyLift : (classifyTotal type).Lift :=
  decoded.realizedLift type.classify (decode_classify type)

theorem classifyTotal_value {d : Nat} (value : type.family.total.At d) :
    HEq ((classifyTotal type).value.apply value).2 value.2 :=
  decoded.realizedMap_value type.classify (decode_classify type) value

theorem classify_chart_value {d e : Nat} (parameter : context.At d)
    (member : (type.classify.apply parameter).family.total.At e) :
    (classifyTotal type).value.apply ((type.family.reindexFamilyMap (nameMap parameter)).value.apply member) =
      (chartMap (type.classify.apply parameter)).value.apply member := by
  let projected := type.family.reindexFamilyMap (nameMap parameter)
  let localMap := chartMap (type.classify.apply parameter)
  apply Sigma.ext
  · have names := congrArg (fun name => name.apply member.1) (nameMap_natural type.classify parameter)
    exact ((classifyTotal type).over (projected.value.apply member)).trans
      ((congrArg type.classify.apply (projected.over member)).trans (names.trans (localMap.over member).symm))
  · exact (classifyTotal_value type _).trans (chartMap_value (type.classify.apply parameter) member).symm

theorem classify_chart_box {d e : Nat} (parameter : context.At d)
    (box : Box (type.classify.apply parameter).family.projection e) :
    (classifyTotal type).mapBox ((type.family.reindexFamilyMap (nameMap parameter)).mapBox box) =
      (chartMap (type.classify.apply parameter)).mapBox box := by
  apply Box.ext_components
  · exact congrArg (fun name => name.apply box.parameter) (nameMap_natural type.classify parameter)
  · rfl
  · exact classify_chart_value type parameter box.cap
  · intro f sub before after
    exact classify_chart_value type parameter (box.side.value sub before)

theorem localBox_classify (box : Box type.family.projection d) :
    (type.family.reindexFamilyMap (nameMap box.parameter)).mapBox (localBox ((classifyTotal type).mapBox box)) =
      box := by
  apply (classifyLift type).boxes_equal
  · exact nameMap_generic box.parameter
  · exact (classify_chart_box type box.parameter (localBox ((classifyTotal type).mapBox box))).trans
      (localBox_projects ((classifyTotal type).mapBox box))

/-- The lift of a given comp is the actual decoded comp of its code,
    so classification preserves the specified operation itself. -/
theorem classifyTotal_preserves : (classifyTotal type).Preserves type.kan decodedKan := by
  intro d box allowed
  let localInput := localBox ((classifyTotal type).mapBox box)
  let code := type.classify.apply box.parameter
  let projected := type.family.reindexFamilyMap (nameMap box.parameter)
  let actual := code.kan.compose localInput allowed
  have output : projected.value.apply actual = type.kan.compose box allowed :=
    ((type.reindex_preserves (nameMap box.parameter)) localInput allowed).trans
      (type.kan.compose_equal (localBox_classify type box) _ allowed)
  exact (congrArg (classifyTotal type).value.apply output.symm).trans
    (classify_chart_value type box.parameter actual)

theorem decodeFibrant_classify : decodeFibrant type.classify = type := by
  let universeMembers : Fibrant.{u+1,u} russellUniverse.{u} := ⟨decoded, decodedKan⟩
  apply universeMembers.equal_over (left := decodeFibrant type.classify) (right := type)
    (decode_classify type) (decoded.reindexFamilyMap type.classify) (classifyTotal type)
  · intro d parameter x y same
    apply Sigma.ext
    · exact ((classifyTotal type).over ⟨parameter, y⟩).symm
    · exact same.trans (classifyTotal_value type ⟨parameter, y⟩).symm
  · exact decoded.reindexLift type.classify
  · exact universeMembers.reindex_preserves type.classify
  · exact classifyTotal_preserves type

end Classification

theorem classify_decodeFibrant {context : Presheaf.{w}} (codes : Map context russellUniverse.{u}) :
    (decodeFibrant codes).classify = codes := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let members : Fibrant.{u+1,u} russellUniverse.{u} := ⟨decoded, decodedKan⟩
  change (members.reindex codes).reindex (nameMap parameter) = codes.apply parameter
  rw [members.reindex_compose, nameMap_natural codes parameter]
  let code : RussellCode.{u} d := codes.apply parameter
  exact (congrArg members.reindex (nameMap_code code)).trans (decodeFibrant_classify code)

end Russell

end NatCubical.Glue.Sections
