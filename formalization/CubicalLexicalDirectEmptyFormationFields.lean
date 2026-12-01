import CubicalLexicalDirectEffectiveEmptyQuotation

namespace NatCubical.Glue.Sections.EmptyBases

universe u v w

abbrev EmptyAt (context : Presheaf.{u}) : Prop := ∀ {d}, context.At d → False

theorem along {source : Presheaf.{u}} {target : Presheaf.{v}}
    (empty : EmptyAt target) (map : Map source target) : EmptyAt source :=
  fun value => empty (map.apply value)

theorem maps_equal {source : Presheaf.{u}} {target : Presheaf.{v}}
    (empty : EmptyAt source) (first next : Map source target) : first = next :=
  Map.equal_of_apply_eq (fun value => (empty value).elim)

theorem faces_equal {context : Presheaf.{u}} (empty : EmptyAt context)
    (first next : Face context) : first = next := by
  cases first with
  | mk firstHolds firstStable =>
    cases next with
    | mk nextHolds nextStable =>
      have same : @firstHolds = @nextHolds :=
        funext fun _ => funext fun value => (empty value).elim
      cases same
      rfl

theorem face_empty {context : Presheaf.{u}} (empty : EmptyAt context) (face : Face context) :
    EmptyAt face.context :=
  fun value => empty value.val

theorem tests_equal {context : Presheaf.{u}} (empty : EmptyAt context)
    {face : Face context} (first next : face.Test) : first = next := by
  cases first with
  | mk firstTest firstSpec =>
    cases next with
    | mk nextTest nextSpec =>
      have same : @firstTest = @nextTest :=
        funext fun _ => funext fun value => (empty value).elim
      cases same
      rfl

theorem displayed_equal {context : Presheaf.{u}} (empty : EmptyAt context)
    (first next : Displayed.{u,v} context) : first = next := by
  apply Displayed.ext_fields (fun value => (empty value).elim)
  intro d e parameter
  exact (empty parameter).elim

theorem kan_equal {context : Presheaf.{u}} {family : Presheaf.{v}} (empty : EmptyAt context)
    {cof : Cofibrations} {over : Map family context} (first next : Kan cof over) : first = next := by
  cases first with
  | mk firstComp firstUpper firstNatural firstFull =>
    cases next with
    | mk nextComp nextUpper nextNatural nextFull =>
      have same : @firstComp = @nextComp :=
        funext fun _ => funext fun box => (empty box.parameter).elim
      cases same
      rfl

theorem fibrant_equal {context : Presheaf.{u}} (empty : EmptyAt context)
    (first next : Fibrant.{u,v} context) : first = next := by
  cases first with
  | mk firstFamily firstKan =>
    cases next with
    | mk nextFamily nextKan =>
      have same := displayed_equal empty firstFamily nextFamily
      cases same
      exact congrArg (Fibrant.mk firstFamily) (kan_equal empty firstKan nextKan)

theorem total_empty {context : Presheaf.{u}} (empty : EmptyAt context) (family : Displayed.{u,v} context) :
    EmptyAt family.total :=
  along empty family.projection

theorem pathLines_equal {base : Presheaf.{u}} {family : Presheaf.{v}} {ambient : Presheaf.{w}}
    {over : Map family ambient} (empty : EmptyAt base)
    (first next : PathLine base over) : first = next := by
  cases first with
  | mk firstLine firstNatural firstEnd firstAt =>
    cases next with
    | mk nextLine nextNatural nextEnd nextAt =>
      have lines : @firstLine = @nextLine :=
        funext fun _ => funext fun value => (empty value).elim
      cases lines
      have endpoints : firstEnd = nextEnd := funext fun side => maps_equal empty (firstEnd side) (nextEnd side)
      cases endpoints
      rfl

theorem extensions_equal {context : Presheaf.{u}} (empty : EmptyAt context)
    {face : Face context} {data : Data.{u,v} context face} {cof : Cofibrations}
    (first next : Data.FibreExtension (data := data) (cof := cof)) : first = next := by
  cases first with
  | mk firstExtend firstPiece firstBoundary firstNatural firstPath =>
    cases next with
    | mk nextExtend nextPiece nextBoundary nextNatural nextPath =>
      have extensions : @firstExtend = @nextExtend :=
        funext fun _ => funext fun value => (empty (data.baseOver.apply value)).elim
      cases extensions
      rfl

theorem glueInputs_equal {context : Presheaf.{0}} (empty : EmptyAt context)
    (first next : DisplayedGlueInput.{u} context) : first = next := by
  cases first with
  | mk firstFace firstBase firstPart firstMap firstOver firstTest firstPresented =>
    cases next with
    | mk nextFace nextBase nextPart nextMap nextOver nextTest nextPresented =>
      have faces := faces_equal empty firstFace nextFace
      cases faces
      have bases := fibrant_equal empty firstBase nextBase
      cases bases
      have parts := fibrant_equal (face_empty empty firstFace) firstPart nextPart
      cases parts
      have maps := maps_equal (total_empty (face_empty empty firstFace) firstPart.family) firstMap nextMap
      cases maps
      have tests := tests_equal empty firstTest nextTest
      cases tests
      rfl

theorem interval_empty {context : Presheaf.{u}} (empty : EmptyAt context) :
    EmptyAt (Russell.UATransport.intervalProduct context) :=
  fun value => empty value.1

end NatCubical.Glue.Sections.EmptyBases
