import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureCoherentTableSeedComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.TableUniformRoofs

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex vertexSub pre vertex_square evaluate)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open CoherentTableSeedComparison (Table TableMap space sets componentFunctor componentInverse)
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Inverse)

universe m

section Carriers

variable {A B : CoherentTableSeedComparison.Table.{m}} (map : TableMap A B)

private theorem vertex_names {d : Nat} (v : Vertex d) : pre (vertexSub v) Fin.elim0 = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, vertexSub, CubeSub.fromBasic, evaluate, h]

private def emptyPartial (T : Presheaf.{m}) (d : Nat) : Partial T (Extent.empty d) where
  value _ active := (Extent.empty_elim active).elim
  natural _ _ active _ := (Extent.empty_elim active).elim
  congruent _ active _ := (Extent.empty_elim active).elim

/-- A section for each label map, required separately at every
    component of the source. -/
def LabelLifts := ∀ comp : A.Component, ∀ label : B.Label,
  { original : A.Label // map.label comp original = label }


private def pointAt (comp : B.Component) (label : B.Label) : (space B).At 0 :=
  (comp,fun _ => label)

private def labelOfPoint (components : Inverse (componentFunctor.map map)) (comp : A.Component) (label : B.Label)
    (found : (space A).At 0) (over : map.cubical.apply found = pointAt (map.component comp) label) :
    {original : A.Label // map.label comp original = label} := by
  have projected : map.component found.1 = map.component comp := congrArg Prod.fst over
  have source : found.1 = comp :=
    (congrFun components.forward_inv found.1).symm.trans
      ((congrArg components.inv projected).trans (congrFun components.forward_inv comp))
  have selected : map.label found.1 (found.2 Fin.elim0) = label :=
    congrArg (fun value : (space B).At 0 => value.2 Fin.elim0) over
  exact ⟨found.2 Fin.elim0,source ▸ selected⟩

/-- At degree zero the empty-face lift gives surjectivity on labels.
    The component inverse forces the lift to lie in the chosen fibre. -/
def labelLiftsOfChosen
    (lifts : CubeLifting.HasFillers map.cubical Cofibrations.original)
    (components : Inverse (componentFunctor.map map)) : LabelLifts map := by
  intro comp label
  let point : (space B).At 0 := (map.component comp,fun _ => label)
  let found := lifts (Extent.empty 0) (Extent.empty_allowed 0) point (emptyPartial (space A) 0)
    (fun _ active => (Extent.empty_elim active).elim)
  exact labelOfPoint map components comp label found.value found.over

variable {cof : Cofibrations} {d : Nat} {extent : Extent d}
  (parameter : (space B).At d) (boundary : Partial (space A) extent)
  (components : Inverse (componentFunctor.map map)) (labels : LabelLifts map)

private noncomputable def labelAt (vertex : Vertex d) : A.Label := by
  classical
  exact if active : extent.holds (vertexSub vertex) then
      (boundary.value (vertexSub vertex) active).2 Fin.elim0
    else (labels (components.inv parameter.1) (parameter.2 vertex)).val

private theorem in_component
    (over : CubeLifting.OnCube map.cubical parameter boundary)
    {e : Nat} (move : CubeSub d e) (active : extent.holds move) :
    (boundary.value move active).1 = components.inv parameter.1 := by
  have projection : map.component (boundary.value move active).1 = parameter.1 :=
    congrArg Prod.fst (over move active)
  exact (congrFun components.forward_inv (boundary.value move active).1).symm.trans
    (congrArg components.inv projection)

private noncomputable def fillTable
    (over : CubeLifting.OnCube map.cubical parameter boundary) : CubeLifting.Fill map.cubical parameter boundary where
  value := (components.inv parameter.1, labelAt map parameter boundary components labels)
  over := by
    apply Prod.ext (congrFun components.inv_forward parameter.1)
    funext vertex
    change map.label (components.inv parameter.1) (labelAt map parameter boundary components labels vertex) = parameter.2 vertex
    classical
    unfold labelAt
    by_cases active : extent.holds (vertexSub vertex)
    · rw [dite_eq_left active, ← in_component map parameter boundary components over (vertexSub vertex) active]
      exact (congrArg (fun value : (space B).At 0 => value.2 Fin.elim0)
        (over (vertexSub vertex) active)).trans (congrArg parameter.2 (vertex_names vertex))
    · rw [dite_eq_right active]
      exact (labels (components.inv parameter.1) (parameter.2 vertex)).property
  agrees := by
    intro e move active
    apply Prod.ext (in_component map parameter boundary components over move active).symm
    funext vertex
    let next := vertexSub vertex
    let direct := vertexSub (pre move vertex)
    have same := vertex_square move vertex
    have isComposite := extent.stable active next
    have isDirect := (extent.congruent same).mp isComposite
    classical
    change labelAt map parameter boundary components labels (pre move vertex) = (boundary.value move active).2 vertex
    unfold labelAt
    rw [dite_eq_left isDirect]
    have projected := congrArg (fun value : (space A).At 0 => value.2 Fin.elim0)
      (boundary.natural move next active isComposite)
    change (boundary.value move active).2 (pre next Fin.elim0) =
      (boundary.value (move.thenDo next) isComposite).2 Fin.elim0 at projected
    have along := congrArg (fun value : (space A).At 0 => value.2 Fin.elim0)
      (boundary.congruent same isComposite isDirect)
    exact along.symm.trans (projected.symm.trans (congrArg (boundary.value move active).2 (vertex_names vertex)))

/-- On a coherent table the visible vertex labels are copied from the
    actual partial cube. Other labels come from the fibrewise section.
    Signed substitution reads exactly the same visible vertices. -/
noncomputable def uniformOfLabels (components : Inverse (componentFunctor.map map)) (labels : LabelLifts map)
    (cof : Cofibrations) : UniformFillers (over := map.cubical) cof where
  lifts _ _ parameter boundary over := fillTable map parameter boundary components labels over
  natural := by
    intro d e extent allowed parameter boundary over change restricted
    refine Prod.ext ?_ ?_
    · rfl
    funext vertex
    let v := vertexSub (pre change vertex)
    let c := change.thenDo (vertexSub vertex)
    have same := vertex_square change vertex
    change labelAt map parameter boundary components labels (pre change vertex) =
      labelAt map ((space B).restrict parameter change) (boundary.pull change) components labels vertex
    classical
    unfold labelAt
    change (if active : extent.holds v then (boundary.value v active).2 Fin.elim0
        else (labels (components.inv parameter.1) (parameter.2 (pre change vertex))).val) =
      (if active : extent.holds c then (boundary.value c active).2 Fin.elim0
        else (labels (components.inv parameter.1) (parameter.2 (pre change vertex))).val)
    by_cases shown : extent.holds v
    · have actual := (extent.congruent same).mpr shown
      rw [dite_eq_left shown, dite_eq_left actual]
      exact congrArg (fun value : (space A).At 0 => value.2 Fin.elim0)
        (boundary.congruent same actual shown).symm
    · have absent := fun shownC => shown ((extent.congruent same).mp shownC)
      rw [dite_eq_right shown, dite_eq_right absent]

noncomputable def uniformOfChosen (lifts : CubeLifting.HasFillers map.cubical Cofibrations.original) :
    UniformFillers (over := map.cubical) Cofibrations.original :=
  let components := componentInverse map lifts
  uniformOfLabels map components (labelLiftsOfChosen map lifts components) Cofibrations.original

theorem chosen_iff_uniform :
    Nonempty (CubeLifting.HasFillers map.cubical Cofibrations.original) ↔
      Nonempty (UniformFillers (over := map.cubical) Cofibrations.original) :=
  ⟨fun ⟨chosen⟩ => ⟨uniformOfChosen map chosen⟩, fun ⟨uniform⟩ => ⟨uniform.lifts⟩⟩

/-- A relative Kan map is surjective on labels in every component
    when its component map is bijective. Fill the line to the
    requested target label with its empty side. -/
noncomputable def labelLiftsOfKan
    (kan : Kan Cofibrations.original map.cubical)
    (components : Inverse (componentFunctor.map map)) : LabelLifts map := by
  intro comp label
  let initial := Classical.choice A.present
  let line : (space B).At 1 := (map.component comp,fun v => if v 0 then label else map.label comp initial)
  let box : Box map.cubical 0 := {
    parameter := line
    extent := Extent.empty 0
    cap := (comp,fun _ => initial)
    side := {
      value _ active := (Extent.empty_elim active).elim
      natural _ _ active _ := (Extent.empty_elim active).elim
      congruent _ active _ := (Extent.empty_elim active).elim }
    capAt := rfl
    sideAt _ active := (Extent.empty_elim active).elim
    lower _ active := (Extent.empty_elim active).elim }
  exact labelOfPoint map components comp label (kan.compose box (Extent.empty_allowed 0))
    (kan.atUpper box (Extent.empty_allowed 0))

/-- On the actual coherent tables all three descriptions have the
    same existence content: chosen face lifts, uniform face lifts,
    and relative Kan structure with a bijection of components. -/
theorem uniform_iff_Kan_and_components :
    Nonempty (UniformFillers (over := map.cubical) Cofibrations.original) ↔
      Nonempty (Kan Cofibrations.original map.cubical × Inverse (componentFunctor.map map)) :=
  ⟨fun ⟨uniform⟩ => ⟨uniform.kan, componentInverse map uniform.lifts⟩,
    fun ⟨kan,components⟩ => ⟨uniformOfLabels map components (labelLiftsOfKan map kan components) Cofibrations.original⟩⟩

end Carriers

section Transport

open CubicalMaps (Iso)
open BrownDenominators.UniformFillers (ArrowRetract)

variable {A B C D : Presheaf.{m}} {small : Map A B} {large : Map C D}

/-- The elementary retraction argument uses only existence of each
    prescribed-face lift. -/
def retractChosen (retract : ArrowRetract small large)
    (fill : CubeLifting.HasFillers large cof) : CubeLifting.HasFillers small cof := by
  intro d extent allowed base boundary over
  let mapped := CubeLifting.mapPartial retract.intoDomain boundary
  have mappedOver : CubeLifting.OnCube large (retract.intoBase.apply base) mapped :=
    fun move active => (retract.intoSquare (boundary.value move active)).trans
      ((congrArg retract.intoBase.apply (over move active)).trans
        (retract.intoBase.natural base move).symm)
  let extension := fill extent allowed (retract.intoBase.apply base) mapped mappedOver
  exact ⟨retract.backDomain.apply extension.value,
    (retract.backSquare extension.value).trans
      ((congrArg retract.backBase.apply extension.over).trans (retract.baseCancel base)),
    fun move active => (retract.backDomain.natural extension.value move).trans
      ((congrArg retract.backDomain.apply (extension.agrees move active)).trans
        (retract.domainCancel (boundary.value move active)))⟩

/-- A presheaf carries a table presentation if it is naturally
    isomorphic to the actual vertex-label presheaf of a table. -/
structure TableCarrier (A : Presheaf.{m}) where
  data : CoherentTableSeedComparison.Table.{m}
  coordinates : Iso A (space data)

variable (arrow : Map A B) (source : TableCarrier A) (target : TableCarrier B)

def tableMap : Map (space source.data) (space target.data) :=
  source.coordinates.backward.thenMap (arrow.thenMap target.coordinates.forward)

private def intoTable : ArrowRetract arrow (tableMap arrow source target) where
  intoDomain := source.coordinates.forward
  backDomain := source.coordinates.backward
  intoBase := target.coordinates.forward
  backBase := target.coordinates.backward
  intoSquare value := congrArg (arrow.thenMap target.coordinates.forward).apply
    (source.coordinates.backward_forward value)
  backSquare value := (target.coordinates.backward_forward (arrow.apply (source.coordinates.backward.apply value))).symm
  domainCancel := source.coordinates.backward_forward
  baseCancel := target.coordinates.backward_forward

private def outOfTable : ArrowRetract (tableMap arrow source target) arrow where
  intoDomain := source.coordinates.backward
  backDomain := source.coordinates.forward
  intoBase := target.coordinates.backward
  backBase := target.coordinates.forward
  intoSquare value := (target.coordinates.backward_forward (arrow.apply (source.coordinates.backward.apply value))).symm
  backSquare value := congrArg (arrow.thenMap target.coordinates.forward).apply
    (source.coordinates.backward_forward value)
  domainCancel := source.coordinates.forward_backward
  baseCancel := target.coordinates.forward_backward

/-- The chosen and uniform certificates agree on the given physical
    map of table-presented presheaves, without modifying that map. -/
noncomputable def uniformOfTableCarriers
    (witness : CubeLifting.HasFillers arrow Cofibrations.original) :
    UniformFillers (over := arrow) Cofibrations.original := by
  let tableArrow := tableMap arrow source target
  let decoded := TableMap.decode tableArrow
  have exactRead : decoded.cubical = tableArrow := TableMap.cubical_decode tableArrow
  let chosen : CubeLifting.HasFillers tableArrow Cofibrations.original :=
    retractChosen (outOfTable arrow source target) witness
  let uniform := uniformOfChosen decoded (exactRead.symm ▸ chosen)
  have transported : UniformFillers (over := tableArrow) Cofibrations.original := exactRead ▸ uniform
  exact BrownDenominators.UniformFillers.retract (intoTable arrow source target) transported

end Transport

section PrintedModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model)
open RoofFillerIndependence (BareRoof)
open BrownDenominators (UniformLeg UniformRoof uniformRoofCategory)
open RoofNerves

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Faces" => Cofibrations.original

/-- The carrier condition is imposed sortwise on actual printed
    models. Their rows, guards and laws are independent of it. -/
def HasTables (model : Models) : Prop :=
  ∀ sort, Nonempty (TableCarrier (model.carrier.carrier sort))

variable {source target : Models}

theorem uniformLeg_of_tableModels (sourceTables : HasTables covers source) (targetTables : HasTables covers target)
    (arrow : DiagramMap source.carrier target.carrier) (fill : Nonempty (LeftLeg Faces arrow)) :
    Nonempty (UniformLeg arrow Faces) := by
  obtain ⟨cert⟩ := fill
  exact ⟨fun sort => uniformOfTableCarriers (arrow.component sort)
    (Classical.choice (sourceTables sort)) (Classical.choice (targetTables sort)) (cert sort)⟩

variable (source target : Models)

private abbrev Chosen := BareRoof.category covers Faces source target
private abbrev Uniform := uniformRoofCategory covers source target

/-- Restrict the actual chosen roof category to table-presented apices. -/
def chosenTableCategory : SortCategory.{m+1,m} where
  Obj := {roof : (Chosen covers source target).Obj // HasTables covers roof.apex}
  Hom first next := (Chosen covers source target).Hom first.val next.val
  id roof := (Chosen covers source target).id roof.val
  thenDo := (Chosen covers source target).thenDo
  id_then := (Chosen covers source target).id_then
  then_id := (Chosen covers source target).then_id
  assoc := (Chosen covers source target).assoc

/-- The analogous restriction of the uniform roof category. -/
def uniformTableCategory : SortCategory.{m+1,m} where
  Obj := {roof : (Uniform covers source target).Obj // HasTables covers roof.val.apex}
  Hom first next := (Uniform covers source target).Hom first.val next.val
  id roof := (Uniform covers source target).id roof.val
  thenDo := (Uniform covers source target).thenDo
  id_then := (Uniform covers source target).id_then
  then_id := (Uniform covers source target).then_id
  assoc := (Uniform covers source target).assoc

set_option hygiene false in
local notation "ChosenTables" => chosenTableCategory covers source target
set_option hygiene false in
local notation "UniformTables" => uniformTableCategory covers source target

def forgetUniform : Functor (UniformTables) (ChosenTables) where
  obj roof := ⟨roof.val.val,roof.property⟩
  map move := move
  map_id _ := rfl
  map_comp _ _ := rfl

variable (represented : HasTables covers source)

/-- Uniformize the very same roof. Its apex and both leg maps,
    including all their strict row triangles, are definitionally retained. -/
def restoreUniform : Functor (ChosenTables) (UniformTables) where
  obj roof := ⟨⟨roof.val, uniformLeg_of_tableModels covers roof.property represented roof.val.left.carrier roof.val.certified⟩,
    roof.property⟩
  map move := move
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forget_restore :
    (restoreUniform covers source target represented).comp (forgetUniform covers source target) =
      Nerve.identity (ChosenTables) := rfl

theorem restore_forget :
    (forgetUniform covers source target).comp (restoreUniform covers source target represented) =
      Nerve.identity (UniformTables) := rfl

/-- The unrestricted right endpoint is unchanged. At every degree,
    the displayed simplex and all its strict arrows are recovered. -/
theorem recover_chosen_simplex {degree : Nat} (simplex : Nerve.Simplex (ChosenTables) degree) :
    Nerve.map (forgetUniform covers source target) (Nerve.map (restoreUniform covers source target represented) simplex) =
      simplex := rfl

theorem recover_uniform_simplex {degree : Nat} (simplex : Nerve.Simplex (UniformTables) degree) :
    Nerve.map (restoreUniform covers source target represented) (Nerve.map (forgetUniform covers source target) simplex) =
      simplex := rfl

end PrintedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.TableUniformRoofs
