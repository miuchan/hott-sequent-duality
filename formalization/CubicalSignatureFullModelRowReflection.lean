import CubicalSignatureRelativeRowAdjunction
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FullModelRowReflection

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe m u v w x

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "FullCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Model" => RoofLocalization.Model covers sortEq

/-- The full subcategory on models whose complete tuple of inputs
    determines its constructor row. It retains all strict row maps. -/
def separatedCategory : SortCategory.{m+1,m} where
  Obj := {model : Model // RowImage.Separated model.rows}
  Hom a b := (FullCat).Hom a.val b.val
  id a := (FullCat).id a.val
  thenDo first next := (FullCat).thenDo first next
  id_then arrow := (FullCat).id_then arrow
  then_id arrow := (FullCat).then_id arrow
  assoc a b c := (FullCat).assoc a b c

set_option hygiene false in
local notation "SepCat" => separatedCategory covers sortEq

variable {covers sortEq}

private theorem strict_ext {a b : Model} (separates : RowImage.Separated b.rows)
    {first next : (FullCat).Hom a b} (same : first.carrier = next.carrier) : first = next := by
  apply RoofLocalization.Strict.ext covers same
  intro op row
  apply separates
  intro slot
  exact (first.rows.input row slot).trans
    ((congrArg (fun map : DiagramMap a.carrier b.carrier =>
      (map.component _).apply (a.rows.input row slot)) same).trans (next.rows.input row slot).symm)

private theorem image_separated (model : Model) :
    RowImage.Separated (RoofLocalization.imageModel covers model).rows := by
  intro op first next same
  exact Subtype.ext (Prod.ext (funext same)
    ((RoofLocalization.imageModel covers model).full.1.functional first next same))

/-- A strict representative on an image row reads back its actual row
    in the original model, over the identity map of the carrier. -/
noncomputable def representative (model : Model) :
    (FullCat).Hom (RoofLocalization.imageModel covers model) model :=
  ⟨CoverModels.identity model.carrier, {
    row row := Classical.choose row.property
    input row slot := congrArg (fun data => data.1 slot) (Classical.choose_spec row.property)
    output row := congrArg Prod.snd (Classical.choose_spec row.property) }⟩

theorem representative_project (model : Model) :
    (FullCat).thenDo (representative model) (RoofLocalization.collapse covers model) =
      (FullCat).id (RoofLocalization.imageModel covers model) :=
  strict_ext (image_separated model) rfl

theorem project_representative (model : Model) (separates : RowImage.Separated model.rows) :
    (FullCat).thenDo (RoofLocalization.collapse covers model) (representative model) = (FullCat).id model :=
  strict_ext separates rfl

variable (covers sortEq)

def inclusion : Functor SepCat FullCat where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def reflect : Functor FullCat SepCat where
  obj model := ⟨RoofLocalization.imageModel covers model, image_separated model⟩
  map {a b} arrow :=
    (FullCat).thenDo (representative a) ((FullCat).thenDo arrow (RoofLocalization.collapse covers b))
  map_id a := strict_ext (image_separated a) rfl
  map_comp {_ _ c} _ _ := strict_ext (image_separated c) rfl

/-- The projection is a natural transformation on complete strict
    maps, including the row functions. -/
def unit : Transformation (Nerve.identity FullCat) ((reflect covers sortEq).comp (inclusion covers sortEq)) where
  component := RoofLocalization.collapse covers
  natural {_ b} _ := strict_ext (image_separated b) rfl

noncomputable def counit :
    Transformation ((inclusion covers sortEq).comp (reflect covers sortEq)) (Nerve.identity SepCat) where
  component a := representative a.val
  natural {_ b} _ := strict_ext b.property rfl

def separatedUnit :
    Transformation (Nerve.identity SepCat) ((inclusion covers sortEq).comp (reflect covers sortEq)) where
  component model := RoofLocalization.collapse covers model.val
  natural {_ b} _ := strict_ext (image_separated b.val) rfl

noncomputable def separatedInverse (model : (SepCat).Obj) :
    Inverse ((separatedUnit covers sortEq).component model) :=
  ⟨(counit covers sortEq).component model,
    project_representative model.val model.property, representative_project model.val⟩

theorem unit_carrier (model : Model) :
    ((unit covers sortEq).component model).carrier = CoverModels.identity model.carrier :=
  rfl

theorem reflect_carrier {a b : Model} (arrow : (FullCat).Hom a b) :
    ((reflect covers sortEq).map arrow).carrier = arrow.carrier :=
  rfl

def unit_certified (cof : Cofibrations) (model : Model) :
    LeftLeg cof ((unit covers sortEq).component model).carrier :=
  RoofLocalization.collapse_certified covers cof model

def reflect_certified (cof : Cofibrations) {a b : Model} (arrow : (FullCat).Hom a b)
    (lifting : LeftLeg cof arrow.carrier) : LeftLeg cof ((reflect covers sortEq).map arrow).carrier :=
  lifting

def separatedUnit_certified (cof : Cofibrations) (model : (SepCat).Obj) :
    LeftLeg cof ((separatedUnit covers sortEq).component model).carrier :=
  unit_certified covers sortEq cof model.val

structure HomBijection (source : Model) (target : (SepCat).Obj) where
  fromImage : (SepCat).Hom ((reflect covers sortEq).obj source) target →
    (FullCat).Hom source target.val
  toImage : (FullCat).Hom source target.val →
    (SepCat).Hom ((reflect covers sortEq).obj source) target
  right_left : ∀ arrow, toImage (fromImage arrow) = arrow
  left_right : ∀ arrow, fromImage (toImage arrow) = arrow

/-- The adjunction with the full inclusion is a bijection of
    complete strict maps, including their row functions. -/
noncomputable def homBijection (source : Model) (target : (SepCat).Obj) :
    HomBijection covers sortEq source target where
  fromImage arrow := (FullCat).thenDo (RoofLocalization.collapse covers source) arrow
  toImage arrow := (FullCat).thenDo (representative source) arrow
  right_left _ := strict_ext target.property rfl
  left_right _ := strict_ext target.property rfl

theorem naturalSource {source next : Model} (target : (SepCat).Obj) (arrow : (FullCat).Hom source next)
    (mediates : (SepCat).Hom ((reflect covers sortEq).obj next) target) :
    (homBijection covers sortEq source target).fromImage ((SepCat).thenDo ((reflect covers sortEq).map arrow) mediates) =
      (FullCat).thenDo arrow ((homBijection covers sortEq next target).fromImage mediates) :=
  strict_ext target.property rfl

theorem naturalTarget (source : Model) {first next : (SepCat).Obj} (arrow : (SepCat).Hom first next)
    (mediates : (SepCat).Hom ((reflect covers sortEq).obj source) first) :
    (homBijection covers sortEq source next).fromImage ((SepCat).thenDo mediates arrow) =
      (FullCat).thenDo ((homBijection covers sortEq source first).fromImage mediates) arrow :=
  strict_ext next.property rfl

noncomputable def fullNerveHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity FullCat) ((reflect covers sortEq).comp (inclusion covers sortEq)) :=
  Nerve.transformationHomotopy (unit covers sortEq)

noncomputable def separatedNerveHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity SepCat) ((inclusion covers sortEq).comp (reflect covers sortEq)) :=
  Nerve.transformationHomotopy (separatedUnit covers sortEq)

section Localization

variable (cof : Cofibrations)

set_option hygiene false in
local notation "RoofCat" => RoofLocalization.roofCategory covers sortEq cof
set_option hygiene false in
local notation "Graph" => RoofLocalization.graph (sortEq := sortEq) covers cof

/-- The full subcategory of the actual ordinary roof localization
    on separated models. Its Hom types are the original roof classes. -/
noncomputable def separatedRoofs : SortCategory.{m+1,m+1} where
  Obj := (SepCat).Obj
  Hom a b := (RoofCat).Hom a.val b.val
  id a := (RoofCat).id a.val
  thenDo first next := (RoofCat).thenDo first next
  id_then arrow := (RoofCat).id_then arrow
  then_id arrow := (RoofCat).then_id arrow
  assoc first next last := (RoofCat).assoc first next last

set_option hygiene false in
local notation "SepRoof" => separatedRoofs covers sortEq cof

noncomputable def localizedInclusion : Functor SepRoof RoofCat where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def separatedGraph : Functor SepCat SepRoof where
  obj := id
  map arrow := (Graph).map arrow
  map_id a := (Graph).map_id a.val
  map_comp first next := (Graph).map_comp first next

theorem separatedGraph_agrees :
    (separatedGraph covers sortEq cof).comp (localizedInclusion covers sortEq cof) =
      (inclusion covers sortEq).comp (Graph) :=
  rfl

noncomputable def graphReflect : Functor FullCat SepRoof :=
  (reflect covers sortEq).comp (separatedGraph covers sortEq cof)

private noncomputable def graphReflectInverts {a b : Model} (arrow : (FullCat).Hom a b)
    (lifting : LeftLeg cof arrow.carrier) : Inverse ((graphReflect covers sortEq cof).map arrow) :=
  let strict := (reflect covers sortEq).map arrow
  let inverse := RoofLocalization.graph_inverts covers cof strict (reflect_certified covers sortEq cof arrow lifting)
  ⟨inverse.inv, inverse.forward_inv, inverse.inv_forward⟩

/-- The separated reflection descends through the actual ordinary
    localization universal property at the certified left legs. -/
noncomputable def localizedReflect : Functor RoofCat SepRoof :=
  RoofLocalization.extend covers cof (graphReflect covers sortEq cof) (graphReflectInverts covers sortEq cof)

theorem localizedReflect_graph :
    (Graph).comp (localizedReflect covers sortEq cof) = graphReflect covers sortEq cof :=
  RoofLocalization.extend_graph covers cof _ _

private theorem map_heq {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F G : Functor D E}
    (same : F = G) {a b : D.Obj} (arrow : D.Hom a b) : HEq (F.map arrow) (G.map arrow) := by
  cases same
  rfl

private theorem localized_arrow {a b : Model} (arrow : (FullCat).Hom a b) :
    (localizedReflect covers sortEq cof).map ((Graph).map arrow) =
      (Graph).map ((reflect covers sortEq).map arrow) :=
  eq_of_heq (map_heq (localizedReflect_graph covers sortEq cof) arrow)

set_option hygiene false in
local notation "Normalized" => (localizedReflect covers sortEq cof).comp (localizedInclusion covers sortEq cof)

private noncomputable def graphUnit :
    Transformation ((Graph).comp (Nerve.identity RoofCat)) ((Graph).comp (Normalized)) where
  component model := (Graph).map ((unit covers sortEq).component model)
  natural {a b} arrow := by
    let projectionA := (unit covers sortEq).component a
    let projectionB := (unit covers sortEq).component b
    let reflected := (reflect covers sortEq).map arrow
    change (RoofCat).thenDo ((Graph).map arrow) ((Graph).map projectionB) =
      (RoofCat).thenDo ((Graph).map projectionA) ((localizedReflect covers sortEq cof).map ((Graph).map arrow))
    exact ((Graph).map_comp arrow projectionB).symm.trans
      ((congrArg ((Graph).map) ((unit covers sortEq).natural arrow)).trans
        (((Graph).map_comp projectionA reflected).trans
          (congrArg ((RoofCat).thenDo ((Graph).map projectionA)) (localized_arrow covers sortEq cof arrow).symm)))

/-- Naturality of the projection extends to actual roof classes.
    Its component is the graph of the original strict projection. -/
noncomputable def roofUnit : Transformation (Nerve.identity RoofCat) (Normalized) :=
  RoofLocalization.liftTransformation covers cof (graphUnit covers sortEq cof)

noncomputable def roofUnit_inverse (model : (RoofCat).Obj) :
    Inverse ((roofUnit covers sortEq cof).component model) :=
  RoofLocalization.graph_inverts covers cof ((unit covers sortEq).component model) (unit_certified covers sortEq cof model)

noncomputable def separatedRoofUnit :
    Transformation (Nerve.identity SepRoof) ((localizedInclusion covers sortEq cof).comp (localizedReflect covers sortEq cof)) where
  component a := (roofUnit covers sortEq cof).component a.val
  natural arrow := (roofUnit covers sortEq cof).natural arrow

noncomputable def separatedRoofUnit_inverse (model : (SepRoof).Obj) :
    Inverse ((separatedRoofUnit covers sortEq cof).component model) :=
  let inverse := roofUnit_inverse covers sortEq cof model.val
  ⟨inverse.inv, inverse.forward_inv, inverse.inv_forward⟩

private def inverseTransformation {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    {F G : Functor D E} (eta : Transformation F G) (inverts : ∀ vertex, Inverse (eta.component vertex)) :
    Transformation G F where
  component vertex := (inverts vertex).inv
  natural {a b} arrow := by
    let entry := eta.component a
    let exit := eta.component b
    let fromA := (inverts a).inv
    let fromB := (inverts b).inv
    apply Inverse.cancel_left (inverts a)
    calc
      E.thenDo entry (E.thenDo (G.map arrow) fromB) =
          E.thenDo (E.thenDo entry (G.map arrow)) fromB := (E.assoc _ _ _).symm
      _ = E.thenDo (E.thenDo (F.map arrow) exit) fromB :=
        congrArg (fun anchor => E.thenDo anchor fromB) (eta.natural arrow).symm
      _ = E.thenDo (F.map arrow) (E.thenDo exit fromB) := E.assoc _ _ _
      _ = F.map arrow := (congrArg (E.thenDo (F.map arrow)) (inverts b).forward_inv).trans (E.then_id _)
      _ = E.thenDo (E.thenDo entry fromA) (F.map arrow) :=
        (E.id_then _).symm.trans (congrArg (fun anchor => E.thenDo anchor (F.map arrow)) (inverts a).forward_inv.symm)
      _ = E.thenDo entry (E.thenDo fromA (F.map arrow)) := E.assoc _ _ _

noncomputable def roofCounit : Transformation (Normalized) (Nerve.identity RoofCat) :=
  inverseTransformation (roofUnit covers sortEq cof) (roofUnit_inverse covers sortEq cof)

noncomputable def separatedRoofCounit :
    Transformation ((localizedInclusion covers sortEq cof).comp (localizedReflect covers sortEq cof)) (Nerve.identity SepRoof) :=
  inverseTransformation (separatedRoofUnit covers sortEq cof) (separatedRoofUnit_inverse covers sortEq cof)

/-- The two localized functors are inverse up to natural
    isomorphism, witnessed by these invertible units. -/
noncomputable def roofNerveHomotopy : Nerve.SimplicialHomotopy (Nerve.identity RoofCat) (Normalized) :=
  Nerve.transformationHomotopy (roofUnit covers sortEq cof)

noncomputable def separatedRoofNerveHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity SepRoof) ((localizedInclusion covers sortEq cof).comp (localizedReflect covers sortEq cof)) :=
  Nerve.transformationHomotopy (separatedRoofUnit covers sortEq cof)

end Localization

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.FullModelRowReflection
