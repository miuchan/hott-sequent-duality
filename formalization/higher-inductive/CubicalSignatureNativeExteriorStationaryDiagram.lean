import CubicalSignatureNativeExteriorStationaryRoof
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureNativeExteriorStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentRoofConnector (Marks pairChange)
open SignatureNativeExteriorRoofCompletion (projection name)
open SignatureNativeExteriorStationaryRoof
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow)
open SignatureNativeSmallKanDisplay (encode decode iso)
open SignatureNativeStationaryJointPath (action action_evaluate)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y : Model (attachment arity cell)}

abbrev Roofs (arity : Shape P.paths) (cell : Context.{u})
    {X Y : Model (attachment arity cell)} := Cocycle.category (@Marks K P arity cell) X Y

variable {a b : Vertex arity cell (X := X) (Y := Y)}

/-- A compatible strict change of the entire stationary line over the
    shared exterior roof data. The edge may change the exterior arity. -/
structure Edge (a b : Vertex arity cell (X := X) (Y := Y)) where
  old : P.models.Hom (old a) (old b)
  index : FamilyMap (exterior a) (exterior b) (arity.change old)
  step : FamilyMap (joint a) (joint b) index.value
  lines : ∀ {d} (point : (Product cell (arity.space a.original.apex.old)).At d),
    step.value.apply (a.line.line point) =
      b.line.line ((tensor (Map.identityMap cell) (arity.change old)).apply point)
  ends : (side : Bool) → (Roofs arity cell).Hom (endRoof a side) (endRoof b side)
  end_old : ∀ side, (ends side).value.old = old
  end_reads : ∀ side, (ends side).value.value =
    ((decode (projection arity cell a.done) a.done.small).value.thenMap step.value).thenMap
      (encode (projection arity cell b.done) b.done.small).value

namespace Edge

variable (edge : Edge a b)

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private abbrev raw := action edge.step

private def family : FamilyMap (whole a) (bridge b).apex.project (arity.change edge.old) where
  value := edge.raw.thenMap (encode (whole b) (size b)).value
  over point := (congrArg (exterior b).apply (edge.step.over point.val.1)).trans (edge.index.over ((joint a).apply point.val.1))

private theorem reads : (term a).value.thenMap edge.family.value =
    (tensor (Map.identityMap cell) (arity.change edge.old)).thenMap (swap.thenMap (bridge b).apex.name.value) :=
  congrArg (fun f => f.thenMap (encode (whole b) (size b)).value)
    (SignatureNativeStationaryJointPath.name_natural edge.step (tensor (Map.identityMap cell) (arity.change edge.old))
      ((name arity cell a.done).value) ((name arity cell b.done).value) a.line
      b.line a.starts b.starts (fun point => edge.lines point))

/-- Reify the same action on every point and trajectory in the common roof. -/
def actionArrow : Arrow (bridge a).apex (bridge b).apex :=
  nameArrow arity cell a.original.apex.old (whole a) (size a) (chosenPath a) (term a) edge.old edge.family edge.reads

theorem action_old : edge.actionArrow.old = edge.old := rfl

theorem action_reads : edge.actionArrow.value =
    ((decode (whole a) (size a)).value.thenMap edge.raw).thenMap (encode (whole b) (size b)).value := rfl

theorem endpoint_natural (side : Bool) :
    edge.actionArrow.thenDo (endpoint b side) = (endpoint a side).thenDo (edge.ends side).value := by
  refine Arrow.ext ?_ ?_
  · exact (P.models.then_id _).trans ((edge.end_old side).symm.trans (P.models.id_then _).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    let probe := (decode (whole a) (size a)).value.apply point
    let next := edge.raw.apply probe
    let evalA := (SignatureNativeStationaryJointPath.evaluate (joint a) side).value
    let evalB := (SignatureNativeStationaryJointPath.evaluate (joint b) side).value
    let encodeA := encode (projection arity cell a.done) a.done.small
    let encodeB := encode (projection arity cell b.done) b.done.small
    have left : (edge.actionArrow.thenDo (endpoint b side)).value.apply point = encodeB.value.apply (evalB.apply next) :=
      congrArg (encodeB.value.apply ∘ evalB.apply) ((iso (whole b) (size b)).forward_backward next)
    have right : ((endpoint a side).thenDo (edge.ends side).value).value.apply point =
        encodeB.value.apply (edge.step.value.apply (evalA.apply probe)) :=
      (congrArg (fun f => f.apply ((endpoint a side).value.apply point)) (edge.end_reads side)).trans
        (congrArg (encodeB.value.apply ∘ edge.step.value.apply)
          ((iso (projection arity cell a.done) a.done.small).forward_backward (evalA.apply probe)))
    exact left.trans ((congrArg (fun map => encodeB.value.apply (map.apply probe))
      (action_evaluate edge.step side)).trans right.symm)

/-- The same whole-path action is a strict refinement of the common roofs. -/
def refinement : (Roofs arity cell).Hom (bridge a) (bridge b) where
  value := edge.actionArrow
  left := ((category (attachment arity cell)).assoc edge.actionArrow (endpoint b false) (endRoof b false).left).symm.trans
    ((congrArg (fun arrow => arrow.thenDo (endRoof b false).left) (edge.endpoint_natural false)).trans
      (((category (attachment arity cell)).assoc (endpoint a false) (edge.ends false).value (endRoof b false).left).trans
        (congrArg (endpoint a false).thenDo (edge.ends false).left)))
  right := ((category (attachment arity cell)).assoc edge.actionArrow (endpoint b false) (endRoof b false).right).symm.trans
    ((congrArg (fun arrow => arrow.thenDo (endRoof b false).right) (edge.endpoint_natural false)).trans
      (((category (attachment arity cell)).assoc (endpoint a false) (edge.ends false).value (endRoof b false).right).trans
        (congrArg (endpoint a false).thenDo (edge.ends false).right)))

private abbrev writePhysical (a : Vertex arity cell (X := X) (Y := Y)) :=
  (encode (projection arity cell a.done) a.done.small).value

private abbrev readPhysical (a : Vertex arity cell (X := X) (Y := Y)) :=
  (decode (projection arity cell a.done) a.done.small).value

private theorem step_reads {d : Nat} (point : (a.done.total).At d) :
    (readPhysical b).apply ((edge.ends false).value.value.apply ((writePhysical a).apply point)) =
      edge.step.value.apply point := by
  rw [congrArg (fun f => (readPhysical b).apply (f.apply ((writePhysical a).apply point))) (edge.end_reads false)]
  exact ((iso (projection arity cell b.done) b.done.small).forward_backward
    (edge.step.value.apply ((readPhysical a).apply ((writePhysical a).apply point)))).trans
      (congrArg edge.step.value.apply ((iso (projection arity cell a.done) a.done.small).forward_backward point))

private theorem action_identity_arrow {edge : Edge a a} (same : (edge.ends false).value = Arrow.id (endRoof a false).apex) :
    edge.actionArrow = Arrow.id (bridge a).apex := by
  have extent : edge.step.value = Map.identityMap _ := Map.equal_of_apply_eq fun point => by
    have one := edge.step_reads point
    rw [same] at one
    exact one.symm.trans ((iso (projection arity cell a.done) a.done.small).forward_backward point)
  have rawIdentity : edge.raw = Map.identityMap _ :=
    (SignatureNativeStationaryJointPath.action_value_congr edge.step (other := FamilyMap.identityFamily (joint a)) extent).trans
      (SignatureNativeStationaryJointPath.action_identity (joint a))
  apply Arrow.ext ((edge.end_old false).symm.trans (congrArg Arrow.old same))
  rw [edge.action_reads, rawIdentity]
  exact SignatureNativeSmallKanDisplay.decode_encode (whole a) (size a)

private theorem action_comp_arrow {c : Vertex arity cell (X := X) (Y := Y)}
    (next : Edge b c) (both : Edge a c)
    (same : (both.ends false).value = (edge.ends false).value.thenDo (next.ends false).value) :
    both.actionArrow = edge.actionArrow.thenDo next.actionArrow := by
  have extent : both.step.value = edge.step.value.thenMap next.step.value := Map.equal_of_apply_eq fun point => by
    have middle := congrArg (fun f => f.apply ((writePhysical a).apply point)) (edge.end_reads false)
    have written := middle.trans (congrArg (fun p => (writePhysical b).apply (edge.step.value.apply p))
      ((iso (projection arity cell a.done) a.done.small).forward_backward point))
    have one := both.step_reads point
    rw [same] at one
    exact one.symm.trans ((congrArg (fun p => (readPhysical c).apply ((next.ends false).value.value.apply p)) written).trans
      (next.step_reads (edge.step.value.apply point)))
  have rawComp : both.raw = edge.raw.thenMap next.raw :=
    (SignatureNativeStationaryJointPath.action_value_congr both.step (other := edge.step.thenFamily next.step) extent).trans
      (SignatureNativeStationaryJointPath.action_compose edge.step next.step)
  apply Arrow.ext ((both.end_old false).symm.trans ((congrArg Arrow.old same).trans
    ((congrArg (fun f => P.models.thenDo f (next.ends false).value.old) (edge.end_old false)).trans
      (congrArg (P.models.thenDo edge.old) (next.end_old false)))))
  rw [both.action_reads, rawComp]
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (fun p => (encode (whole c) (size c)).value.apply (next.raw.apply p))
      ((iso (whole b) (size b)).forward_backward (edge.raw.apply ((decode (whole a) (size a)).value.apply point)))).symm

theorem refinement_comp {c : Vertex arity cell (X := X) (Y := Y)} (next : Edge b c) (both : Edge a c)
    (same : (both.ends false).value = (edge.ends false).value.thenDo (next.ends false).value) :
    both.refinement = (Roofs arity cell).thenDo edge.refinement next.refinement :=
  Cocycle.Refinement.ext (@Marks K P arity cell) (edge.action_comp_arrow next both same)

end Edge

section Completion

open SignatureNativeExteriorRoofCompletion (Move profileFamily)

variable (original : (Roofs arity cell).Hom a.original b.original)
  (change : Move arity cell a.done b.done original)

abbrev fromCompletionStep := profileFamily arity cell a.done b.done original change

variable (wholeLine : ∀ {d} (point : (Product cell (arity.space a.original.apex.old)).At d),
  change.value.apply (a.line.line point) =
    b.line.line ((tensor (Map.identityMap cell) (arity.change original.value.old)).apply point))

private def completionFamily (side : Bool) : FamilyMap (projection arity cell a.done) (endModel b side).project
    (arity.change original.value.old) :=
  (SignatureComposedKanPreservation.map (pairChange arity cell a.original b.original original)
    (fromCompletionStep original change)).thenFamily (encode (projection arity cell b.done) b.done.small)

private def swapEnd {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

include wholeLine in
private theorem completion_reads (side : Bool) :
    (endName a side).value.thenMap (completionFamily original change side).value =
      (tensor (Map.identityMap cell) (arity.change original.value.old)).thenMap (swapEnd.thenMap (endModel b side).name.value) :=
  congrArg (fun f => f.thenMap (encode (projection arity cell b.done) b.done.small).value)
    (SignatureNativeStationaryJointPath.named_endpoint_natural (fromCompletionStep original change)
      (tensor (Map.identityMap cell) (arity.change original.value.old)) (name arity cell a.done).value (name arity cell b.done).value
      a.line b.line (fun point => wholeLine point) side)

private def completionArrow (side : Bool) : Arrow (endModel a side) (endModel b side) :=
  nameArrow arity cell a.original.apex.old (projection arity cell a.done) a.done.small
    (SignatureNativeExteriorRoofCompletion.chosen arity cell a.done) (endName a side) original.value.old
    (completionFamily original change side) (completion_reads original change wholeLine side)

private def completionEnd (side : Bool) : (Roofs arity cell).Hom (endRoof a side) (endRoof b side) :=
  ⟨completionArrow original change wholeLine side,
    Arrow.ext (congrArg (fun f : Arrow a.original.apex X => f.old) original.left)
      (congrArg (fun f : Arrow (SignatureNativeExteriorRoofCompletion.model arity cell a.done) X => f.value)
      (SignatureNativeExteriorRoofCompletion.arrow_left arity cell a.done b.done original change)),
    Arrow.ext (congrArg (fun f : Arrow a.original.apex Y => f.old) original.right)
      (congrArg (fun f : Arrow (SignatureNativeExteriorRoofCompletion.model arity cell a.done) Y => f.value)
      (SignatureNativeExteriorRoofCompletion.arrow_right arity cell a.done b.done original change))⟩

/-- Reuse the actual relative completion arrow to read both endpoint names.
    A single equality on complete named lines suffices for the common path arrow. -/
def fromCompletion : Edge a b :=
  ⟨original.value.old, pairChange arity cell a.original b.original original, fromCompletionStep original change,
    fun point => wholeLine point, completionEnd original change wholeLine, fun _ => rfl, fun _ => rfl⟩

theorem fromCompletion_end_read (side : Bool) : ((fromCompletion original change wholeLine).ends side).value.value =
    (SignatureNativeExteriorRoofCompletion.arrow arity cell a.done b.done original change).value := rfl

end Completion

variable {J : SortCategory.{v,w}}

/-- A strict finite or infinite diagram of stationary name changes.
    The only functor laws needed are the original laws of its two endpoint diagrams. -/
structure Diagram (J : SortCategory.{v,w}) where
  vertex : J.Obj → Vertex arity cell (X := X) (Y := Y)
  edge : ∀ {i j}, J.Hom i j → Edge (vertex i) (vertex j)
  id_eq : ∀ i side, ((edge (J.id i)).ends side).value = Arrow.id (endRoof (vertex i) side).apex
  comp_eq : ∀ {i j k} (first : J.Hom i j) (next : J.Hom j k) side,
    ((edge (J.thenDo first next)).ends side).value = ((edge first).ends side).value.thenDo ((edge next).ends side).value

namespace Diagram

variable (D : Diagram (X := X) (Y := Y) (arity := arity) (cell := cell) J)

def ends (side : Bool) : Functor J (Roofs arity cell (X := X) (Y := Y)) where
  obj i := endRoof (D.vertex i) side
  map e := (D.edge e).ends side
  map_id i := Cocycle.Refinement.ext (@Marks K P arity cell) (D.id_eq i side)
  map_comp first next := Cocycle.Refinement.ext (@Marks K P arity cell) (D.comp_eq first next side)

def bridges : Functor J (Roofs arity cell (X := X) (Y := Y)) where
  obj i := bridge (D.vertex i)
  map e := (D.edge e).refinement
  map_id i := Cocycle.Refinement.ext (@Marks K P arity cell) (Edge.action_identity_arrow (D.id_eq i false))
  map_comp first next := Cocycle.Refinement.ext (@Marks K P arity cell)
    ((D.edge first).action_comp_arrow (D.edge next) (D.edge (J.thenDo first next)) (D.comp_eq first next false))

/-- Literal endpoint evaluations give strict natural marked refinements. -/
def comparison (side : Bool) : Transformation D.bridges (D.ends side) where
  component i := evaluation (D.vertex i) side
  natural {i j} e := by
    apply Cocycle.Refinement.ext (@Marks K P arity cell)
    change (D.edge e).actionArrow.thenDo (evaluation (D.vertex j) side).value =
      (evaluation (D.vertex i) side).value.thenDo ((D.edge e).ends side).value
    exact (D.edge e).endpoint_natural side

theorem component_marked (side : Bool) (i : J.Obj) :
    Marked (attachment arity cell) ((D.comparison side).component i).value := by
  change Marked (attachment arity cell) (evaluation (D.vertex i) side).value
  exact evaluation_marked (D.vertex i) side

/-- The two endpoint diagrams are homotopic on their full refinement nerves. -/
theorem homotopy : SimplicialZigzag (D.ends false) (D.ends true) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (D.comparison false))))
    (.step (Nerve.transformationHomotopy (D.comparison true)))

end Diagram

end
end NatCubical.Glue.Sections.SignatureNativeExteriorStationaryDiagram
