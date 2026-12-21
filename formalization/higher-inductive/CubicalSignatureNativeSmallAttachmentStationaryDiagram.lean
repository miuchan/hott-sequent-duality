import CubicalSignatureNativeStationaryJointPathCoherence
import CubicalSignatureNativeSmallAttachmentStationaryCommonRoof
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Marks paired physical geometricName normalProject normalKan)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentPhysicalMotion (startTerm)
open SignatureNativeSmallAttachmentMovingRoofs (roof)
open SignatureNativeSmallAttachmentStationaryCommonRoof (common endpoint endpoint_marked toUpper)
open SignatureNativeJointMappingPathFactorization (pairIndex pairKan)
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

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

abbrev Roofs := Cocycle.category (@Marks K P arity cell) X Y

structure Vertex where
  original : Roof arity cell (X := X) (Y := Y)
  motion : ReifiedMotion arity cell original

variable {arity cell}

namespace Vertex

variable (vertex : Vertex arity cell (X := X) (Y := Y))

abbrev old := vertex.original.apex.old
abbrev joint := paired arity cell vertex.original
abbrev index := pairIndex (leftBase := arity.change vertex.original.left.old)
  (rightBase := arity.change vertex.original.right.old) (leftOver := X.project) (rightOver := Y.project)
abbrev whole := SignatureNativeStationaryJointPath.project vertex.joint vertex.index
abbrev size := SignatureNativeStationaryJointPath.small vertex.joint vertex.motion.small
abbrev kan := SignatureNativeStationaryJointPath.kan vertex.joint vertex.index (normalKan arity cell vertex.original)
  (pairKan X.family.kan Y.family.kan)
abbrev rawName := SignatureNativeStationaryJointPath.name vertex.joint (geometricName arity cell vertex.original)
  vertex.motion.physicalLine vertex.motion.physicalStarts

private def term : FamilyMap (snd cell (arity.space vertex.old)) vertex.whole (Map.identityMap _) where
  value := vertex.rawName
  over point := (startTerm arity cell vertex.original).over point

abbrev endRoof (side : Bool) := roof vertex.motion.left vertex.motion.right vertex.motion.mark side

abbrev bridge := common arity cell vertex.motion

abbrev atEnd (side : Bool) : Arrow vertex.bridge.apex (vertex.endRoof side).apex :=
  endpoint arity cell vertex.motion side

theorem atEnd_marked (side : Bool) : Marked (attachment arity cell) (vertex.atEnd side) :=
  endpoint_marked arity cell vertex.motion side

def atEndRefinement (side : Bool) : (Roofs arity cell).Hom vertex.bridge (vertex.endRoof side) :=
  match side with
  | false => ⟨vertex.atEnd false, rfl, rfl⟩
  | true => toUpper arity cell vertex.motion

theorem atEndRefinement_value (side : Bool) : (vertex.atEndRefinement side).value = vertex.atEnd side := by
  cases side <;> rfl

end Vertex

variable {a b : Vertex arity cell (X := X) (Y := Y)}

/-- A compatible strict change of the entire stationary line over the
    shared exterior roof data. The edge may change the exterior arity. -/
structure Edge (a b : Vertex arity cell (X := X) (Y := Y)) where
  old : P.models.Hom a.old b.old
  index : FamilyMap a.index b.index (arity.change old)
  step : FamilyMap a.joint b.joint index.value
  lines : ∀ {d} (point : (Product cell (arity.space a.old)).At d),
    step.value.apply (a.motion.physicalLine.line point) =
      b.motion.physicalLine.line ((tensor (Map.identityMap cell) (arity.change old)).apply point)
  ends : (side : Bool) → (Roofs arity cell).Hom (a.endRoof side) (b.endRoof side)
  end_old : ∀ side, (ends side).value.old = old
  end_reads : ∀ side, (ends side).value.value =
    ((decode (normalProject arity cell a.original) a.motion.small).value.thenMap step.value).thenMap
      (encode (normalProject arity cell b.original) b.motion.small).value

namespace Edge

variable (edge : Edge a b)

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private abbrev raw := action edge.step

private def family : FamilyMap a.whole b.bridge.apex.project (arity.change edge.old) where
  value := edge.raw.thenMap (encode b.whole b.size).value
  over point := (congrArg b.index.apply (edge.step.over point.val.1)).trans (edge.index.over (a.joint.apply point.val.1))

private theorem reads : a.term.value.thenMap edge.family.value =
    (tensor (Map.identityMap cell) (arity.change edge.old)).thenMap (swap.thenMap b.bridge.apex.name.value) :=
  congrArg (fun f => f.thenMap (encode b.whole b.size).value)
    (SignatureNativeStationaryJointPath.name_natural edge.step (tensor (Map.identityMap cell) (arity.change edge.old))
      (geometricName arity cell a.original) (geometricName arity cell b.original) a.motion.physicalLine
      b.motion.physicalLine a.motion.physicalStarts b.motion.physicalStarts (fun point => edge.lines point))

/-- Reify the same action on every point and trajectory in the common roof. -/
def actionArrow : Arrow a.bridge.apex b.bridge.apex :=
  nameArrow arity cell a.old a.whole a.size a.kan a.term edge.old edge.family edge.reads

theorem action_old : edge.actionArrow.old = edge.old := rfl

theorem action_reads : edge.actionArrow.value =
    ((decode a.whole a.size).value.thenMap edge.raw).thenMap (encode b.whole b.size).value := rfl

theorem endpoint_natural (side : Bool) :
    edge.actionArrow.thenDo (b.atEnd side) = (a.atEnd side).thenDo (edge.ends side).value := by
  refine Arrow.ext ?_ ?_
  · exact (P.models.then_id _).trans ((edge.end_old side).symm.trans (P.models.id_then _).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    let probe := (decode a.whole a.size).value.apply point
    let next := edge.raw.apply probe
    let evalA := (SignatureNativeStationaryJointPath.evaluate a.joint side).value
    let evalB := (SignatureNativeStationaryJointPath.evaluate b.joint side).value
    let encodeA := encode (normalProject arity cell a.original) a.motion.small
    let encodeB := encode (normalProject arity cell b.original) b.motion.small
    have left : (edge.actionArrow.thenDo (b.atEnd side)).value.apply point = encodeB.value.apply (evalB.apply next) :=
      congrArg (encodeB.value.apply ∘ evalB.apply) ((iso b.whole b.size).forward_backward next)
    have right : ((a.atEnd side).thenDo (edge.ends side).value).value.apply point =
        encodeB.value.apply (edge.step.value.apply (evalA.apply probe)) :=
      (congrArg (fun f => f.apply ((a.atEnd side).value.apply point)) (edge.end_reads side)).trans
        (congrArg (encodeB.value.apply ∘ edge.step.value.apply)
          ((iso (normalProject arity cell a.original) a.motion.small).forward_backward (evalA.apply probe)))
    exact left.trans ((congrArg (fun map => encodeB.value.apply (map.apply probe))
      (action_evaluate edge.step side)).trans right.symm)

/-- The same whole-path action is a strict refinement of the common roofs. -/
def refinement : (Roofs arity cell).Hom a.bridge b.bridge where
  value := edge.actionArrow
  left := ((category (attachment arity cell)).assoc edge.actionArrow (b.atEnd false) (b.endRoof false).left).symm.trans
    ((congrArg (fun arrow => arrow.thenDo (b.endRoof false).left) (edge.endpoint_natural false)).trans
      (((category (attachment arity cell)).assoc (a.atEnd false) (edge.ends false).value (b.endRoof false).left).trans
        (congrArg (a.atEnd false).thenDo (edge.ends false).left)))
  right := ((category (attachment arity cell)).assoc edge.actionArrow (b.atEnd false) (b.endRoof false).right).symm.trans
    ((congrArg (fun arrow => arrow.thenDo (b.endRoof false).right) (edge.endpoint_natural false)).trans
      (((category (attachment arity cell)).assoc (a.atEnd false) (edge.ends false).value (b.endRoof false).right).trans
        (congrArg (a.atEnd false).thenDo (edge.ends false).right)))

private abbrev writePhysical (a : Vertex arity cell (X := X) (Y := Y)) :=
  (encode (normalProject arity cell a.original) a.motion.small).value

private abbrev readPhysical (a : Vertex arity cell (X := X) (Y := Y)) :=
  (decode (normalProject arity cell a.original) a.motion.small).value

private theorem step_reads {d : Nat} (point : (physical arity cell a.original).At d) :
    (readPhysical b).apply ((edge.ends false).value.value.apply ((writePhysical a).apply point)) =
      edge.step.value.apply point := by
  rw [congrArg (fun f => (readPhysical b).apply (f.apply ((writePhysical a).apply point))) (edge.end_reads false)]
  exact ((iso (normalProject arity cell b.original) b.motion.small).forward_backward
    (edge.step.value.apply ((readPhysical a).apply ((writePhysical a).apply point)))).trans
      (congrArg edge.step.value.apply ((iso (normalProject arity cell a.original) a.motion.small).forward_backward point))

private theorem action_identity_arrow {edge : Edge a a} (same : (edge.ends false).value = Arrow.id (a.endRoof false).apex) :
    edge.actionArrow = Arrow.id a.bridge.apex := by
  have extent : edge.step.value = Map.identityMap _ := Map.equal_of_apply_eq fun point => by
    have one := edge.step_reads point
    rw [same] at one
    exact one.symm.trans ((iso (normalProject arity cell a.original) a.motion.small).forward_backward point)
  have rawIdentity : edge.raw = Map.identityMap _ :=
    (SignatureNativeStationaryJointPath.action_value_congr edge.step (other := FamilyMap.identityFamily a.joint) extent).trans
      (SignatureNativeStationaryJointPath.action_identity a.joint)
  apply Arrow.ext ((edge.end_old false).symm.trans (congrArg Arrow.old same))
  rw [edge.action_reads, rawIdentity]
  exact SignatureNativeSmallKanDisplay.decode_encode a.whole a.size

private theorem action_comp_arrow {c : Vertex arity cell (X := X) (Y := Y)}
    (next : Edge b c) (both : Edge a c)
    (same : (both.ends false).value = (edge.ends false).value.thenDo (next.ends false).value) :
    both.actionArrow = edge.actionArrow.thenDo next.actionArrow := by
  have extent : both.step.value = edge.step.value.thenMap next.step.value := Map.equal_of_apply_eq fun point => by
    have middle := congrArg (fun f => f.apply ((writePhysical a).apply point)) (edge.end_reads false)
    have written := middle.trans (congrArg (fun p => (writePhysical b).apply (edge.step.value.apply p))
      ((iso (normalProject arity cell a.original) a.motion.small).forward_backward point))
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
    (congrArg (fun p => (encode c.whole c.size).value.apply (next.raw.apply p))
      ((iso b.whole b.size).forward_backward (edge.raw.apply ((decode a.whole a.size).value.apply point)))).symm

end Edge

variable {J : SortCategory.{v,w}}

/-- A strict finite or infinite diagram of stationary name changes.
    The only functor laws needed are the original laws of its two endpoint diagrams. -/
structure Diagram (J : SortCategory.{v,w}) where
  vertex : J.Obj → Vertex arity cell (X := X) (Y := Y)
  edge : ∀ {i j}, J.Hom i j → Edge (vertex i) (vertex j)
  id_eq : ∀ i side, ((edge (J.id i)).ends side).value = Arrow.id ((vertex i).endRoof side).apex
  comp_eq : ∀ {i j k} (first : J.Hom i j) (next : J.Hom j k) side,
    ((edge (J.thenDo first next)).ends side).value = ((edge first).ends side).value.thenDo ((edge next).ends side).value

namespace Diagram

variable (D : Diagram (X := X) (Y := Y) (arity := arity) (cell := cell) J)

def ends (side : Bool) : Functor J (Roofs arity cell (X := X) (Y := Y)) where
  obj i := (D.vertex i).endRoof side
  map e := (D.edge e).ends side
  map_id i := Cocycle.Refinement.ext (@Marks K P arity cell) (D.id_eq i side)
  map_comp first next := Cocycle.Refinement.ext (@Marks K P arity cell) (D.comp_eq first next side)

def bridges : Functor J (Roofs arity cell (X := X) (Y := Y)) where
  obj i := (D.vertex i).bridge
  map e := (D.edge e).refinement
  map_id i := Cocycle.Refinement.ext (@Marks K P arity cell) (Edge.action_identity_arrow (D.id_eq i false))
  map_comp first next := Cocycle.Refinement.ext (@Marks K P arity cell)
    ((D.edge first).action_comp_arrow (D.edge next) (D.edge (J.thenDo first next)) (D.comp_eq first next false))

/-- Literal endpoint evaluations give strict natural marked refinements. -/
def comparison (side : Bool) : Transformation D.bridges (D.ends side) where
  component i := (D.vertex i).atEndRefinement side
  natural {i j} e := by
    apply Cocycle.Refinement.ext (@Marks K P arity cell)
    change (D.edge e).actionArrow.thenDo ((D.vertex j).atEndRefinement side).value =
      ((D.vertex i).atEndRefinement side).value.thenDo ((D.edge e).ends side).value
    rw [(D.vertex j).atEndRefinement_value, (D.vertex i).atEndRefinement_value]
    exact (D.edge e).endpoint_natural side

theorem component_marked (side : Bool) (i : J.Obj) :
    Marked (attachment arity cell) ((D.comparison side).component i).value := by
  change Marked (attachment arity cell) ((D.vertex i).atEndRefinement side).value
  rw [(D.vertex i).atEndRefinement_value]
  exact (D.vertex i).atEnd_marked side

/-- The two endpoint diagrams are homotopic on their full refinement nerves. -/
theorem homotopy : SimplicialZigzag (D.ends false) (D.ends true) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (D.comparison false))))
    (.step (Nerve.transformationHomotopy (D.comparison true)))

end Diagram

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryDiagram
