import CubicalSignatureNativeRoofExteriorProfiles
import CubicalSignatureNativeJointPairKanPreservation
import CubicalSignatureNativeReedyBoundaryCompletion
import CubicalSignatureNativeReedyProfiledKan

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofBoundaryKan

open PrincipalMatching (Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (pairChange)
open SignatureNativeRoofExteriorProfiles (category profiles carriers requests index)
open SignatureNativeReedyBoundaryCompletion (originalPrefix)
open SignatureNativeRelativeReedyReplacement (freeRelative)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

/-- The apex arities of the roofs form a strict diagram, independently
    of their names and their chosen display operations. -/
def inputs : Diagram.{u+1,u+1,u+1} (category arity cell X Y) where
  carrier roof := arity.space roof.apex.old
  arrow edge := arity.change edge.value.old
  identity {roof _} point := congrArg (fun map => map.apply point) (arity.change_id roof.apex.old)
  compose first next point := congrArg (fun map => map.apply point) (arity.change_comp first.value.old next.value.old).symm

def indices : DiagramMap (profiles arity cell X Y) (@inputs K P arity cell X Y) where
  component roof := index arity cell (X := X) (Y := Y) roof
  commutes edge point := ((pairChange arity cell _ _ edge).over point).symm

variable (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (cut : Nat)

abbrev start := originalPrefix (shape := shape) (base := requests arity cell X Y) cut

abbrev complete (extra : Nat) :=
  SignatureNativeReedyBoundaryCompletion.build freeRelative (start arity cell shape cut) extra

private abbrev profileKan (i : shape.Node) := SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort i)

variable (left : ∀ i, shape.rank i < cut →
  (shape.sort i).left.display.value.Preserves (shape.sort i).apex.family.kan X.family.kan)
  (right : ∀ i, shape.rank i < cut →
    (shape.sort i).right.display.value.Preserves (shape.sort i).apex.family.kan Y.family.kan)
  (edgeKan : ∀ {i j : shape.Node} (edge : shape.Edge i j), shape.rank i < cut →
    (shape.arrow edge).value.display.value.Preserves (shape.sort i).apex.family.kan (shape.sort j).apex.family.kan)

/-- Original boundary operations and both exterior projections determine
    the starting table without requiring a Kan map into the paired profile. -/
def originalOperations := SignatureNativeReedyProfiledKan.boundary (indices arity cell)
  (start arity cell shape cut) (profileKan arity cell shape)
  (fun i _ _ => (shape.sort i).apex.family.kan)
  (fun i hit _ => SignatureNativeJointPairKanPreservation.preserves
    (shape.sort i).left.display.value (shape.sort i).right.display.value (shape.sort i).apex.family.kan
    X.family.kan Y.family.kan (left i hit) (right i hit))
  (fun edge hit _ _ _ => edgeKan edge hit)

variable (extra : Nat)

private def placedBoundary : SignatureNativeReedyProfiledStep.Table (indices arity cell)
    (complete arity cell shape cut extra) (profileKan arity cell shape) cut :=
  let eq := SignatureNativeReedyBoundaryCompletion.keeps_boundary freeRelative (start arity cell shape cut) extra
  SignatureNativeReedyProfiledKan.embedBoundary (indices arity cell)
    (complete arity cell shape cut extra) (profileKan arity cell shape) (Nat.le_add_right cut extra)
    (eq.symm ▸ originalOperations arity cell shape cut left right (@edgeKan))

/-- Equip the actual completed diagram with compatible Kan operations
    over its original arities, retaining the prescribed boundary data. -/
def operations := SignatureNativeReedyProfiledKan.build (indices arity cell)
  (complete arity cell shape cut extra) (profileKan arity cell shape)
  (fun edge => SignatureNativeRoofExteriorProfiles.move_preserves arity cell (shape.arrow edge))
  (SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (start arity cell shape cut) extra)
  (placedBoundary arity cell shape cut left right (@edgeKan) extra) extra

abbrev chosen (i : shape.Node) (here : shape.rank i < cut+extra) :=
  ((operations arity cell shape cut left right (@edgeKan) extra).row i here here).filling.toKan

/-- Every actual completed refinement preserves the resulting input
    Kan operations, including those whose targets are kept boundary roofs. -/
theorem preserves {i j : shape.Node} (edge : shape.Edge i j)
    (here : shape.rank i < cut+extra) (next : shape.rank j < cut+extra) :
    (SignatureNativeCoherentReedyKan.edgeFamily
      (SignatureNativeReedyProfiledFilling.inputDiagram (indices arity cell) (complete arity cell shape cut extra))
      edge here next).Preserves (chosen arity cell shape cut left right (@edgeKan) extra i here)
      (chosen arity cell shape cut left right (@edgeKan) extra j next) :=
  SignatureNativeReedyProfiledKan.preserves (indices arity cell) (complete arity cell shape cut extra)
    (profileKan arity cell shape) (operations arity cell shape cut left right (@edgeKan) extra) edge here next here next

/-- Each chosen operation projects to the paired operation of the two
    actual exterior endpoints. -/
theorem projects (i : shape.Node) (here : shape.rank i < cut+extra) :
    (SignatureNativeReedyProfiledFilling.forget (indices arity cell) (complete arity cell shape cut extra) here).Preserves
      (chosen arity cell shape cut left right (@edgeKan) extra i here) (profileKan arity cell shape i) :=
  SignatureNativeReedyProfiledKan.projects (indices arity cell) (complete arity cell shape cut extra)
    (profileKan arity cell shape) (operations arity cell shape cut left right (@edgeKan) extra) i here here

/-- The operation at each original boundary vertex is literally the
    original displayed Kan operation, under its unchanged carrier chart. -/
theorem keeps_chosen (i : shape.Node) (hit : shape.rank i < cut) (here : shape.rank i < cut+extra) :
    HEq (chosen arity cell shape cut left right (@edgeKan) extra i here) (shape.sort i).apex.family.kan := by
  have kept := SignatureNativeReedyProfiledKan.boundary_fixed (indices arity cell)
    (complete arity cell shape cut extra) (profileKan arity cell shape)
    (fun edge => SignatureNativeRoofExteriorProfiles.move_preserves arity cell (shape.arrow edge))
    (SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative (start arity cell shape cut) extra)
    (placedBoundary arity cell shape cut left right (@edgeKan) extra) extra i hit here
  let eq := SignatureNativeReedyBoundaryCompletion.keeps_boundary freeRelative (start arity cell shape cut) extra
  have placed := SignatureNativeReedyProfiledKan.embedBoundary_compose (indices arity cell)
    (complete arity cell shape cut extra) (profileKan arity cell shape) (Nat.le_add_right cut extra) eq
    (originalOperations arity cell shape cut left right (@edgeKan)) i hit here
  have original := SignatureNativeReedyProfiledFilling.fromKan_exact (indices arity cell)
    (start arity cell shape cut) (profileKan arity cell shape) hit (shape.sort i).apex.family.kan
    (SignatureNativeJointPairKanPreservation.preserves
      (shape.sort i).left.display.value (shape.sort i).right.display.value (shape.sort i).apex.family.kan
      X.family.kan Y.family.kan (left i hit) (right i hit))
  exact (heq_of_eq (congrArg (fun choice => choice.filling.toKan) kept)).trans (placed.trans (heq_of_eq original))

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofBoundaryKan
