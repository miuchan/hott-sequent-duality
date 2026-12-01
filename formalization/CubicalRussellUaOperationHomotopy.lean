import CubicalEquivalenceOperationHomotopy
import CubicalRussellUaTransport

namespace NatCubical.Glue.Sections.Russell.UATransport

open BoundSides (CubeSub)

universe u

variable {d : Nat} (A B : RussellCode.{u} d)
variable (forward : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))
variable (equivalence : Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original))

/-- The checked cubical lines of ua transport, with their relative map
    naturality retained at each generalized source cube. -/
def relativeTransportHomotopy :
    RelativeMapHomotopy A.family.projection B.family.projection where
  line := homotopy A B forward equivalence
  lineAt := homotopy_at A B forward equivalence
  natural := homotopy_natural A B forward equivalence

theorem relativeTransportHomotopy_end (side : Bool) :
    (relativeTransportHomotopy A B forward equivalence).atEnd side =
      if side then transported A B forward equivalence else forward := by
  apply FamilyMap.equal_of_value_eq
  intro e member
  have sides := homotopy_end A B forward equivalence member side
  cases side
  · exact sides
  · exact sides

/-- Identify the two marked boundary operations as the originally
    supplied extension and the actual transport-derived extension. -/
def markedExtension (side : Bool) :
    Data.FibreExtension (data := (relativeTransportHomotopy A B forward equivalence).fibreData side)
      (cof := Cofibrations.original) := by
  have endpoints := relativeTransportHomotopy_end A B forward equivalence side
  change Data.FibreExtension
    (data := Data.fullFibreData ((relativeTransportHomotopy A B forward equivalence).atEnd side)) (cof := Cofibrations.original)
  rw [endpoints]
  cases side
  · exact equivalence
  · exact (pathToEquivalence A B (actualPath A B forward equivalence)).fibreExtension

/-- Interpolate the actual relative equivalence operations from f to
    pathToEquivalence(ua f) over the whole parameter interval. -/
noncomputable def operationHomotopy :
    Data.FibreExtension (data := (relativeTransportHomotopy A B forward equivalence).intervalData)
      (cof := Cofibrations.original) :=
  (relativeTransportHomotopy A B forward equivalence).interpolateExtension
    (markedExtension A B forward equivalence false) (markedExtension A B forward equivalence true) B.kan

theorem operationHomotopy_onEndpoint (side : Bool) :
    ((relativeTransportHomotopy A B forward equivalence).intervalComparison side).PreservesFibreExtension
      (markedExtension A B forward equivalence side) (operationHomotopy A B forward equivalence) := by
  cases side
  · exact (relativeTransportHomotopy A B forward equivalence).interpolateExtension_preserves
      (markedExtension A B forward equivalence false) (markedExtension A B forward equivalence true) B.kan false
  · exact (relativeTransportHomotopy A B forward equivalence).interpolateExtension_preserves
      (markedExtension A B forward equivalence false) (markedExtension A B forward equivalence true) B.kan true

end NatCubical.Glue.Sections.Russell.UATransport
