import CubicalSignatureNativeRelativeStationaryMaps
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeRelativeStationaryMaps (Vertex Edge Motion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (input : BrownDiagramMatching.Shape (category arity cell X Y))

/-- A relative stationary motion on the whole original inverse shape.
    The two strict composition equations are read on the actual raw
    prefix, before reifying any paths or endpoint displays. -/
structure MotionData where
  vertex : input.Node → Vertex arity cell (X := X) (Y := Y)
  move : ∀ {i j : input.Node}, input.Edge i j → Motion (vertex i) (vertex j)
  old_comp : ∀ {i j k} (first : input.Edge i j) (next : input.Edge j k),
    (move (input.compose first next)).original.value.old = P.models.thenDo (move first).original.value.old (move next).original.value.old
  raw_comp : ∀ {i j k} (first : input.Edge i j) (next : input.Edge j k),
    (move (input.compose first next)).raw.value = (move first).raw.value.thenMap (move next).raw.value

namespace MotionData

variable {arity cell input} (D : MotionData arity cell input)

def endpoints (side : Bool) : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := input.Node
  sort i := (D.vertex i).ends side
  rank := input.rank
  Edge := input.Edge
  arrow edge := (D.move edge).endpoints side
  compose := input.compose
  arrow_compose first next := (D.move first).endpoints_comp (D.move next) (D.move (input.compose first next))
    (D.old_comp first next) (D.raw_comp first next) side
  descends := input.descends

def common : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := input.Node
  sort i := (D.vertex i).common
  rank := input.rank
  Edge := input.Edge
  arrow edge := (D.move edge).commonMap
  compose := input.compose
  arrow_compose first next := (D.move first).common_comp (D.move next) (D.move (input.compose first next))
    (D.old_comp first next) (D.raw_comp first next)
  descends := input.descends

abbrev evaluation (side : Bool) (i : input.Node) := (D.vertex i).evaluation side

theorem evaluation_natural {i j : input.Node} (edge : input.Edge i j) (side : Bool) :
    (category arity cell X Y).thenDo ((common D).arrow edge) (evaluation D side j) =
      (category arity cell X Y).thenDo (evaluation D side i) ((endpoints D side).arrow edge) :=
  Cocycle.Refinement.ext (@Marks K P arity cell) ((D.move edge).evaluation_natural side)

theorem evaluation_marked (side : Bool) (i : input.Node) :
    Marked (attachment arity cell) (evaluation D side i).value :=
  (D.vertex i).evaluation_marked side

theorem evaluation_preserves (side : Bool) (i : input.Node) :
    (evaluation D side i).value.display.value.Preserves ((common D).sort i).apex.family.kan
      ((endpoints D side).sort i).apex.family.kan := (D.vertex i).evaluation_preserves side

end MotionData

/-- A relative stationary motion whose refinements preserve every chosen operation.
    The two strict composition equations are read on the actual raw
    prefix, before reifying any paths or endpoint displays. -/
structure Data where
  vertex : input.Node → Vertex arity cell (X := X) (Y := Y)
  move : ∀ {i j : input.Node}, input.Edge i j → Edge (vertex i) (vertex j)
  old_comp : ∀ {i j k} (first : input.Edge i j) (next : input.Edge j k),
    (move (input.compose first next)).original.value.old = P.models.thenDo (move first).original.value.old (move next).original.value.old
  raw_comp : ∀ {i j k} (first : input.Edge i j) (next : input.Edge j k),
    (move (input.compose first next)).raw.value = (move first).raw.value.thenMap (move next).raw.value

variable {arity cell input} (D : Data arity cell input)

def Data.motion : MotionData arity cell input where
  vertex := D.vertex
  move edge := (D.move edge).motion
  old_comp := D.old_comp
  raw_comp := D.raw_comp

def endpoints (side : Bool) : BrownDiagramMatching.Shape (category arity cell X Y) :=
  MotionData.endpoints D.motion side

def common : BrownDiagramMatching.Shape (category arity cell X Y) :=
  MotionData.common D.motion

abbrev evaluation (side : Bool) (i : input.Node) := (D.vertex i).evaluation side

theorem evaluation_natural {i j : input.Node} (edge : input.Edge i j) (side : Bool) :
    (category arity cell X Y).thenDo ((common D).arrow edge) (evaluation D side j) =
      (category arity cell X Y).thenDo (evaluation D side i) ((endpoints D side).arrow edge) :=
  MotionData.evaluation_natural D.motion edge side

theorem evaluation_marked (side : Bool) (i : input.Node) :
    Marked (attachment arity cell) (evaluation D side i).value :=
  MotionData.evaluation_marked D.motion side i

theorem evaluation_preserves (side : Bool) (i : input.Node) :
    (evaluation D side i).value.display.value.Preserves ((common D).sort i).apex.family.kan
      ((endpoints D side).sort i).apex.family.kan :=
  MotionData.evaluation_preserves D.motion side i

theorem common_preserves {i j : input.Node} (edge : input.Edge i j) :
    ((common D).arrow edge).value.display.value.Preserves ((common D).sort i).apex.family.kan ((common D).sort j).apex.family.kan :=
  (D.move edge).arrow_preserves

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryDiagram
