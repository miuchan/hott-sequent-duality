import CubicalSignatureNativeExteriorStationaryDiagram
import CubicalSignatureNativeReedyRoofCompletion

namespace NatCubical.Glue.Sections.SignatureNativeReedyStationaryDiagram

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeExteriorRoofCompletion (name)
open SignatureNativeExteriorStationaryRoof (Vertex endRoof bridge evaluation)
open SignatureNativeExteriorStationaryDiagram (Roofs fromCompletion)
open SignatureNativeReedyRoofCompletion (replacement rawMove)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (diagram : BrownDiagramMatching.Shape (Roofs arity cell (X := X) (Y := Y)))
  (rank : Nat) (bounded : ∀ i, diagram.rank i < rank)
  (smallArity : ∀ old, Small.{u} (arity.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, diagram.Edge i j))

private abbrev done (i : diagram.Node) := replacement arity cell diagram rank bounded smallArity smallSlots i

/-- Only the initial-to-selected whole lines and their naturality are new
    data. Each raw apex and refinement is the actual coherent Reedy completion. -/
structure Lines where
  line : ∀ i, RelativeMapHomotopy ((name arity cell (done arity cell diagram rank bounded smallArity smallSlots i)).value.thenMap
    (done arity cell diagram rank bounded smallArity smallSlots i).over)
    (done arity cell diagram rank bounded smallArity smallSlots i).over
  starts : ∀ i, ((line i).atEnd false).value = (name arity cell (done arity cell diagram rank bounded smallArity smallSlots i)).value
  natural : ∀ {i j} (edge : diagram.Edge i j) {d} (point : (Product cell (arity.space (diagram.sort i).apex.old)).At d),
    (rawMove arity cell diagram rank bounded smallArity smallSlots edge).value.apply ((line i).line point) =
      (line j).line ((tensor (Map.identityMap cell) (arity.change (diagram.arrow edge).value.old)).apply point)

variable {arity cell diagram rank bounded smallArity smallSlots}
  (L : Lines arity cell diagram rank bounded smallArity smallSlots)

def vertex (i : diagram.Node) : Vertex arity cell (X := X) (Y := Y) :=
  ⟨diagram.sort i, done arity cell diagram rank bounded smallArity smallSlots i, L.line i, L.starts i⟩

def edge {i j} (e : diagram.Edge i j) : SignatureNativeExteriorStationaryDiagram.Edge (vertex L i) (vertex L j) :=
  fromCompletion (diagram.arrow e) (rawMove arity cell diagram rank bounded smallArity smallSlots e)
    (fun p => L.natural e p)

private theorem endpoint_comp {i j k} (first : diagram.Edge i j) (next : diagram.Edge j k) (side : Bool) :
    ((edge L (diagram.compose first next)).ends side).value = ((edge L first).ends side).value.thenDo ((edge L next).ends side).value := by
  let mapComp := SignatureNativeReedyRoofCompletion.map_comp arity cell diagram rank bounded smallArity smallSlots first next
  apply Arrow.ext
  · exact congrArg (fun f : (Roofs arity cell).Hom (diagram.sort i) (diagram.sort k) => f.value.old)
      (diagram.arrow_compose first next)
  · exact congrArg (fun f : (Roofs arity cell).Hom
      (SignatureNativeReedyRoofCompletion.roof arity cell diagram rank bounded smallArity smallSlots i)
      (SignatureNativeReedyRoofCompletion.roof arity cell diagram rank bounded smallArity smallSlots k) => f.value.value) mapComp

/-- The three diagrams keep every original proper edge and its strict
    composition. Each bridge is reified directly over the completed exterior profile. -/
def ends (side : Bool) : BrownDiagramMatching.Shape (Roofs arity cell (X := X) (Y := Y)) where
  Node := diagram.Node
  sort i := endRoof (vertex L i) side
  rank := diagram.rank
  Edge := diagram.Edge
  arrow e := (edge L e).ends side
  compose := diagram.compose
  arrow_compose first next := Cocycle.Refinement.ext (@Marks K P arity cell) (endpoint_comp L first next side)
  descends := diagram.descends

def bridges : BrownDiagramMatching.Shape (Roofs arity cell (X := X) (Y := Y)) where
  Node := diagram.Node
  sort i := bridge (vertex L i)
  rank := diagram.rank
  Edge := diagram.Edge
  arrow e := (edge L e).refinement
  compose := diagram.compose
  arrow_compose first next := (edge L first).refinement_comp (edge L next) (edge L (diagram.compose first next))
    (endpoint_comp L first next false)
  descends := diagram.descends

def comparison (side : Bool) (i : diagram.Node) :
    (Roofs arity cell).Hom ((bridges L).sort i) ((ends L side).sort i) := evaluation (vertex L i) side

theorem comparison_natural {i j} (e : diagram.Edge i j) (side : Bool) :
    (Roofs arity cell).thenDo ((bridges L).arrow e) (comparison L side j) =
      (Roofs arity cell).thenDo (comparison L side i) ((ends L side).arrow e) :=
  Cocycle.Refinement.ext (@Marks K P arity cell) ((edge L e).endpoint_natural side)

theorem comparison_marked (side : Bool) (i : diagram.Node) :
    Marked (attachment arity cell) (comparison L side i).value :=
  SignatureNativeExteriorStationaryRoof.evaluation_marked (vertex L i) side

theorem comparison_preserves (side : Bool) (i : diagram.Node) :
    (comparison L side i).value.display.value.Preserves
      ((bridges L).sort i).apex.family.kan ((ends L side).sort i).apex.family.kan :=
  SignatureNativeExteriorStationaryRoof.evaluation_preserves (vertex L i) side

theorem lower_roof (i : diagram.Node) : (ends L false).sort i =
    SignatureNativeReedyRoofCompletion.roof arity cell diagram rank bounded smallArity smallSlots i :=
  SignatureNativeExteriorStationaryRoof.lower_roof (vertex L i)

theorem refinement_read {R T R' T' : (Roofs arity cell (X := X) (Y := Y)).Obj}
    {f : (Roofs arity cell).Hom R T} {g : (Roofs arity cell).Hom R' T'}
    (source : R = R') (target : T = T') (old : HEq f.value.old g.value.old) (read : HEq f.value.value g.value.value) :
    HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext (@Marks K P arity cell) (Arrow.ext (eq_of_heq old) (eq_of_heq read)))

/-- The lower comparison recovers the full actual Reedy refinement diagram. -/
theorem lower_arrow {i j} (edge : diagram.Edge i j) : HEq ((ends L false).arrow edge)
    (SignatureNativeReedyRoofCompletion.map arity cell diagram rank bounded smallArity smallSlots edge) :=
  refinement_read (lower_roof L i) (lower_roof L j) HEq.rfl HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeReedyStationaryDiagram
