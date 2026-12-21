import CubicalSignatureFiniteDiagramRefinements
import CubicalSignatureNativeCheckedTorusStationaryRoofFamily

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofDiagramRefinements

open PrincipalMatching (SortCategory)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (roofCategory pushFunctor)
open SignatureNativeCheckedTorusRoofGraphMarks (pushRefinement_marked)
open SignatureNativeCheckedTorusStationaryCommonRoof (refinePushed refinePushed_marked)
open SignatureNativeSmallAttachmentStationaryCommonRoof (common toUpper toUpper_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open RoofNerves

universe u w x

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))
  {X Y : Model (attachment site.input Globular.{u})}
  {J : SortCategory.{w,x}} (number : SignatureFiniteDiagramRefinements.FiniteOutgoing J)
  (original : Functor J (roofCategory site X Y))
  (motions : ∀ i, ReifiedMotion site.input Globular.{u} (original.obj i))

private abbrev roofs := roofCategory site X Y
private abbrev weak := @SignatureCocycleHypercovers.marked _ (@Marks K P site.input Globular.{u}) X Y
private abbrev system := @SignatureCocycleHypercovers.hypercovers _ (@Marks K P site.input Globular.{u})
  (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment site.input Globular.{u})) X Y
private abbrev graph := original.comp (pushFunctor site small X Y)
private abbrev between (i : J.Obj) := common site.input Globular.{u} (motions i)
private abbrev toGraph (i : J.Obj) := refinePushed site small (motions i)
private abbrev toGraph_marked (i : J.Obj) := refinePushed_marked site small (motions i)

/-- The common stationary covers carry a strict refinement of the whole
    graph-pushed diagram, with the given refinement at each vertex. -/
abbrev refined := SignatureFiniteDiagramRefinements.refine (weak site (X := X) (Y := Y)) (system site)
  number (graph site small original) (between site original motions)
  (toGraph site small original motions) (toGraph_marked site small original motions)

abbrev comparison := SignatureFiniteDiagramRefinements.comparison (weak site (X := X) (Y := Y)) (system site)
  number (graph site small original) (between site original motions)
  (toGraph site small original motions) (toGraph_marked site small original motions)

abbrev comparison_marked := SignatureFiniteDiagramRefinements.projection_marked (weak site (X := X) (Y := Y))
  (system site) number (graph site small original) (between site original motions)
  (toGraph site small original motions) (toGraph_marked site small original motions)

abbrev diagramHomotopy := Nerve.transformationHomotopy (comparison site small number original motions)

/-- The lift indexed by an original edge is a strict refinement to
    that edge's target stationary roof. -/
abbrev stationaryBranch {i j : J.Obj} (edge : J.Hom i j) :=
  SignatureFiniteDiagramRefinements.branch (weak site (X := X) (Y := Y)) (system site)
    number (graph site small original) (between site original motions)
    (toGraph site small original motions) (toGraph_marked site small original motions) edge

abbrev branch_triangle {i j : J.Obj} (edge : J.Hom i j) :=
  SignatureFiniteDiagramRefinements.branch_square (weak site (X := X) (Y := Y)) (system site)
    number (graph site small original) (between site original motions)
    (toGraph site small original motions) (toGraph_marked site small original motions) edge

/-- Every outgoing edge reads the actual upper model, with both exterior
    legs retained because both parts are literal strict refinements. -/
def upperBranch {i j : J.Obj} (edge : J.Hom i j) : Cocycle.Refinement (@Marks K P site.input Globular.{u})
    ((refined site small number original motions).obj i) (motions j).upper :=
  (roofs site).thenDo (stationaryBranch site small number original motions edge)
    (toUpper site.input Globular.{u} (motions j))

theorem upperBranch_marked {i j : J.Obj} (edge : J.Hom i j)
    (edgeMark : weak site (original.map edge)) : weak site (upperBranch site small number original motions edge) := by
  apply (system site).composition _ (toUpper_marked site.input Globular.{u} (motions j))
  exact SignatureFiniteDiagramRefinements.branch_marked (weak site (X := X) (Y := Y)) (system site)
    number (graph site small original) (between site original motions)
    (toGraph site small original motions) (toGraph_marked site small original motions) edge
    (pushRefinement_marked site small (original.map edge) edgeMark)

theorem upperVertex_marked (i : J.Obj) :
    weak site (upperBranch site small number original motions (J.id i)) :=
  upperBranch_marked site small number original motions (J.id i)
    ((original.map_id i).symm ▸ (system site).identities (original.obj i))

/-- The upper branch along a composite is exactly the branch obtained
    by first transporting in the refined diagram. -/
theorem upperBranch_composition {i j k : J.Obj} (first : J.Hom i j) (next : J.Hom j k) :
    (roofs site).thenDo ((refined site small number original motions).map first)
      (upperBranch site small number original motions next) =
    upperBranch site small number original motions (J.thenDo first next) := by
  let C := roofs site (X := X) (Y := Y)
  let upper := toUpper site.input Globular.{u} (motions k)
  let start := (refined site small number original motions).map first
  let finish := stationaryBranch site small number original motions next
  have same := SignatureFiniteDiagramRefinements.action_branch (weak site (X := X) (Y := Y)) (system site)
    number (graph site small original) (between site original motions)
    (toGraph site small original motions) (toGraph_marked site small original motions) first next
  exact (C.assoc start finish upper).symm.trans (congrArg (fun edge => C.thenDo edge upper) same)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofDiagramRefinements
