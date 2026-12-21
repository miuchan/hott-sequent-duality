import CubicalSignatureNativeCheckedTorusRecordedRoofAssembly
import CubicalSignatureNativeCheckedTorusMarkedWholeRoofDiagram

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusWholeRoofDiagramAssembly

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRoofDiagramBoundary (Edge shape augmented)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_family)
open SignatureNativeCheckedTorusMarkedWholeRoofDiagram (Interior model map map_comp map_marked)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching renaming Shape → RankedShape
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) {J : SortCategory.{u+1,u+1}} (index : RankedShape J)

private abbrev attached := attachment site.input Globular.{u}
private abbrev mark := @Marks K P site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)

variable {X Y : Model (attached site)} (roofs : Functor J (Cocycle.category (mark site) X Y))

variable (fixed : index.Node → Prop)
  (closed : ∀ {i j}, index.Edge i j → fixed i → fixed j)
  (selected : ∀ i, fixed i → ChecksJ site host converts (roofs.obj (index.sort i)).apex)
  (leftSelected : ChecksJ site host converts X) (rightSelected : ChecksJ site host converts Y)
  (interior : ∀ i, ¬ fixed i → Interior site index roofs i)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable [DecidablePred fixed] (bound : Nat) (bounded : ∀ i : index.Node, index.rank i < bound)

private abbrev weak : ∀ {A B : RecordedModel (D site host converts)}, RecordedArrow (D site host converts) A B → Prop :=
  @RecordedMarked K P scope site host (@converts)

/-- The selected roof names, both outer tracks and every proper
    refinement as one literal diagram in the original recorded models. -/
def data : SignatureNativeCheckedTorusRecordedRoofAssembly.Data (D site host converts)
    (@weak K P scope site host converts) index where
  vertex := model site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded
  refine {_ _} edge := map site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded (Edge.old edge)
  leg i side := map site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded (Edge.leg (i := i) side)
  refine_comp {_ _ _} first next := map_comp site host converts index roofs fixed (@closed) selected leftSelected rightSelected
    interior bound bounded (Edge.old first) (Edge.old next)
  triangle {_ j} edge side := (map_comp site host converts index roofs fixed (@closed) selected leftSelected rightSelected
    interior bound bounded (Edge.old edge) (Edge.leg (i := j) side)).symm
  leftMarked i := (map_marked site host converts index roofs fixed (@closed) selected leftSelected rightSelected
    interior bound bounded (Edge.leg (i := i) false)).mpr (roofs.obj (index.sort i)).cover

/-- An original roof selected over the same fixed outer endpoint names. -/
abbrev roof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (data site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded)

/-- A strict original refinement with both triangles before localization. -/
abbrev refine {i j : index.Node} (edge : index.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (data site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded) edge

/-- Rendering a selected outer leg leaves its original displayed
    family map literally unchanged, with only the name labels updated. -/
theorem leg_display (i : index.Node) (side : Bool) :
    HEq ((global site host converts).map
      ((data site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded).leg i side)).display
      (((augmented roofs).map ((shape index).arrow (Edge.leg (i := i) side))).display) :=
  @recovered_family K P scope site host (@converts)
    ((augmented roofs).obj ((shape index).sort (.inl i)))
    ((augmented roofs).obj ((shape index).sort (.inr side)))
    ((augmented roofs).map ((shape index).arrow (Edge.leg (i := i) side)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusWholeRoofDiagramAssembly
