import CubicalSignatureNativeCheckedTorusGeometricDiagram
import CubicalSignatureNativeCheckedTorusRoofDiagramBoundary

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedWholeRoofDiagram

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRoofDiagramBoundary (shape boundary boundary_closed rank_bound augmented extendInitial Edge)
open SignatureNativeCheckedTorusSingleBranchMatching (OutgoingInitial)
open SignatureNativeCheckedTorusGeometricDiagram (MatchingData lexical raw)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativePrefixRelativeMapSpaces (tensor)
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

private abbrev apex (i : index.Node) := (roofs.obj (index.sort i)).apex
private abbrev move {i j : index.Node} (edge : index.Edge i j) := (roofs.map (index.arrow edge)).value
private abbrev whole := augmented roofs

/-- One chosen geometric interior branch supplies the relative matching
    data for all further refinements and the two outer legs. -/
structure Interior (i : index.Node) where
  initial : OutgoingInitial index i
  marked : Marked (attached site) (move site index roofs initial.edge)
  keeps : (move site index roofs initial.edge).display.value.Preserves
    (apex site index roofs i).family.kan (apex site index roofs initial.next).family.kan

variable (fixed : index.Node → Prop)
  (closed : ∀ {i j}, index.Edge i j → fixed i → fixed j)
  (selected : ∀ i, fixed i → ChecksJ site host converts (apex site index roofs i))
  (leftSelected : ChecksJ site host converts X) (rightSelected : ChecksJ site host converts Y)
  (interior : ∀ i, ¬ fixed i → Interior site index roofs i)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

include selected leftSelected rightSelected in
private theorem boundaryChecks (i : (shape index).Node) (hit : boundary index fixed i) :
    ChecksJ site host converts ((whole site roofs).obj ((shape index).sort i)) := by
  cases i with
  | inr side =>
    cases side
    · change ChecksJ site host converts X
      exact leftSelected
    · change ChecksJ site host converts Y
      exact rightSelected
  | inl i =>
    change ChecksJ site host converts (apex site index roofs i)
    exact selected i hit

private def test : ∀ i : (shape index).Node, ¬ boundary index fixed i → MatchingData site (shape index) (whole site roofs) i
  | .inl i, missing => by
    let usable := interior i missing
    let first := extendInitial index usable.initial
    exact .marked first usable.marked (fun box allowed => usable.keeps box allowed)
  | .inr _, missing => False.elim (missing True.intro)

variable [DecidablePred fixed] (bound : Nat)

/-- Simultaneously reselect the whole geometric roof diagram. Both
    literal outer endpoint names appear in its fixed boundary. -/
abbrev normalize := SignatureNativeCheckedTorusGeometricDiagram.normalize site host converts (shape index) (whole site roofs)
  (boundary index fixed) (@boundary_closed J index fixed (@closed))
  (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
  (test site index roofs fixed interior) (bound+1)

variable (bounded : ∀ i : index.Node, index.rank i < bound)

/-- The actual selected model over every original roof or outer endpoint. -/
abbrev model := SignatureNativeCheckedTorusGeometricDiagram.model site host converts (shape index) (whole site roofs)
  (boundary index fixed) (@boundary_closed J index fixed (@closed))
  (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
  (test site index roofs fixed interior) (bound+1) (rank_bound index bounded)

/-- The original prefix arrow between reselected names. This includes
    every proper refinement and the two literal outer roof legs. -/
abbrev map {i j : (shape index).Node} (edge : (shape index).Edge i j) :=
  SignatureNativeCheckedTorusGeometricDiagram.map site host converts (shape index) (whole site roofs)
    (boundary index fixed) (@boundary_closed J index fixed (@closed))
    (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
    (test site index roofs fixed interior) (bound+1) (rank_bound index bounded) edge

theorem map_comp {i j k : (shape index).Node} (first : (shape index).Edge i j) (next : (shape index).Edge j k) :
    map site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded
      ((shape index).compose first next) =
      (map site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded first).thenMap
      (map site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded next) :=
  SignatureNativeCheckedTorusGeometricDiagram.map_comp site host converts (shape index) (whole site roofs)
    (boundary index fixed) (@boundary_closed J index fixed (@closed))
    (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
    (test site index roofs fixed interior) (bound+1) (rank_bound index bounded) first next

theorem map_marked {i j : (shape index).Node} (edge : (shape index).Edge i j) :
    RecordedMarked site host converts (map site host converts index roofs fixed (@closed) selected leftSelected rightSelected
      interior bound bounded edge) ↔
      Marked (attached site) ((whole site roofs).map ((shape index).arrow edge)) :=
  SignatureNativeCheckedTorusGeometricDiagram.map_marked site host converts (shape index) (whole site roofs)
    (boundary index fixed) (@boundary_closed J index fixed (@closed))
    (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
    (test site index roofs fixed interior) (bound+1) (rank_bound index bounded) edge

theorem boundary_render (i : (shape index).Node) (hit : boundary index fixed i) :
    (global site host converts).obj (model site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound bounded i) =
      (whole site roofs).obj ((shape index).sort i) :=
  SignatureNativeCheckedTorusGeometricDiagram.fixed_render site host converts (shape index) (whole site roofs)
    (boundary index fixed) (@boundary_closed J index fixed (@closed))
    (boundaryChecks site host converts index roofs fixed selected leftSelected rightSelected)
    (test site index roofs fixed interior) (bound+1) (rank_bound index bounded) i hit

/-- Each entire original roof leg reads the constant endpoint name along
    the selected motion, including every exterior parameter. -/
theorem leg_tracks (i : index.Node) (side : Bool) :
    (((normalize site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound).row
        (.inl i) (rank_bound index bounded (.inl i))).line.map
      ((lexical site host converts (whole site roofs)).family ((shape index).arrow (Edge.leg (i := i) side))).value) =
    constantLine ((tensor (Map.identityMap Globular.{u})
      ((lexical site host converts (whole site roofs)).base ((shape index).arrow (Edge.leg (i := i) side)))).thenMap
        (raw site host converts (shape index) (whole site roofs) (.inr side)).map.value) := by
  let edge := Edge.leg (source := index) (i := i) side
  let present := rank_bound index bounded (.inl i)
  let result := normalize site host converts index roofs fixed (@closed) selected leftSelected rightSelected interior bound
  have moving := result.natural edge present
  have fixed := result.fixed (.inr side) (Nat.lt_trans ((shape index).descends edge) present) True.intro
  exact moving.trans (congrArg (fun row => row.line.substitute (tensor (Map.identityMap Globular.{u})
    ((lexical site host converts (whole site roofs)).base ((shape index).arrow edge)))) fixed)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedWholeRoofDiagram
