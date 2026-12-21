import CubicalSignatureNativeCheckedTorusGeometricDiagram
import CubicalSignatureNativeCheckedTorusOrdinalRoofBoundary
import CubicalSignatureNativeCheckedTorusRecordedRoofAssembly
import CubicalSignatureNativeCheckedTorusMarkedRoofChains

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedWholeRoofChain

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusOrdinalMatching (ordinal ranked)
open SignatureNativeCheckedTorusOrdinalRoofBoundary (Node shape boundary boundary_closed rank_bound augmented leg roofEdge)
open SignatureNativeCheckedTorusMarkedRoofChains (StepData)
open SignatureNativeCheckedTorusGeometricDiagram (MatchingData lexical raw)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeSmallAttachmentModels (Model category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (n : Nat)

private abbrev attached := attachment site.input Globular.{u}
private abbrev geometric := category (attached site)
private abbrev mark := @Marks K P site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)

variable {X Y : Model (attached site)}
  (roofs : Functor (ordinal.{u} n) (Cocycle.category (mark site) X Y))
  (steps : StepData site n roofs)

private abbrev whole := augmented n roofs

/-- Boundary data is checked only at the final roof and at both outer endpoints. -/
abbrev BoundaryChecks := ∀ i : Node.{u} n, boundary n i →
  ChecksJ site host converts ((whole site n roofs).obj i)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The fixed predicate asks for precisely the final roof and the two endpoints. -/
theorem boundaryChecks (final : ChecksJ site host converts (roofs.obj ⟨Fin.last n⟩).apex)
    (left : ChecksJ site host converts X) (right : ChecksJ site host converts Y) :
    BoundaryChecks site host converts n roofs := by
  intro i hit
  cases i with
  | inr side =>
    cases side
    · change ChecksJ site host converts X
      exact left
    · change ChecksJ site host converts Y
      exact right
  | inl i =>
    have value : i.down.val = n := Nat.le_antisymm (Nat.le_of_lt_succ i.down.isLt) (Nat.le_of_not_gt hit)
    have same : i = ⟨Fin.last n⟩ := congrArg ULift.up (Fin.ext value)
    change ChecksJ site host converts (roofs.obj i).apex
    exact (congrArg (fun j => ChecksJ site host converts (roofs.obj j).apex) same).mpr final

variable (selected : BoundaryChecks site host converts n roofs)

private def test : ∀ i : Node.{u} n, ¬ boundary n i → MatchingData site (shape.{u} n) (whole site n roofs) i
  | .inl i, present => by
    have early : i.down.val < n := Nat.lt_of_not_ge (by
      intro last
      exact present (Nat.not_lt.mpr last))
    let first := SignatureNativeCheckedTorusOrdinalRoofBoundary.initial n i early
    exact .marked first (steps i early).1 (fun box allowed => (steps i early).2 box allowed)
  | .inr _, present => False.elim (present True.intro)

private abbrev model := SignatureNativeCheckedTorusGeometricDiagram.model site host converts (shape.{u} n)
  (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2) (rank_bound n)

private abbrev mapped {i j : Node.{u} n} (edge : (shape.{u} n).Edge i j) :=
  SignatureNativeCheckedTorusGeometricDiagram.map site host converts (shape.{u} n)
    (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2) (rank_bound n) edge

private abbrev mapped_comp {i j k : Node.{u} n} (first : (shape.{u} n).Edge i j) (next : (shape.{u} n).Edge j k) :=
  SignatureNativeCheckedTorusGeometricDiagram.map_comp site host converts (shape.{u} n)
    (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2) (rank_bound n) first next

/-- Actual whole-name rows over the original roof and both original endpoints. -/
abbrev normalize := SignatureNativeCheckedTorusGeometricDiagram.normalize site host converts (shape.{u} n)
  (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2)

/-- Along either literal outer leg the whole roof motion reads its fixed endpoint name. -/
theorem leg_tracks (i : (ordinal.{u} n).Obj) (side : Bool) :
    (((normalize site host converts n roofs steps selected).row (.inl i) (rank_bound n (.inl i))).line.map
      ((lexical site host converts (whole site n roofs)).family ((shape.{u} n).arrow (leg n i side))).value) =
    constantLine ((tensor (Map.identityMap Globular.{u})
      ((lexical site host converts (whole site n roofs)).base ((shape.{u} n).arrow (leg n i side)))).thenMap
      (raw site host converts (shape.{u} n) (whole site n roofs) (.inr side)).map.value) := by
  let edge := leg n i side
  let present := rank_bound n (.inl i)
  let result := normalize site host converts n roofs steps selected
  have moving := result.natural edge present
  have fixed := result.fixed (.inr side) (Nat.lt_trans ((shape.{u} n).descends edge) present) True.intro
  exact moving.trans (congrArg (fun row => row.line.substitute (tensor (Map.identityMap Globular.{u})
    ((lexical site host converts (whole site n roofs)).base ((shape.{u} n).arrow edge)))) fixed)

/-- The exact selected lexical model at either fixed endpoint. -/
abbrev endpoint (side : Bool) : RecordedModel (D site host converts) := model site host converts n roofs steps selected (.inr side)

/-- Boundary rendering recovers every prescribed geometric name literally. -/
theorem boundary_render (i : Node.{u} n) (hit : boundary n i) :
    (global site host converts).obj (model site host converts n roofs steps selected i) = (whole site n roofs).obj i :=
  SignatureNativeCheckedTorusGeometricDiagram.fixed_render site host converts (shape.{u} n)
    (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2) (rank_bound n) i hit

private abbrev weak : ∀ {A B : RecordedModel (D site host converts)}, RecordedArrow (D site host converts) A B → Prop :=
  @RecordedMarked K P scope site host (@converts)

private theorem covered (i : (ordinal.{u} n).Obj) :
    (@weak K P scope site host converts) (mapped site host converts n roofs steps selected (leg n i false)) :=
  (SignatureNativeCheckedTorusGeometricDiagram.map_marked site host converts (shape.{u} n)
    (whole site n roofs) (boundary n) (@boundary_closed n) selected (test site n roofs steps) (n+2) (rank_bound n) (leg n i false)).mpr
    (roofs.obj i).cover

/-- Selected actual recorded legs and refinements, with their original
    strict triangles and left marks. -/
def data : SignatureNativeCheckedTorusRecordedRoofAssembly.Data (D site host converts)
    (@weak K P scope site host converts) (ranked.{u} n) where
  vertex := model site host converts n roofs steps selected
  refine {i j} edge := mapped site host converts n roofs steps selected (roofEdge n (i := i) (j := j) edge.down.down)
  leg i side := mapped site host converts n roofs steps selected (leg n i side)
  refine_comp {i j k} first next := mapped_comp site host converts n roofs steps selected
    (roofEdge n (i := i) (j := j) first.down.down) (roofEdge n (i := j) (j := k) next.down.down)
  triangle {i j} edge side := (mapped_comp site host converts n roofs steps selected
    (roofEdge n (i := i) (j := j) edge.down.down) (leg n j side)).symm
  leftMarked := covered site host converts n roofs steps selected

/-- The actual selected roof retains its two strictly tracked arrows. -/
abbrev roof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof (data site host converts n roofs steps selected)

abbrev refine {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :=
  SignatureNativeCheckedTorusRecordedRoofAssembly.refine (data site host converts n roofs steps selected) edge

/-- Select a genuine finite strict diagram of recorded roofs, including
    identities and both strict triangles under every refinement. -/
abbrev select := SignatureNativeCheckedTorusRecordedRoofAssembly.chain n (data site host converts n roofs steps selected)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedWholeRoofChain
