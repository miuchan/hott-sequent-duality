import CubicalSignatureNativeCheckedTorusMarkedRoofSelection
import CubicalSignatureNativeCheckedTorusSelectedSeedArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricDiagram

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (nameAt global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_family preserves_horns preserves_kan)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix marked_prefix)
open SignatureNativeCheckedTorusJointMarked (nativeUniform)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusSingleBranchMatching (OutgoingInitial NoOutgoing leafKan singleBranchKan)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusRelativeRankSelection (joint normalizeSelectedBoundary)
open SignatureNativeCheckedTorusMarkedRoofSelection (raw_reads horn_reads)
open SignatureNativeCheckedTorusSelectedSeedArrows (Designated Equation complete)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching renaming Shape → RankedShape
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev attached := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

section Diagram

variable {J : SortCategory.{u+1,u+1}} (shape : RankedShape J)
  (originalDiagram : Functor J (category (attached site)))

private abbrev recoveredPrefix := originalDiagram.comp (forgetPrefix site host converts globularWedge.{u})

/-- Recover the actual checked prefix of every geometric vertex
    and retain all its literal display maps. -/
def lexical : Diagram.{u,u+1,u+1} J where
  object i := (D site host converts).object ((recoveredPrefix site host converts originalDiagram).obj i)
  base g := (D site host converts).base ((recoveredPrefix site host converts originalDiagram).map g)
  family g := (D site host converts).family ((recoveredPrefix site host converts originalDiagram).map g)
  point g := (D site host converts).point ((recoveredPrefix site host converts originalDiagram).map g)
  base_id i :=
    (congrArg (fun edge => (D site host converts).base edge) ((recoveredPrefix site host converts originalDiagram).map_id i)).trans
      ((D site host converts).base_id ((recoveredPrefix site host converts originalDiagram).obj i))
  base_comp f g :=
    (congrArg (fun edge => (D site host converts).base edge) ((recoveredPrefix site host converts originalDiagram).map_comp f g)).trans
      ((D site host converts).base_comp ((recoveredPrefix site host converts originalDiagram).map f)
        ((recoveredPrefix site host converts originalDiagram).map g))
  family_id i :=
    (congrArg (fun edge => ((D site host converts).family edge).value) ((recoveredPrefix site host converts originalDiagram).map_id i)).trans
      ((D site host converts).family_id ((recoveredPrefix site host converts originalDiagram).obj i))
  family_comp f g :=
    (congrArg (fun edge => ((D site host converts).family edge).value) ((recoveredPrefix site host converts originalDiagram).map_comp f g)).trans
      ((D site host converts).family_comp ((recoveredPrefix site host converts originalDiagram).map f)
        ((recoveredPrefix site host converts originalDiagram).map g))

private abbrev apexAt (i : shape.Node) := originalDiagram.obj (shape.sort i)
private abbrev mapped {i j : shape.Node} (edge : shape.Edge i j) := originalDiagram.map (shape.arrow edge)

abbrev raw (i : shape.Node) : Original ((lexical site host converts originalDiagram).object (shape.sort i)) :=
  original site host converts (apexAt site shape originalDiagram i)

theorem refinement_reads {i j : shape.Node} (edge : shape.Edge i j) :
    (raw site host converts shape originalDiagram i).map.value.thenMap
      (((lexical site host converts originalDiagram).family (shape.arrow edge)).value) =
    (tensor (Map.identityMap Globular.{u}) ((lexical site host converts originalDiagram).base (shape.arrow edge))).thenMap
      (raw site host converts shape originalDiagram j).map.value :=
  @raw_reads K P scope site host (@converts) (apexAt site shape originalDiagram i)
    (apexAt site shape originalDiagram j) (mapped site shape originalDiagram edge)

theorem refinement_horns {i j : shape.Node} (edge : shape.Edge i j)
    (keeps : (mapped site shape originalDiagram edge).display.value.Preserves
      (apexAt site shape originalDiagram i).family.kan (apexAt site shape originalDiagram j).family.kan) :
    PreservesHorns ((lexical site host converts originalDiagram).object (shape.sort i))
      ((lexical site host converts originalDiagram).object (shape.sort j))
      ((lexical site host converts originalDiagram).base (shape.arrow edge))
      ((lexical site host converts originalDiagram).family (shape.arrow edge)).value :=
  @horn_reads K P scope site host (@converts) (apexAt site shape originalDiagram i)
    (apexAt site shape originalDiagram j) (mapped site shape originalDiagram edge) (@keeps)

/-- Either there is no proper refinement, or the designated outgoing
    refinement is marked and preserves the chosen geometric Kan data. -/
inductive MatchingData (i : shape.Node) : Type (u+1)
  | leaf : NoOutgoing shape i → MatchingData i
  | marked (initial : OutgoingInitial shape i) : Marked (attached site) (mapped site shape originalDiagram initial.edge) →
      (mapped site shape originalDiagram initial.edge).display.value.Preserves
        (apexAt site shape originalDiagram i).family.kan
        (apexAt site shape originalDiagram initial.next).family.kan → MatchingData i

private abbrev mappedLexical {i j : shape.Node} (edge : shape.Edge i j) :=
  (recoveredPrefix site host converts originalDiagram).map (shape.arrow edge)

private theorem marked_lexical {i j : shape.Node} (edge : shape.Edge i j)
    (covered : Marked (attached site) (mapped site shape originalDiagram edge)) :
    (installed site host converts).Marked (mappedLexical site host converts shape originalDiagram edge) :=
  ((@marked_prefix K P scope site host (@converts) Globular.{u} globularWedge.{u}
    (apexAt site shape originalDiagram i) (apexAt site shape originalDiagram j) (mapped site shape originalDiagram edge))).mpr covered

private def markedKan (i : shape.Node) (initial : OutgoingInitial shape i)
    (covered : Marked (attached site) (mapped site shape originalDiagram initial.edge)) :
    Kan Cofibrations.original (joint (lexical site host converts originalDiagram) shape i) :=
  @singleBranchKan J shape i (lexical site host converts originalDiagram) initial
    (@nativeUniform K P scope site host (@converts)
      ((recoveredPrefix site host converts originalDiagram).obj (shape.sort i))
      ((recoveredPrefix site host converts originalDiagram).obj (shape.sort initial.next))
      (mappedLexical site host converts shape originalDiagram initial.edge)
      (marked_lexical site host converts shape originalDiagram initial.edge covered)).kan

/-- The relative matching operation is the actual unary marked lift
    transported through the full matching chart. -/
def matchingKan (i : shape.Node) : MatchingData site shape originalDiagram i →
    Kan Cofibrations.original (joint (lexical site host converts originalDiagram) shape i)
  | .leaf empty => leafKan shape i (lexical site host converts originalDiagram) (@empty)
  | .marked initial covered _ => markedKan site host converts shape originalDiagram i initial covered

variable (boundary : shape.Node → Prop)
  (closed : ∀ {i j}, shape.Edge i j → boundary i → boundary j)
  (selectedBoundary : ∀ i, boundary i → ChecksJ site host converts (apexAt site shape originalDiagram i))

include selectedBoundary in
private theorem boundary_seed (i : shape.Node) (hit : boundary i) :
    (atQ ((lexical site host converts originalDiagram).object (shape.sort i)) seedIn).thenMap
        (raw site host converts shape originalDiagram i).map.value =
      horns ((lexical site host converts originalDiagram).object (shape.sort i)) :=
  (selected_iff site host converts (apexAt site shape originalDiagram i)).mpr (selectedBoundary i hit)

private def seedData (i : shape.Node) : MatchingData site shape originalDiagram i →
    Designated (lexical site host converts originalDiagram) shape i
  | .leaf empty => .leaf empty
  | .marked initial _ keeps => .branch initial
    (@refinement_horns K P scope site host (@converts) J shape originalDiagram i initial.next initial.edge (@keeps))

variable [DecidablePred boundary] (test : ∀ i, ¬ boundary i → MatchingData site shape originalDiagram i)

include closed selectedBoundary test in
private theorem keepsHorns (i : shape.Node) : ∀ {j : shape.Node} (edge : shape.Edge i j),
    Equation (lexical site host converts originalDiagram) shape edge :=
  complete (lexical site host converts originalDiagram) shape (raw site host converts shape originalDiagram)
    (@refinement_reads K P scope site host (@converts) J shape originalDiagram) boundary (@closed)
    (boundary_seed site host converts shape originalDiagram boundary selectedBoundary)
    (fun j miss => seedData site host converts shape originalDiagram j (test j miss)) i

variable (bound : Nat)

/-- All actual display names are selected as a strict diagram, retaining
    the exact specified boundary. Only interior designated edges need to
    preserve the chosen Kan operations. -/
abbrev normalize := @normalizeSelectedBoundary J (lexical site host converts originalDiagram) shape
  (raw site host converts shape originalDiagram)
  (@refinement_reads K P scope site host (@converts) J shape originalDiagram)
  (fun {i _} edge => keepsHorns site host converts shape originalDiagram boundary (@closed) selectedBoundary test i edge)
  boundary (@closed) (boundary_seed site host converts shape originalDiagram boundary selectedBoundary) _
  (fun i absent => matchingKan site host converts shape originalDiagram i (test i absent)) bound

variable (bounded : ∀ i : shape.Node, shape.rank i < bound)

private abbrev proofAt := (normalize site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound)

/-- Read the actual selected vertex of the strict display diagram. -/
def model (i : shape.Node) : RecordedModel (D site host converts) :=
  ⟨(recoveredPrefix site host converts originalDiagram).obj (shape.sort i),
    ((proofAt site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound).row i
      (bounded i)).checkedUpper⟩

/-- The original prefix arrow now carries both reselected names exactly. -/
def map {i j : shape.Node} (edge : shape.Edge i j) : RecordedArrow (D site host converts)
    (model site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded i)
    (model site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded j) where
  old := (recoveredPrefix site host converts originalDiagram).map (shape.arrow edge)
  agrees := congrArg (fun line => line.endpoint true)
    ((proofAt site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound).natural edge (bounded i))

theorem map_comp {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    map site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded
      (shape.compose first next) =
    (map site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded first).thenMap
      (map site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded next) :=
  RecordedArrow.ext ((congrArg (recoveredPrefix site host converts originalDiagram).map (shape.arrow_compose first next)).trans
    ((recoveredPrefix site host converts originalDiagram).map_comp (shape.arrow first) (shape.arrow next)))

theorem map_marked {i j : shape.Node} (edge : shape.Edge i j) :
    RecordedMarked site host converts (map site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded edge) ↔
      Marked (attached site) (mapped site shape originalDiagram edge) :=
  marked_prefix site host converts globularWedge (mapped site shape originalDiagram edge)

/-- At a specified boundary vertex the lifted strict name is literally
    the original geometric vertex. -/
theorem fixed_render (i : shape.Node) (hit : boundary i) :
    (global site host converts).obj (model site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded i) =
      apexAt site shape originalDiagram i := by
  let old := apexAt site shape originalDiagram i
  let root := model site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound bounded i
  have reads : root.geometry.map = (original site host converts old).map := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun row => (row.line.endpoint true).apply point)
      ((proofAt site host converts shape originalDiagram boundary (@closed) selectedBoundary test bound).fixed i (bounded i) hit)
  exact (congrArg (nameAt (Shape := Globular.{u}) site host converts (recovered site host converts old)) reads).trans
    (recover_name site host converts old)

end Diagram

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricDiagram
