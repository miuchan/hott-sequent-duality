import CubicalSignatureNativeCheckedTorusMarkedRoofSelection
import CubicalSignatureNativeCheckedTorusSelectedSeedArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofBranchSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusSingleBranchMatching (OutgoingInitial NoOutgoing)
open SignatureNativeCheckedTorusMarkedRoofSelection (lexical raw refinement_reads refinement_horns MatchingData matchingKan)
open SignatureNativeCheckedTorusSelectedSeedArrows (Designated Equation complete)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusRelativeRankSelection (normalizeSelectedBoundary)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  {J : SortCategory.{u+1,u+1}} (shape : Shape J)

private abbrev attached := attachment site.input Globular.{u}

variable {X Y : Model (attached site)}
  (roofs : Functor J (Cocycle.category (@Marks K P site.input Globular.{u}) X Y))

private abbrev apexAt (i : shape.Node) := (roofs.obj (shape.sort i)).apex
private abbrev refinement {i j : shape.Node} (edge : shape.Edge i j) := (roofs.map (shape.arrow edge)).value

/-- One designated refinement supplies both actual matching and J
    compatibility data. A leaf supplies the vacuous matching request. -/
inductive BranchData (i : shape.Node) : Type (u+1)
  | leaf : NoOutgoing shape i → BranchData i
  | marked (initial : OutgoingInitial shape i) :
      Marked (attached site) (refinement site shape roofs initial.edge) →
      (refinement site shape roofs initial.edge).display.value.Preserves
        (apexAt site shape roofs i).family.kan (apexAt site shape roofs initial.next).family.kan → BranchData i

private def matchingData (i : shape.Node) : BranchData site shape roofs i → MatchingData site shape roofs i
  | .leaf empty => .leaf empty
  | .marked initial covered _ => .marked initial covered

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def selectedData (i : shape.Node) : BranchData site shape roofs i → Designated (lexical site host converts roofs) shape i
  | .leaf empty => .leaf empty
  | .marked initial _ keeps => .branch initial
    (@refinement_horns K P scope site host (@converts) J shape X Y roofs i initial.next initial.edge (@keeps))

variable (boundary : shape.Node → Prop)
  (closed : ∀ {i j}, shape.Edge i j → boundary i → boundary j)
  (selected : ∀ i, boundary i → ChecksJ site host converts (apexAt site shape roofs i))

include selected in
private theorem boundary_seed (i : shape.Node) (hit : boundary i) :
    (atQ ((lexical site host converts roofs).object (shape.sort i)) seedIn).thenMap
      (raw site host converts shape roofs i).map.value = horns ((lexical site host converts roofs).object (shape.sort i)) :=
  (selected_iff site host converts (apexAt site shape roofs i)).mpr (selected i hit)

variable [DecidablePred boundary] (test : ∀ i, ¬ boundary i → BranchData site shape roofs i)

include closed selected test in
/-- All strict refinements satisfy the actual selected J conditions. -/
theorem all_horns (i : shape.Node) : ∀ {j : shape.Node} (edge : shape.Edge i j),
    Equation (lexical site host converts roofs) shape edge :=
  complete (lexical site host converts roofs) shape (raw site host converts shape roofs)
    (@refinement_reads K P scope site host (@converts) J shape X Y roofs) boundary (@closed)
      (boundary_seed site host converts shape roofs boundary selected)
      (fun j absent => selectedData site host converts shape roofs j (test j absent)) i

/-- Select all actual roof apices as a single coherent relative diagram.
    No chosen Kan preservation is required inside its selected boundary. -/
abbrev normalize (bound : Nat) := @normalizeSelectedBoundary J (lexical site host converts roofs) shape
  (raw site host converts shape roofs)
  (@refinement_reads K P scope site host (@converts) J shape X Y roofs)
  (fun {i _} edge => all_horns site host converts shape roofs boundary (@closed) selected test i edge)
  boundary (@closed) (boundary_seed site host converts shape roofs boundary selected) _
  (fun i absent => matchingKan site host converts shape roofs i (matchingData site shape roofs i (test i absent))) bound

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofBranchSelection
