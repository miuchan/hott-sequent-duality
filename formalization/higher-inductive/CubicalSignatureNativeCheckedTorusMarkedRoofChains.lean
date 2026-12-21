import CubicalSignatureNativeCheckedTorusMarkedRoofSelection
import CubicalSignatureNativeCheckedTorusOrdinalMatching
import CubicalSignatureNativePreservingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofChains

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusMarkedRoofSelection (MatchingData)
open SignatureNativeCheckedTorusSingleBranchMatching (Through)
open SignatureNativeCheckedTorusOrdinalMatching (ordinal ranked rank_bound initial empty)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeSmallAttachmentModels (Arrow Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePreservingPathFactorization (compose_keeps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope) (n : Nat)

private abbrev attached := attachment site.input Globular.{u}

variable {X Y : Model (attached site)}
  (roofs : Functor (ordinal.{u} n) (Cocycle.category (@Marks K P site.input Globular.{u}) X Y))

private abbrev vertex (i : (ranked.{u} n).Node) := (roofs.obj i).apex
private abbrev refinement {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :=
  (roofs.map ((ranked.{u} n).arrow edge)).value

/-- Only the actual adjacent refinements need to be marked and preserve the chosen operations. -/
abbrev StepData := ∀ (i : (ranked.{u} n).Node) (before : i.down.val < n),
  Marked (attached site) (refinement site n roofs (initial n i before).edge) ∧
    (refinement site n roofs (initial n i before).edge).display.value.Preserves
      (vertex site n roofs i).family.kan (vertex site n roofs (initial n i before).next).family.kan

variable (steps : StepData site n roofs)

include steps in
/-- Every proper refinement in the strict chain preserves the chosen
    operation by the actual composition law. -/
theorem preserves (i : (ranked.{u} n).Node) : ∀ {j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j),
    (refinement site n roofs edge).display.value.Preserves (vertex site n roofs i).family.kan (vertex site n roofs j).family.kan := by
  induction i using (measure (ranked.{u} n).rank).wf.induction with
  | h i prior =>
    intro j edge
    have earlier : i.down.val < n := by
      have grows := edge.down.down
      have limit := j.down.isLt
      omega
    let branch := (initial n i earlier).edge
    have factored := (initial n i earlier).factor edge
    cases factored with
    | head =>
      intro d box allowed
      exact (steps i earlier).2 box allowed
    | tail further =>
      have comp : refinement site n roofs ((ranked.{u} n).compose branch further) =
          (refinement site n roofs branch).thenDo (refinement site n roofs further) :=
        (congrArg (fun arrow => (roofs.map arrow).value) ((ranked.{u} n).arrow_compose branch further)).trans
          (congrArg Cocycle.Refinement.value (roofs.map_comp ((ranked.{u} n).arrow branch) ((ranked.{u} n).arrow further)))
      have firstKeeps : (refinement site n roofs branch).display.value.Preserves
          (vertex site n roofs i).family.kan (vertex site n roofs (initial n i earlier).next).family.kan := by
        intro d box allowed
        exact (steps i earlier).2 box allowed
      rw [comp]
      intro d box allowed
      exact @compose_keeps K P site.input (attached site)
        (vertex site n roofs i) (vertex site n roofs (initial n i earlier).next) (vertex site n roofs j)
        (refinement site n roofs branch) (refinement site n roofs further)
        (@firstKeeps) (@prior (initial n i earlier).next ((ranked n).descends branch) j further) d box allowed

/-- A chain supplies the exact matching data at each vertex. -/
def matchingData (i : (ranked.{u} n).Node) : MatchingData site (ranked.{u} n) roofs i :=
  if before : i.down.val < n then .marked (initial n i before) (steps i before).1
  else .leaf (empty n i before)

variable (host : Host.{u}) (converts : Reflexive host)
  (boundary : (ranked.{u} n).Node → Prop) [DecidablePred boundary]
  (closed : ∀ {i j}, (ranked.{u} n).Edge i j → boundary i → boundary j)
  (selectedBoundary : ∀ i, boundary i → ChecksJ site host converts (vertex site n roofs i))

/-- Normalize the real finite chain using its marked adjacent refinements
    and the exact prescribed boundary. -/
abbrev normalize := SignatureNativeCheckedTorusMarkedRoofSelection.normalize site host converts (ranked.{u} n) roofs
  (fun {i _} edge => preserves site n roofs steps i edge) boundary (@closed) selectedBoundary
  (fun i _ => matchingData site n roofs steps i) (n+1)

abbrev model := SignatureNativeCheckedTorusMarkedRoofSelection.model site host converts (ranked.{u} n) roofs
  (fun {i _} edge => preserves site n roofs steps i edge) boundary (@closed) selectedBoundary
  (fun i _ => matchingData site n roofs steps i) (n+1) (rank_bound n)

abbrev map {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :=
  SignatureNativeCheckedTorusMarkedRoofSelection.map site host converts (ranked.{u} n) roofs
    (fun {i _} edge => preserves site n roofs steps i edge) boundary (@closed) selectedBoundary
    (fun i _ => matchingData site n roofs steps i) (n+1) (rank_bound n) edge

abbrev map_comp {i j k : (ranked.{u} n).Node} (first : (ranked.{u} n).Edge i j) (next : (ranked.{u} n).Edge j k) :=
  SignatureNativeCheckedTorusMarkedRoofSelection.map_comp site host converts (ranked.{u} n) roofs
    (fun {i _} edge => preserves site n roofs steps i edge) boundary (@closed) selectedBoundary
    (fun i _ => matchingData site n roofs steps i) (n+1) (rank_bound n) first next

abbrev fixed_render (i : (ranked.{u} n).Node) (hit : boundary i) :=
  SignatureNativeCheckedTorusMarkedRoofSelection.fixed_render site host converts (ranked.{u} n) roofs
    (fun {i _} edge => preserves site n roofs steps i edge) boundary (@closed) selectedBoundary
    (fun i _ => matchingData site n roofs steps i) (n+1) (rank_bound n) i hit

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofChains
