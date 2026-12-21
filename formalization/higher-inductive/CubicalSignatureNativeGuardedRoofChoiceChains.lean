import CubicalSignatureNativeGuardedRefinementChoices
import CubicalSignatureNativeGuardedStationaryChoices

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRoofChoiceChains

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof GuardedRoof Choices legMap choiceApex)
open SignatureNativeGuardedRefinementChoices (ChoicesAlong earlier later matching refinementAtZero refinementAtZero_reads)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

/-- A finite string of actual old refinements including its first and
    last roofs. An empty string retains one vertex, not zero vertices. -/
inductive Chain : EarlierRoof source target → Type (u+1) where
  | single (roof : EarlierRoof source target) : Chain roof
  | prepend {a b : EarlierRoof source target} (move : Cocycle.Refinement old.Marked a b) (tail : Chain b) : Chain a

private abbrev Terminal := onePoint.{u+1}

abbrev terminalMap (T : Context.{u}) : Map T Terminal := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def choiceSpace {roof : EarlierRoof source target} : Chain roof → Σ T : Context.{u}, Map T (Choices source target roof)
  | .single roof => ⟨Choices source target roof, Map.identityMap _⟩
  | .prepend e tail =>
    let selected := choiceSpace tail
    let projection := later e
    ⟨projection.pullback selected.2, (projection.pullbackForget selected.2).thenMap (earlier e)⟩

/-- Compatible guarded choices for the entire original chain, at any
    exterior rank. Each step is a literal pullback over the full tail. -/
abbrev Family {roof : EarlierRoof source target} (chain : Chain roof) : Context.{u} :=
  (choiceSpace chain).1

abbrev head {roof : EarlierRoof source target} (chain : Chain roof) : Map (Family chain) (Choices source target roof) :=
  (choiceSpace chain).2

abbrev projection {roof : EarlierRoof source target} (chain : Chain roof) : Map (Family chain) Terminal :=
  terminalMap (Family chain)

def final {roof : EarlierRoof source target} : Chain roof → EarlierRoof source target
  | .single roof => roof
  | .prepend _ tail => final tail

/-- The geometric data are uniform relative fibres of the actual
    comparison at each step. The choice of the final value is separate. -/
def RelativeFills {roof : EarlierRoof source target} : Chain roof → Type (u+1)
  | .single _ => PUnit.{u+2}
  | .prepend e tail => UniformFillers (over := matching e) Cofibrations.original × RelativeFills tail

private def uniformToTerminal {roof : EarlierRoof source target} (chain : Chain roof)
    (chosen : RelativeFills chain)
    (finish : UniformFillers (over := terminalMap (Choices source target (final chain))) Cofibrations.original) :
    UniformFillers (over := projection chain) Cofibrations.original :=
  match chain with
  | .single _ => finish
  | .prepend e tail =>
    ((SignatureNativeGuardedRefinementChoices.uniform e chosen.1).pullback (head tail)).compose
      (uniformToTerminal tail chosen.2 finish)

/-- Every fixed finite roof chain has a cubically contracted family of
    actual simultaneous guarded lifts under the relative matching tests. -/
def contracted {roof : EarlierRoof source target} (chain : Chain roof) (chosen : RelativeFills chain)
    (finish : UniformFillers (over := terminalMap (Choices source target (final chain))) Cofibrations.original) :
    ContractedFibres (projection chain) := (uniformToTerminal chain chosen finish).contractedFibres

private abbrev strictAt {roof : EarlierRoof source target} (chosen : (Choices source target roof).At 0) : GuardedRoof source target :=
  ((choiceApex source target roof).forward chosen).strictRoof

/-- The rank-zero lifts carry an actual strict refinement at every link
    of the given earlier chain, exactly on its original old arrow. -/
inductive StrictChain : {roof : EarlierRoof source target} → (chain : Chain roof) → (Choices source target roof).At 0 → Type (u+1)
  | single {roof : EarlierRoof source target} (choice : (Choices source target roof).At 0) : StrictChain (.single roof) choice
  | prepend {a b : EarlierRoof source target} {move : Cocycle.Refinement old.Marked a b} {tail : Chain b}
      {first : (Choices source target a).At 0} {next : (Choices source target b).At 0}
      (refinement : Cocycle.Refinement (D := SignatureNativePrefixGuardedEndpoints.category rule)
        (fun {_ _} g => old.Marked g.old) (strictAt first) (strictAt next))
      (reads : refinement.value.old = move.value) (rest : StrictChain tail next) : StrictChain (.prepend move tail) first

def strictChain {roof : EarlierRoof source target} (chain : Chain roof) (chosen : (Family chain).At 0) :
    StrictChain chain ((head chain).apply chosen) :=
  match chain with
  | .single _ => .single chosen
  | .prepend move tail =>
    let pair := chosen.val.2
    let rest := strictChain tail chosen.val.1
    have read : (later move).apply pair = (head tail).apply chosen.val.1 := chosen.property
    .prepend (refinementAtZero move pair) (refinementAtZero_reads move pair) (read.symm ▸ rest)

section Stationary

variable (source target : Model rule) (names : Naming entry motion) (base : old.Supported D)
  (support : EndpointSupport old entry)
  (markedOutput : ∀ {X : old.models.Obj} (left : old.models.Hom X source.old),
    old.Marked left → UniformFillers (over := legMap source left) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

/-- Complete every old roof in the original chain by the same actual
    stationary right-path functor, retaining its genuine refinements. -/
def complete {roof : EarlierRoof source target} : Chain roof → Chain ((stationary source target).obj roof)
  | .single roof => .single ((stationary source target).obj roof)
  | .prepend move tail => .prepend ((stationary source target).map move) (complete tail)

theorem final_complete {roof : EarlierRoof source target} (chain : Chain roof) :
    final (complete source target chain) = (stationary source target).obj (final chain) := by
  induction chain with
  | single _ => rfl
  | prepend _ _ rec => exact rec

/-- When the original completed refinements have the relative uniform
    comparisons, the whole exterior family contracts. The final joint
    choice is supplied by the actual stationary output geometry. -/
def stationaryContracted {roof : EarlierRoof source target} (chain : Chain roof)
    (chosen : RelativeFills (complete source target chain)) : ContractedFibres (projection (complete source target chain)) :=
  let ends := SignatureNativeGuardedStationaryChoices.jointUniform base support source target names markedOutput result (final chain)
  let finish := SignatureNativePrefixGuardedEndpoints.choicesUniform source target ((stationary source target).obj (final chain)) ends
  contracted (complete source target chain) chosen ((final_complete source target chain).symm ▸ finish)

end Stationary

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRoofChoiceChains
