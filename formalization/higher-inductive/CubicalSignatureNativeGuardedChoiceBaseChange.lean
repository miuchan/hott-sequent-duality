import CubicalSignatureNativeGuardedRankedStationaryCompletion
import CubicalSignatureNativeGuardedMarkedChainFilling

namespace NatCubical.Glue.Sections.SignatureNativeGuardedChoiceBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Choices legMap choicesUniform)
open SignatureNativeGuardedChoiceProjection (Earlier stationaryFunctor rankedProjection completed choices)
open SignatureNativeGuardedChoiceNerve (forget nerve nerve_ordinal)
open SignatureNativeGuardedChoiceSimplexFibres (Assignment chain fibreContracted)
open SignatureNativeGuardedRoofChoiceChains (final final_complete complete terminalMap)
open SignatureNativeGuardedMarkedChainFilling (MarkedChain completedFills)
open SignatureNativeGuardedRefinementMatching (endpointComparison)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open RoofLocalization (Functor)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} {C : SortCategory.{u+1,u+1}}
  (over : Functor C (Earlier source target))

private def constant (T : Type (u+1)) : Context.{u} where
  At _ := T
  restrict x _ := x
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

abbrev Base (C : SortCategory.{u+1,u+1}) (length : Nat) := constant (Nerve.Simplex C length)

variable (completion : Functor (Earlier source target) (Earlier source target))

/-- Pull back the actual choice diagram to a selected earlier category,
    using the original whole earlier ordinal simplex. -/
def total (length : Nat) : Context.{u} where
  At rank := Σ base : Nerve.Simplex C length, Assignment.Fibre (Nerve.map completion (Nerve.map over base)) rank
  restrict point sub := ⟨point.1, Assignment.restrictLift point.2 sub⟩
  identity point := Sigma.ext rfl (heq_of_eq ((Assignment.fibreSpace _).identity point.2))
  compose point first next := Sigma.ext rfl (heq_of_eq ((Assignment.fibreSpace _).compose point.2 first next))
  congruent := by
    intro a b point first next same
    exact Sigma.ext rfl (heq_of_eq ((Assignment.fibreSpace _).congruent point.2 same))

def projection (length : Nat) : Map (total over completion length) (Base C length) := ⟨Sigma.fst, fun _ _ => rfl⟩

def olderRead (length : Nat) : Map (Base C length) (SignatureNativeGuardedChoiceProjection.Base source target length) :=
  ⟨Nerve.map over, fun _ _ => rfl⟩

def lifted (length : Nat) : Map (total over completion length) (nerve source target length) :=
  ⟨fun point => point.2.val, fun _ _ => rfl⟩

theorem lifted_reads (length : Nat) : (lifted over completion length).thenMap (rankedProjection length) =
    (projection over completion length).thenMap ((olderRead over length).thenMap (completed completion length)) :=
  Map.equal_of_apply_eq fun point => point.2.property

def ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) : Map (total over completion m) (total over completion n) where
  apply point := ⟨Nerve.restrict point.1 shape,
    ⟨Nerve.restrict point.2.val shape, congrArg (fun simplex => Nerve.restrict simplex shape) point.2.property⟩⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (Subtype.ext (nerve_ordinal sub shape point.2.val)))

theorem ordinal_read {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (ordinal over completion shape).thenMap (lifted over completion n) =
      (lifted over completion m).thenMap (SignatureRankedRoofDiagram.CubicalDiagram.ordinal (choices source target) shape) := rfl

variable (base : old.Supported D) (support : EndpointSupport old entry) (names : Naming entry motion)

private abbrev original := Nerve.identity (Earlier source target)
private abbrev stationary := stationaryFunctor source target
private abbrev completeGuarded := SignatureNativeGuardedRankedStationaryCompletion.complete source target base support names

/-- Complete the actual whole guarded simplex while keeping its
    specified earlier simplex in the selected category. -/
def lift (length : Nat) : Map (total over (original (source := source) (target := target)) length) (total over (stationary (source := source) (target := target)) length) where
  apply {rank} point := ⟨point.1, ⟨Nerve.map (completeGuarded base support names rank) point.2.val,
    (congrArg (fun functor => Nerve.map functor point.2.val)
      (SignatureNativeGuardedRankedStationaryCompletion.complete_over source target base support names rank)).trans
      (congrArg (Nerve.map (stationary (source := source) (target := target))) point.2.property)⟩⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (Subtype.ext
    (congrArg (fun functor => Nerve.map functor point.2.val)
      (SignatureNativeGuardedRankedStationaryCompletion.restrict_complete base support names sub))))

theorem lift_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (lift over base support names m).thenMap (ordinal over (stationary (source := source) (target := target)) shape) =
      (ordinal over (original (source := source) (target := target)) shape).thenMap (lift over base support names n) := rfl

theorem lift_projects (length : Nat) : (lift over base support names length).thenMap
    (projection over (stationary (source := source) (target := target)) length) =
      projection over (original (source := source) (target := target)) length := rfl

theorem lift_reads (length : Nat) : (lift over base support names length).thenMap
    (lifted over (stationary (source := source) (target := target)) length) =
      (lifted over (original (source := source) (target := target)) length).thenMap
        ((SignatureNativeGuardedRankedStationaryCompletion.stationaryDiagram (source := source) (target := target) base support names).nerveMap length) := rfl

private theorem chain_marked {length : Nat} (simplex : Nerve.Simplex (Earlier source target) length)
    (marked : ∀ {i j} (edge : (Nerve.ordinal length).Hom i j), old.Marked (simplex.map edge).value) : MarkedChain (chain simplex) := by
  induction length with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨marked _, ?_⟩
    exact ih (Nerve.restrict simplex ⟨Fin.succ, fun h => Nat.succ_le_succ h⟩) (fun step => marked _)

private theorem chain_completion {length : Nat} (simplex : Nerve.Simplex (Earlier source target) length) :
    chain (Nerve.map (stationary (source := source) (target := target)) simplex) = complete source target (chain simplex) := by
  induction length with
  | zero => rfl
  | succ n ih =>
    exact congrArg (SignatureNativeGuardedRoofChoiceChains.Chain.prepend _)
      (ih (Nerve.restrict simplex ⟨Fin.succ, fun h => Nat.succ_le_succ h⟩))

variable (marks : ∀ {X Y : C.Obj} (f : C.Hom X Y), old.Marked (over.map f).value)
  (output : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), old.Marked f →
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)
  (cap : ∀ {X : old.models.Obj} (f : old.models.Hom X source.old),
    old.Marked f → UniformFillers (over := legMap source f) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

private def each {length : Nat} (simplex : Nerve.Simplex C length) : ContractedFibres
    (terminalMap (Assignment.fibreSpace (Nerve.map (stationary (source := source) (target := target)) (Nerve.map over simplex)))) := by
  let start := Nerve.map over simplex
  let oldChain := chain start
  let endRoof := final oldChain
  have relative := completedFills output oldChain (chain_marked start fun arrow => marks (simplex.map arrow))
  have equality := chain_completion start
  let joint := SignatureNativeGuardedStationaryChoices.jointUniform base support source target names cap result endRoof
  let finish := choicesUniform source target ((stationary (source := source) (target := target)).obj endRoof) joint
  exact fibreContracted (Nerve.map (stationary (source := source) (target := target)) start) (equality.symm ▸ relative)
    ((((congrArg final equality).trans (final_complete source target oldChain))).symm ▸ finish)

/-- On a selected category of marked refinements, the actual completed
    projection has the original cubical contractions at every ordinal
    degree. No lifting test is imposed on the omitted strict arrows. -/
def stationaryContracted (length : Nat) : ContractedFibres
    (projection over (stationary (source := source) (target := target)) length) where
  centre := ⟨fun simplex => ⟨simplex, (each over base support names marks output cap result simplex).centre.apply PUnit.unit⟩,
    fun simplex sub => Sigma.ext rfl
      (heq_of_eq ((each over base support names marks output cap result simplex).centre.natural PUnit.unit sub))⟩
  sectionAt _ := rfl
  line point := ⟨point.1, (each over base support names marks output cap result point.1).line point.2⟩
  overLine _ := rfl
  lower point := Sigma.ext rfl (heq_of_eq ((each over base support names marks output cap result point.1).lower point.2))
  upper point := Sigma.ext rfl (heq_of_eq ((each over base support names marks output cap result point.1).upper point.2))
  natural point sub := Sigma.ext rfl (heq_of_eq ((each over base support names marks output cap result point.1).natural point.2 sub))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedChoiceBaseChange
