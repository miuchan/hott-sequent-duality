import CubicalSignatureNativeRelativeCompletionMarkedFactor

namespace NatCubical.Glue.Sections.SignatureNativeRelativeCompletionContractedFactor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts completion)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (ContractedFibres UniformFillers)

universe u

noncomputable section

variable {S A T : Context.{u}} (read : Map S A) (includeName : Map A T)

private abbrev seed : Object T := ⟨S, read.thenMap includeName⟩
private abbrev completed := (free (seed read includeName)).carrier
private abbrev unit := (seedUnit (seed read includeName)).val

variable (fibres : ContractedFibres read) (lifting : Lifts includeName)

include lifting in
private theorem sectionExists :
    ∃ sectionMap : Map T (completed read includeName).total,
      includeName.thenMap sectionMap = fibres.centre.thenMap (unit read includeName) ∧
      sectionMap.thenMap (completed read includeName).project = Map.identityMap T := by
  apply lifting (completed read includeName).project (chosenKan (seed read includeName))
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (fibres.centre.apply point)) (seedUnit (seed read includeName)).property).trans
    (congrArg includeName.apply (fibres.sectionAt point))

private def centre := Classical.choose (sectionExists read includeName fibres lifting)

private theorem centre_reads : includeName.thenMap (centre read includeName fibres lifting) =
    fibres.centre.thenMap (unit read includeName) :=
  (Classical.choose_spec (sectionExists read includeName fibres lifting)).1

private theorem centre_projects : (centre read includeName fibres lifting).thenMap (completed read includeName).project =
    Map.identityMap T :=
  (Classical.choose_spec (sectionExists read includeName fibres lifting)).2

private def ends (side : Bool) : Map (completed read includeName).total (completed read includeName).total :=
  if side then Map.identityMap _ else (completed read includeName).project.thenMap (centre read includeName fibres lifting)

private theorem ends_over (side : Bool) : (ends read includeName fibres lifting side).thenMap
    (completed read includeName).project = (completed read includeName).project := by
  cases side
  · exact congrArg (completed read includeName).project.thenMap (centre_projects read includeName fibres lifting)
  · rfl

private abbrev request := pathRequest (completed read includeName).project (constantLine (completed read includeName).project)
  (ends read includeName fibres lifting) (ends_over read includeName fibres lifting)

private def seedLine : Map S (paths (completed read includeName).total) where
  apply point := (unit read includeName).apply (fibres.line point)
  natural point sub := ((unit read includeName).natural _ sub.lift).trans
    (congrArg (unit read includeName).apply (fibres.natural point sub))

private theorem seed_request : (seedLine read includeName fibres).thenMap (relativeEndsMap (completed read includeName).project) =
    (unit read includeName).thenMap (request read includeName fibres lifting) := by
  apply Map.equal_of_apply_eq
  intro d point
  let unitReads {e : Nat} (value : S.At e) :=
    congrArg (fun map => map.apply value) (seedUnit (seed read includeName)).property
  apply RelativeEnds.ext (completed read includeName).project
  · exact (unitReads (fibres.line point)).trans ((congrArg includeName.apply (fibres.overLine point)).trans
      ((includeName.natural (read.apply point) CubeSub.weaken).symm.trans
        (congrArg (fun value => T.restrict value CubeSub.weaken) (unitReads point).symm)))
  · funext side
    have face := (unit read includeName).natural (fibres.line point) (CubeSub.close side)
    cases side
    · exact face.trans ((congrArg (unit read includeName).apply (fibres.lower point)).trans
        ((congrArg (fun map => map.apply (read.apply point)) (centre_reads read includeName fibres lifting)).symm.trans
          (congrArg (centre read includeName fibres lifting).apply (unitReads point).symm)))
    · exact face.trans (congrArg (unit read includeName).apply (fibres.upper point))

/-- A raw map with cubically contracted fibres followed by an original
    left-lifting map has a relative free Kan completion with uniformly
    contractible fibres. The lift of the contraction prescribes the
    two actual endpoints throughout the completion. -/
def contracted : ContractedFibres (completed read includeName).project := by
  let over := relativeEndsMap (completed read includeName).project
  let witnesses := completion (seed read includeName) over
    (relativeEndsKan (completed read includeName).project (chosenKan (seed read includeName)))
    (seedLine read includeName fibres) (request read includeName fibres lifting) (seed_request read includeName fibres lifting)
  let line := Classical.choose witnesses
  have atEnds := (Classical.choose_spec witnesses).2
  exact {
    centre := centre read includeName fibres lifting
    sectionAt := fun point => congrArg (fun map => map.apply point) (centre_projects read includeName fibres lifting)
    line := line.apply
    overLine := fun point => congrArg (fun map => (map.apply point).named) atEnds
    lower := fun point => congrArg (fun map => (map.apply point).point false) atEnds
    upper := fun point => congrArg (fun map => (map.apply point).point true) atEnds
    natural := line.natural }

def uniform : UniformFillers (over := (completed read includeName).project) Cofibrations.original :=
  (contracted read includeName fibres lifting).toUniformFillers (chosenKan (seed read includeName))

end
end NatCubical.Glue.Sections.SignatureNativeRelativeCompletionContractedFactor
