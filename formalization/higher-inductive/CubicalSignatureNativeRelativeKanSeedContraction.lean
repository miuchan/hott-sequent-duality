import CubicalSignatureNativeKanGraphFactorization

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanSeedContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (ContractedFibres UniformFillers)

universe u

noncomputable section

variable {S T U : Context.{u}} (insert : Map S T) (project : Map T U)
  (fibres : ContractedFibres (insert.thenMap project))

private abbrev centre := fibres.centre.thenMap insert

private theorem section_read {d : Nat} (point : U.At d) : project.apply ((centre insert project fibres).apply point) = point :=
  fibres.sectionAt point

private def ends (side : Bool) : Map T T :=
  if side then Map.identityMap T else project.thenMap (centre insert project fibres)

private theorem ends_over (side : Bool) : (ends insert project fibres side).thenMap project = project := by
  cases side
  · exact Map.equal_of_apply_eq fun point => section_read insert project fibres (project.apply point)
  · rfl

private abbrev request := pathRequest project (constantLine project) (ends insert project fibres) (ends_over insert project fibres)

private def seedPath : Map S (paths T) :=
  (⟨fibres.line, fibres.natural⟩ : Map S (paths S)).thenMap (applyPaths insert)

private theorem seedFits :
    (seedPath insert project fibres).thenMap (relativeEndsMap project) = insert.thenMap (request insert project fibres) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext project
  · exact fibres.overLine point
  · funext side
    cases side
    · exact (insert.natural (fibres.line point) (CubeSub.close false)).trans (congrArg insert.apply (fibres.lower point))
    · exact (insert.natural (fibres.line point) (CubeSub.close true)).trans (congrArg insert.apply (fibres.upper point))

/-- Extend a contraction on the actual graph seed to the whole Kan
    projection while fixing its base and both prescribed endpoints. -/
def extend (lifting : Lifts insert) (kan : Kan Cofibrations.original project) : ContractedFibres project := by
  let result := lifting (relativeEndsMap project) (relativeEndsKan project kan)
    (seedPath insert project fibres) (request insert project fibres) (seedFits insert project fibres)
  let line := Classical.choose result
  let reads := (Classical.choose_spec result).2
  exact {
    centre := centre insert project fibres
    sectionAt := section_read insert project fibres
    line := line.apply
    overLine := fun point => congrArg (fun named => (named.apply point).named) reads
    lower := fun point => congrArg (fun named => (named.apply point).point false) reads
    upper := fun point => congrArg (fun named => (named.apply point).point true) reads
    natural := line.natural }

/-- A uniform seed map and its relative Kan completion have the same
    uniform lifting property over the unchanged target. -/
def uniform (lifting : Lifts insert) (kan : Kan Cofibrations.original project)
    (original : UniformFillers (over := insert.thenMap project) Cofibrations.original) :
    UniformFillers (over := project) Cofibrations.original :=
  (extend insert project original.contractedFibres lifting kan).toUniformFillers kan

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanSeedContraction
