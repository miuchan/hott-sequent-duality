import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeContractedKanCompletion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeKanLeftLifting (completion)
open SignatureNativeUniformNameMotion (LiftsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open BrownMappingPaths (paths endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)

universe u

noncomputable section

variable {A : Context.{u}} (seed : Object A)

private abbrev completed := (free seed).carrier
private abbrev unit := (seedUnit seed).val

/-- The original seed lifts against a uniform cover through its free
    relative Kan completion. -/
theorem unit_lifts_uniform : LiftsUniform (unit seed) :=
  fun over uniform => completion seed over uniform.kan

variable (contract : ContractedFibres seed.project)

private abbrev centre := contract.centre.thenMap (unit seed)

private theorem centre_at {d : Nat} (point : A.At d) :
    (completed seed).project.apply ((centre seed contract).apply point) = point :=
  (congrArg (fun map => map.apply (contract.centre.apply point)) (seedUnit seed).property).trans (contract.sectionAt point)

private def request : Map (completed seed).total (relativeEnds (completed seed).project) where
  apply point := ⟨A.restrict ((completed seed).project.apply point) CubeSub.weaken,
    fun side => if side then point else (centre seed contract).apply ((completed seed).project.apply point),
    fun side => by
      cases side
      · exact (centre_at seed contract _).trans (restrict_weaken_close A _ false).symm
      · exact (restrict_weaken_close A _ true).symm⟩
  natural point sub := RelativeEnds.ext (completed seed).project
    ((restrict_weaken_lift A _ sub).trans
      (congrArg (fun value => A.restrict value CubeSub.weaken) ((completed seed).project.natural point sub)))
    (funext fun side => by
      cases side
      · exact ((centre seed contract).natural _ sub).trans
          (congrArg (centre seed contract).apply ((completed seed).project.natural point sub))
      · rfl)

private def seedLine : Map seed.total (paths (completed seed).total) where
  apply point := (unit seed).apply (contract.line point)
  natural point sub := ((unit seed).natural _ sub.lift).trans (congrArg (unit seed).apply (contract.natural point sub))

private theorem seed_request :
    (seedLine seed contract).thenMap (relativeEndsMap (completed seed).project) =
      (unit seed).thenMap (request seed contract) := by
  apply Map.equal_of_apply_eq
  intro d point
  have projectUnit {e : Nat} (value : seed.total.At e) :=
    congrArg (fun map => map.apply value) (seedUnit seed).property
  apply RelativeEnds.ext (completed seed).project
  · exact (projectUnit (contract.line point)).trans
      ((contract.overLine point).trans (congrArg (fun value => A.restrict value CubeSub.weaken) (projectUnit point).symm))
  · funext side
    cases side
    · exact ((unit seed).natural (contract.line point) (CubeSub.close false)).trans
        ((congrArg (unit seed).apply (contract.lower point)).trans
          (congrArg (centre seed contract).apply (projectUnit point).symm))
    · exact ((unit seed).natural (contract.line point) (CubeSub.close true)).trans
        (congrArg (unit seed).apply (contract.upper point))

/-- Complete the whole contraction of the seed over exactly the same
    base. Both endpoints of the resulting contraction are prescribed
    on the entire completed carrier. -/
def contracted : ContractedFibres (completed seed).project := by
  let over := relativeEndsMap (completed seed).project
  let lifts := completion seed over (relativeEndsKan (completed seed).project (chosenKan seed))
    (seedLine seed contract) (request seed contract) (seed_request seed contract)
  let line := Classical.choose lifts
  have track := (Classical.choose_spec lifts).2
  refine ⟨centre seed contract, centre_at seed contract, line.apply, ?_, ?_, ?_, line.natural⟩
  · intro d point
    exact congrArg (fun map => (map.apply point).named) track
  · intro d point
    exact congrArg (fun map => (map.apply point).point false) track
  · intro d point
    exact congrArg (fun map => (map.apply point).point true) track

/-- The completed map carries uniform lifts for every original face. -/
def uniform : UniformFillers (over := (completed seed).project) Cofibrations.original :=
  (contracted seed contract).toUniformFillers (chosenKan seed)

end

end NatCubical.Glue.Sections.SignatureNativeContractedKanCompletion
