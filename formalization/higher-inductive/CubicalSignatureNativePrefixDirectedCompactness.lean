import CubicalSignatureNativePrefixDirectedSlice

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice

open BoundSides (CubeSub)
open PrincipalMatching (DirectedStages)

universe z u v w x

/-- The actual generalized cubes of a probing presheaf, in all degrees. -/
abbrev ProbeCubes (Q : Presheaf.{v}) := (d : Nat) × Q.At d

/-- A single naturality obligation for a map from the probing presheaf. -/
structure ProbeRestriction (Q : Presheaf.{v}) where
  dimension : Nat
  point : Q.At dimension
  restricted : Nat
  substitution : CubeSub dimension restricted

namespace Chain

variable {stages : DirectedStages.{z}} (chain : Chain.{z,u} stages) {Q : Presheaf.{v}}

private theorem represented_restriction {a : stages.Stage} (map : Map Q chain.colimit)
    (original : ∀ p : ProbeCubes Q, (chain.stage a).At p.1)
    (reads : ∀ p : ProbeCubes Q, (chain.inclusion a).apply (original p) = map.apply p.2)
    (edge : ProbeRestriction Q) :
    (chain.inclusion a).apply ((chain.stage a).restrict (original ⟨_, edge.point⟩) edge.substitution) =
      (chain.inclusion a).apply (original ⟨_, Q.restrict edge.point edge.substitution⟩) := by
  rw [← (chain.inclusion a).natural, reads, map.natural, reads]

/-- A whole presheaf map factors through one stage if the stage order can
    collect both its chosen cube representatives and their restriction equations. -/
theorem factor_map_bounded (cubes : stages.HasCommonBound (ProbeCubes Q))
    (restrictions : stages.HasCommonBound (ProbeRestriction Q)) (map : Map Q chain.colimit) :
    ∃ a, ∃ localMap : Map Q (chain.stage a), localMap.thenMap (chain.inclusion a) = map := by
  obtain ⟨a, original, reads⟩ := chain.representatives cubes Sigma.fst fun p => map.apply p.2
  obtain ⟨b, first, _, coherent⟩ := chain.equal_bounded restrictions ProbeRestriction.restricted
    (fun edge => (chain.stage a).restrict (original ⟨_, edge.point⟩) edge.substitution)
    (fun edge => original ⟨_, Q.restrict edge.point edge.substitution⟩)
    (chain.represented_restriction map original reads)
  let localMap : Map Q (chain.stage b) :=
    ⟨fun point => (chain.advance first).apply (original ⟨_, point⟩), fun point sub =>
      ((chain.advance first).natural (original ⟨_, point⟩) sub).trans (coherent ⟨_, point, _, sub⟩)⟩
  refine ⟨b, localMap, Map.equal_of_apply_eq fun point => ?_⟩
  exact (congrArg (fun part => part.apply (original ⟨_, point⟩)) (chain.inclusion_advance first)).trans
    (reads ⟨_, point⟩)

/-- For monic transitions, cube representatives at one stage satisfy all
    restriction equations already at that same stage. -/
theorem factor_map_monic (cubes : stages.HasCommonBound (ProbeCubes Q))
    (monic : ∀ {a b} (step : stages.reaches a b) (d : Nat), Function.Injective (@(chain.advance step).apply d))
    (map : Map Q chain.colimit) :
    ∃ a, ∃ localMap : Map Q (chain.stage a), localMap.thenMap (chain.inclusion a) = map := by
  obtain ⟨a, original, reads⟩ := chain.representatives cubes Sigma.fst fun p => map.apply p.2
  let localMap : Map Q (chain.stage a) :=
    ⟨fun point => original ⟨_, point⟩, fun point sub =>
      chain.inclusion_mono monic a _ (chain.represented_restriction map original reads ⟨_, point, _, sub⟩)⟩
  exact ⟨a, localMap, Map.equal_of_apply_eq fun point => reads ⟨_, point⟩⟩

/-- Equal maps into the colimit already agree as whole presheaf maps at
    one common stage when their source cubes have bounded support. -/
theorem map_equal_bounded (cubes : stages.HasCommonBound (ProbeCubes Q)) {a b : stages.Stage}
    (first : Map Q (chain.stage a)) (next : Map Q (chain.stage b))
    (same : first.thenMap (chain.inclusion a) = next.thenMap (chain.inclusion b)) :
    ∃ c, ∃ fromFirst : stages.reaches a c, ∃ fromNext : stages.reaches b c,
      first.thenMap (chain.advance fromFirst) = next.thenMap (chain.advance fromNext) := by
  obtain ⟨c, fromFirst, fromNext, agrees⟩ := chain.equal_bounded cubes Sigma.fst
    (fun p => first.apply p.2) (fun p => next.apply p.2) (fun p => congrArg (fun map => map.apply p.2) same)
  exact ⟨c, fromFirst, fromNext, Map.equal_of_apply_eq fun point => agrees ⟨_, point⟩⟩

end Chain

namespace Over

variable {stages : DirectedStages.{z}} {chain : Chain.{z,u} stages}
variable {A : Presheaf.{v}} (source : Over chain A)
variable {Q : Presheaf.{w}} {B : Presheaf.{x}} {projection : Map Q B} {change : Map B A}

private theorem factor_family_of_map (map : FamilyMap projection source.projection change)
    (a : stages.Stage) (localMap : Map Q (chain.stage a))
    (equal : localMap.thenMap (chain.inclusion a) = map.value) :
    ∃ localFamily : FamilyMap projection (source.project a) change,
      localFamily.value.thenMap (chain.inclusion a) = map.value := by
  refine ⟨⟨localMap, fun point => ?_⟩, equal⟩
  exact ((source.includeStage a).over (localMap.apply point)).symm.trans
    ((congrArg (fun part => source.projection.apply (part.apply point)) equal).trans (map.over point))

/-- The transition from a probing family to a slice colimit can be read
    as an actual family map at one stage, with the same base change. -/
theorem factor_family_bounded (cubes : stages.HasCommonBound (ProbeCubes Q))
    (restrictions : stages.HasCommonBound (ProbeRestriction Q))
    (map : FamilyMap projection source.projection change) :
    ∃ a, ∃ localFamily : FamilyMap projection (source.project a) change,
      localFamily.value.thenMap (chain.inclusion a) = map.value := by
  obtain ⟨a, localMap, equal⟩ := chain.factor_map_bounded cubes restrictions map.value
  exact ⟨a, source.factor_family_of_map map a localMap equal⟩

theorem factor_family_monic (cubes : stages.HasCommonBound (ProbeCubes Q))
    (monic : ∀ {a b} (step : stages.reaches a b) (d : Nat), Function.Injective (@(chain.advance step).apply d))
    (map : FamilyMap projection source.projection change) :
    ∃ a, ∃ localFamily : FamilyMap projection (source.project a) change,
      localFamily.value.thenMap (chain.inclusion a) = map.value := by
  obtain ⟨a, localMap, equal⟩ := chain.factor_map_monic cubes monic map.value
  exact ⟨a, source.factor_family_of_map map a localMap equal⟩

end Over

end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice
