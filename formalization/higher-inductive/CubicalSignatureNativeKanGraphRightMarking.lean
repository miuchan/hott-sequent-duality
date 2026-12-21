import CubicalSignatureNativeRelativeKanSeedContraction

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphRightMarking

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit)
open SignatureNativeKanLeftLifting (completion)
open SignatureNativeKanGraphFactorization (Pair graph Total insertSeed factorKan smallTotal nativeRight)
open SignatureNativeSmallKanDisplay (decode namedUniform)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open DependentSum (composedKan)

universe u

noncomputable section

variable {S T A B : Context.{u}} {sourceOver : Map S A} {targetOver : Map T B} {base : Map A B}
  (move : FamilyMap sourceOver targetOver base)

abbrev Matching := base.pullback targetOver

/-- The right matching map keeps the target member and the actual
    source arity, including their original equality over the base. -/
def matching : Map S (Matching (base := base) (targetOver := targetOver)) where
  apply point := ⟨(move.value.apply point, sourceOver.apply point), (move.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (move.value.natural point sub) (sourceOver.natural point sub))

private def pairMatch : Map (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base))
    (Matching (base := base) (targetOver := targetOver)) where
  apply point := ⟨(point.val.2, sourceOver.apply point.val.1), point.property.symm⟩
  natural point sub := Subtype.ext (Prod.ext rfl (sourceOver.natural point.val.1 sub))

private abbrev matchArity := base.pullbackForget targetOver

private def pairChart : Iso (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base))
    (sourceOver.pullback (matchArity (base := base) (targetOver := targetOver))) where
  forward := ⟨fun value => ⟨(pairMatch.apply value, value.val.1), rfl⟩,
    fun value sub => Subtype.ext (Prod.ext (pairMatch.natural value sub) rfl)⟩
  backward := ⟨fun value => ⟨(value.val.2, value.val.1.val.1),
    value.val.1.property.symm.trans (congrArg base.apply value.property.symm)⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward value := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl value.property)) rfl)

private theorem chart_reads :
    (pairChart (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).over pairMatch =
      sourceOver.pullbackProjection (matchArity (base := base) (targetOver := targetOver)) :=
  Map.equal_of_apply_eq fun value => Subtype.ext (Prod.ext rfl value.property)

private def pairKan (sourceKan : Kan Cofibrations.original sourceOver) :
    Kan Cofibrations.original (pairMatch (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) :=
  (pairChart (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).readKan pairMatch
    (chart_reads.symm ▸ pullbackKan sourceOver (matchArity (base := base) (targetOver := targetOver)) sourceKan)

private abbrev seed : Object (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) := ⟨S, graph move⟩
private abbrev project := (free (seed move)).carrier.project

abbrev completedMatching : Map (Total move) (Matching (base := base) (targetOver := targetOver)) :=
  (project move).thenMap pairMatch

private theorem seed_reads : (insertSeed move).thenMap (completedMatching move) = matching move :=
  congrArg (fun name => name.thenMap pairMatch) (seedUnit (seed move)).property

/-- Uniform right matching is inherited from the original marked arrow
    on the same relative graph completion. -/
def rightUniform (sourceKan : Kan Cofibrations.original sourceOver)
    (sourceMark : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := completedMatching move) Cofibrations.original :=
  SignatureNativeRelativeKanSeedContraction.uniform (insertSeed move) (completedMatching move)
    (completion (seed move)) (composedKan (pairKan sourceKan) (chosenKan (seed move))) ((seed_reads move).symm ▸ sourceMark)

private abbrev sourceProject : Map (Total move) A :=
  (project move).thenMap ((targetOver.pullbackProjection (sourceOver.thenMap base)).thenMap sourceOver)

variable (sourceKan : Kan Cofibrations.original sourceOver) (targetKan : Kan Cofibrations.original targetOver)
  (smallSource : Small.{u} S) (smallTarget : Small.{u} T)

private abbrev chart := decode (sourceProject move) (smallTotal move smallSource smallTarget)

private theorem matching_chart : (chart move smallSource smallTarget).value.thenMap (completedMatching move) =
    matching (nativeRight move sourceKan targetKan smallSource smallTarget) :=
  Map.equal_of_apply_eq fun value => Subtype.ext (Prod.ext rfl ((chart move smallSource smallTarget).over value))

/-- The actual small presentation of the graph apex has the same
    original relative matching mark on its preserving right leg. -/
def nativeRightUniform (sourceMark : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := matching (nativeRight move sourceKan targetKan smallSource smallTarget)) Cofibrations.original :=
  matching_chart move sourceKan targetKan smallSource smallTarget ▸
    namedUniform (sourceProject move) (smallTotal move smallSource smallTarget) (completedMatching move)
      (rightUniform move sourceKan sourceMark)

end
end NatCubical.Glue.Sections.SignatureNativeKanGraphRightMarking
