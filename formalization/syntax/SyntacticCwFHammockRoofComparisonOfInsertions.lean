import SyntacticCwFHammockDistinguishedFirstStage
import SyntacticCwFHammockDistinguishedStageTransfer
import SyntacticCwFHammockDistinguishedBackwardInsertion
import SyntacticCwFHammockDistinguishedZeroInsertion
import SyntacticCwFHoTTJudgmentalHammockRoofRealization
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)
variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
variable (marked : ∀ {a b : Cocycle (D := C) M.weak X Y}, (move : Cocycle.Refinement M.weak a b) → M.weak move.value)

/-- The Dwyer–Kan assembly for the original roof comparison. All
    boundaries, successor stages and the full comparison are derived
    from the inverses of the fixed-chart backward insertions. -/
def roofInverseOfCharts (charts : ∀ signs, Inverse (eval.functor.map (fillBackward M X Y signs))) :
    Inverse (eval.functor.map (RoofWords.toHammock M M.weak marked (fun _ cover => cover))) :=
  roofInverseOfEntrance M X Y marked eval (roofEntranceInverseOfFirstStage M X Y eval marked
    (boundaryInclusionInverse M X Y eval [.backward] List.mem_cons_self charts)
    (TailFiltration.realizedBoundedOneInclusion M X Y eval
      (fun signs _ has => boundaryInclusionInverse M X Y eval signs has charts)))

/-- It is enough to insert a single backward identity after an
    all-forward prefix. The signed tail may have arbitrary length. -/
def roofInverseOfSingleInsertions
    (one : ∀ before after, .backward ∉ before →
      Inverse (eval.functor.map (insertBackward M X Y before after))) :
    Inverse (eval.functor.map (RoofWords.toHammock M M.weak marked (fun _ cover => cover))) :=
  roofInverseOfCharts M X Y eval marked (realizedFillBackwardOfLeftmost M X Y eval one)

end
end SyntacticCwF.Hammock.DistinguishedColumn

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open Hammock.DistinguishedColumn
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

noncomputable section
variable (X Y : TelescopeContext)

/-- The remaining chart comparisons for the original contextual
    hammock map use exactly its native Kan-completion realization. -/
def contextualWeakRoofInverseOfInsertions
    (one : ∀ before after, .backward ∉ before →
      Inverse (nativeRealization.functor.map (insertBackward contextualMarking X Y before after))) :
    Inverse (nativeRealization.functor.map (weakToHammock X Y)) :=
  roofInverseOfSingleInsertions contextualMarking X Y nativeRealization WeakRoofReplacement.refinement_weak one

theorem contextualAcyclicRoofInverseOfInsertions
    (one : ∀ before after, .backward ∉ before →
      Inverse (nativeRealization.functor.map (insertBackward contextualMarking X Y before after))) :
    Nonempty (Inverse (nativeRealization.functor.map (acyclicToHammock X Y))) :=
  (realizedRoofComparison_iff nativeRealization X Y).mpr ⟨contextualWeakRoofInverseOfInsertions X Y one⟩

/-- The zero-prefix comparison already holds for every signed suffix.
    The only chart hypothesis of the contextual comparison is its
    positive-prefix instance. -/
def contextualWeakRoofInverseOfPositiveInsertions
    (positive : ∀ k (after : List Hammock.Direction),
      Inverse (nativeRealization.functor.map
        (insertBackward contextualMarking X Y (List.replicate (k+1) .forward) after))) :
    Inverse (nativeRealization.functor.map (weakToHammock X Y)) :=
  contextualWeakRoofInverseOfInsertions X Y fun before after forwardOnly => by
    have reads := forwardOnly_eq_replicate before forwardOnly
    cases count : before.length with
    | zero =>
      have empty : before = [] := reads.trans (by rw [count]; rfl)
      subst before
      exact realizedZeroInsertion contextualMarking X Y after
    | succ k =>
      have beforeReads : before = List.replicate (k+1) .forward :=
        reads.trans (congrArg (List.replicate · Hammock.Direction.forward) count)
      exact beforeReads.symm ▸ positive k after

end
end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
