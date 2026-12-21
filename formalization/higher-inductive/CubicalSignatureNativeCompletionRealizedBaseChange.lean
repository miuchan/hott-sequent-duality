import CubicalSignatureCubicalLeftMapsRealization
import CubicalSignatureNativeRelativeKanSmallBaseChange
import CubicalSignatureSimplicialFunctorialSections
import CubicalSignatureSimplicialFunctorialDerivedPullback

namespace NatCubical.Glue.Sections.SignatureNativeCompletionRealizedBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativeRelativeKanBoxBaseChange (pullback pullbackMove)
open SignatureNativeRelativeKanCompletionBaseChange (comparison compare_seed)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureCubicalLeftMapsRealization (relativeCompletionInverse)
open SignatureCubicalElementPushout (elements elementMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFunctorialDerivedPullback (Cospan Change intoResolved_natural resolvedInverse)
open SignatureSimplicialFunctorialSections (name)
open SignatureSimplicialKanHomotopyCategory (complete)

universe u

noncomputable section

private abbrev eval := nativeRealization.functor

private def compareInverse {A B C : Context.{u}} (f : Map A B) (g : Map B C) (h : Map A C)
    (reads : f.thenMap g = h)
    (left : Inverse (eval.map (elementMap f))) (whole : Inverse (eval.map (elementMap h))) :
    Inverse (eval.map (elementMap g)) := by
  let K := SignatureSimplicialKanHomotopyCategory.category
  have square := (K.then_id (eval.map (elementMap h))).trans
    ((congrArg (fun m => eval.map (elementMap m)) reads.symm).trans (eval.map_comp (elementMap f) (elementMap g)))
  exact GuardedCarrierReflection.InvertibleSquare.bottom square left
    ⟨K.id _, K.id_then _, K.id_then _⟩ whole

variable {A B : Context.{u}} (change : Map A B) (seed : Object B)

/-- The original natural comparison along a cubical Kan base change
    is inverted by the actual cube-element realization. -/
def realizedComparison (relative : Kan Cofibrations.original change) :
    Inverse (eval.map (elementMap (comparison change seed).val)) :=
  compareInverse _ _ _ (compare_seed change seed) (relativeCompletionInverse (pullback change seed))
    (SignatureCubicalLeftMapsRealization.realizedInverse _
      (SignatureNativeKanLeftFrobenius.changeSlice change (seedUnit seed) (SignatureNativeKanLeftLifting.completion seed) relative))

open SignatureNativeRelativeKanSmallBaseChange (unit compare unit_left_lifts)

/-- The same result holds for the actual small-family representative
    over the changed base, with its original reindexing charts. -/
def realizedSmallComparison (smallBase : Small.{u} B) (smallSeed : Small.{u} seed.total)
    (relative : Kan Cofibrations.original change) :
    Inverse (eval.map (elementMap (compare change seed smallBase smallSeed).val)) :=
  compareInverse _ _ _
    (SignatureNativeRelativeKanSmallBaseChange.compare_seed change seed smallBase smallSeed)
    (relativeCompletionInverse (pullback change seed))
    (SignatureCubicalLeftMapsRealization.realizedInverse _ (unit_left_lifts change seed smallBase smallSeed relative))

section Derived

variable {R : Context.{u}} (input : Map R B)

def before : Cospan.{u+1} :=
  ⟨elements seed.total, elements B, elements R, elementMap seed.project, elementMap input⟩

def after : Cospan.{u+1} :=
  ⟨elements (free seed).carrier.total, elements B, elements R, elementMap (free seed).carrier.project, elementMap input⟩

def replaceResult : Change (before seed input) (after seed input) :=
  ⟨elementMap (seedUnit seed).val, Simplicial.Map.identity _, Simplicial.Map.identity _,
    congrArg elementMap (seedUnit seed).property, rfl⟩

/-- The same original completion can be used on a resolved result for
    any argument map, without requiring a Kan operation on that map. -/
def realizedResolvedComparison :
    Inverse (eval.map (SignatureSimplicialFunctorialDerivedPullback.resolvedMap (replaceResult seed input))) :=
  resolvedInverse (replaceResult seed input) (relativeCompletionInverse seed)
    (nativeRealization.strictInverse (Simplicial.Map.identity (elements B)) (Simplicial.Map.identity _) rfl rfl)
    (nativeRealization.strictInverse (Simplicial.Map.identity (elements R)) (Simplicial.Map.identity _) rfl rfl)

variable {G : Context.{u}} (guard : Map G R) (value : Map G seed.total)
  (over : value.thenMap seed.project = guard.thenMap input)

include over in
private theorem moved_value :
    (value.thenMap (seedUnit seed).val).thenMap (free seed).carrier.project = guard.thenMap input :=
  (congrArg value.thenMap (seedUnit seed).property).trans over

/-- Completion of the result preserves the entire original guarded
    section after its transport to the resolved argument display. -/
theorem namedValue_natural :
    (name (before seed input) (elementMap guard) (elementMap value) (congrArg elementMap over)).thenMap
        (SignatureSimplicialFunctorialDerivedPullback.resolvedMap (replaceResult seed input)) =
      name (after seed input) (elementMap guard) (elementMap (value.thenMap (seedUnit seed).val))
        (congrArg elementMap (moved_value seed input guard value over)) := by
  let newValue := elementMap (value.thenMap (seedUnit seed).val)
  have commute :=
    SignatureSimplicialFunctorialSections.name_natural (before seed input)
      (elementMap guard) (elementMap value) (congrArg elementMap over) (replaceResult seed input)
      (Simplicial.Map.identity (elements G)) (elementMap guard) newValue
      (congrArg elementMap (moved_value seed input guard value over)) rfl rfl
  exact commute.trans (congrArg (·.thenMap (name (after seed input) (elementMap guard) newValue
    (congrArg elementMap (moved_value seed input guard value over))))
    (SignatureSimplicialFunctorialHornCompletion.strictCompletion.map_id (elements G)))

end Derived
end
end NatCubical.Glue.Sections.SignatureNativeCompletionRealizedBaseChange
