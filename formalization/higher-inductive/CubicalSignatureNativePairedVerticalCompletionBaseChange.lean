import CubicalSignatureNativePairedVerticalBaseChange
import CubicalSignatureNativeSliceFreeAlgebraBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePairedVerticalCompletionBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves first)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativeCompiledVerticalTower (entry)
open SignatureNativeCompiledPairedVerticalTower (index rule firstChart completion generated bounds rawParameter)
open SignatureNativeCompiledPairedVerticalMaps (rawTheory)
open SignatureNativeCompiledAttachmentTower (rawSeed rawCell rawAttached seedLeg cellLeg)
open SignatureNativePairedVerticalBaseChange (signatureChange)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativeSliceFreeAlgebraBaseChange (FreeSeed)
open SignatureNativePathInputRule (clockGuard)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B N : Context.{u}} (X : Model B) (base : Map N (index X))
  {O : OrdinalShape.{u}} {start : O.Index} (noLast : ∀ i, ∃ j, O.before i j) (least : ∀ i, O.atOrBefore start i)

abbrev seed := rawSeed (entry := entry B) X
abbrev pulledSeed := pull base (seed X)
abbrev pulledStage := first (rawTheory N) (pulledSeed X base)

/-- The actual completion in the changed result slice uses the same
    generated arity, with its two paths and original first guard. -/
def pulledCompletion : (history (O := O) (rawTheory N) (pulledStage X base) start).Complete := by
  let system := (history (O := O) (rawTheory N) (pulledStage X base) start).before
  have pointwise : system.cocone.Pointwise :=
    ⟨system.chain.represented, fun _ _ same => (system.chain.inclusion_equal_iff _ _).mp same⟩
  exact SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.completion _ _ start noLast
    ((generated N).preserves (bounds N) system.cocone pointwise)
    (((generated N).restrict (rawParameter N) clockGuard).preserves (bounds N) system.cocone pointwise)

abbrev originalFree : FreeSeed (rawTheory (index X)) (seed X) :=
  FreeSeed.ofFirstCompletion (seed X) least (completion X start noLast)

abbrev newFree : FreeSeed (rawTheory N) (pulledSeed X base) :=
  FreeSeed.ofFirstCompletion (pulledSeed X base) least (pulledCompletion X base noLast)

abbrev pulledFree : FreeSeed (rawTheory N) (pulledSeed X base) :=
  (originalFree X noLast least).pullFree (signatureChange base)

def forward : Move (newFree X base noLast least).algebra.carrier (pulledFree X base noLast least).algebra.carrier :=
  (newFree X base noLast least).forward (pulledFree X base noLast least)

def backward : Move (pulledFree X base noLast least).algebra.carrier (newFree X base noLast least).algebra.carrier :=
  (pulledFree X base noLast least).forward (newFree X base noLast least)

theorem forward_preserves : Preserves (rawTheory N) (newFree X base noLast least).algebra
    (pulledFree X base noLast least).algebra (forward X base noLast least) :=
  (newFree X base noLast least).forward_preserves (pulledFree X base noLast least)

theorem backward_preserves : Preserves (rawTheory N) (pulledFree X base noLast least).algebra
    (newFree X base noLast least).algebra (backward X base noLast least) :=
  (pulledFree X base noLast least).forward_preserves (newFree X base noLast least)

theorem forward_seed : (newFree X base noLast least).unit.thenDo (forward X base noLast least) =
    pullMove base (originalFree X noLast least).unit :=
  (newFree X base noLast least).forward_seed (pulledFree X base noLast least)

theorem backward_seed : (pullMove base (originalFree X noLast least).unit).thenDo (backward X base noLast least) =
    (newFree X base noLast least).unit :=
  (pulledFree X base noLast least).forward_seed (newFree X base noLast least)

/-- The completed paired tower commutes with arbitrary result base
    change by inverse strict algebra maps under the actual seed. -/
def completionIso : Iso (pulledCompletion X base (start := start) noLast).algebra.carrier.total
    (pull base (completion X start noLast).algebra.carrier).total :=
  (newFree X base noLast least).iso (pulledFree X base noLast least)

/-! The compiled seed and cell keep their actual maps in the changed
    completion. The old compiled cell is named by the original chart
    before the inverse input comparison in the changed slice. -/

def compiledInput : Move (pull base (rawCell (rule B) X)) ((rawTheory N).input.obj (pulledSeed X base)) :=
  (pullMove base (firstChart X).cellMove).thenDo ((signatureChange base).input.backward (seed X))

private abbrev originalAttachmentUnit : Move (rawAttached (rule B) X) (completion X start noLast).algebra.carrier :=
  (firstChart X).attachmentUnit least (completion X start noLast)

def attachmentUnit : Move (pull base (rawAttached (rule B) X)) (newFree X base noLast least).algebra.carrier :=
  (pullMove base (originalAttachmentUnit X noLast least)).thenDo (backward X base noLast least)

theorem attachmentUnit_seed :
    (pullMove base (seedLeg (rule B) X)).thenDo (attachmentUnit X base noLast least) = (newFree X base noLast least).unit :=
  (congrArg (fun move => (pullMove base move).thenDo (backward X base noLast least))
    ((firstChart X).attachmentUnit_seed least (completion X start noLast))).trans (backward_seed X base noLast least)

private theorem evaluate_preserved {first next : Algebra (rawTheory N)}
    {S : Object N} (incoming : Move S first.carrier) {f : Move first.carrier next.carrier}
    (keeps : Preserves (rawTheory N) first next f) :
    (first.evaluate incoming).thenDo f = next.evaluate (incoming.thenDo f) :=
  Subtype.ext ((congrArg ((rawTheory N).input.map incoming).val.thenMap keeps).trans
    (congrArg (fun move => move.val.thenMap next.operation.val) ((rawTheory N).input.map_comp incoming f)).symm)

theorem attachmentUnit_cell :
    (pullMove base (cellLeg (rule B) X)).thenDo (attachmentUnit X base noLast least) =
      (compiledInput X base).thenDo ((newFree X base noLast least).algebra.evaluate (newFree X base noLast least).unit) := by
  let chart := signatureChange base
  let original := originalFree X noLast least
  let oldValue := original.algebra.evaluate original.unit
  let comparison := backward X base noLast least
  have named := congrArg (fun move => (pullMove base move).thenDo comparison)
    ((firstChart X).attachmentUnit_cell least (completion X start noLast))
  have pulledInput : (compiledInput X base).thenDo (chart.input.forward (seed X)) = pullMove base (firstChart X).cellMove :=
    congrArg ((pullMove base (firstChart X).cellMove).thenDo) (chart.input.out_into (seed X))
  have restored := congrArg (fun move => (move.thenDo (pullMove base oldValue)).thenDo comparison) pulledInput.symm
  have evaluated := congrArg (fun move => ((compiledInput X base).thenDo move).thenDo comparison)
    (chart.pull_evaluate original.algebra original.unit).symm
  have carries := congrArg (compiledInput X base).thenDo
    (evaluate_preserved (pullMove base original.unit) (backward_preserves X base noLast least))
  have atSeed := congrArg (fun move => (compiledInput X base).thenDo ((newFree X base noLast least).algebra.evaluate move))
    (backward_seed X base noLast least)
  exact named.trans (restored.trans (evaluated.trans (carries.trans atSeed)))

/-- The comparison preserves the original compiled attachment unit in
    the result slice, including its two readbacks above. -/
theorem attachmentUnit_commutes :
    (attachmentUnit X base noLast least).thenDo (forward X base noLast least) =
      pullMove base (originalAttachmentUnit X noLast least) :=
  congrArg ((pullMove base (originalAttachmentUnit X noLast least)).thenDo)
    ((pulledFree X base noLast least).inverse (newFree X base noLast least))

end
end NatCubical.Glue.Sections.SignatureNativePairedVerticalCompletionBaseChange
