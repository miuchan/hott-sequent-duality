import CubicalSignatureNativeRelativeKanDependentElimination
import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativePrefixCellAttachmentCubes

namespace NatCubical.Glue.Sections.SignatureNativeKanLeftLifting

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativeRelativeKanDependentElimination (total eliminate eliminate_seed eliminate_section)
open SignatureNativeRelativeKanSmallness (Small nativeChart nativeSeedUnit nativeSeedUnit_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

/-- Left lifting against the original chosen Kan maps. The two maps in
    the square and both triangles are the actual presheaf maps. -/
def Lifts {S T : Context.{u}} (inclusion : Map S T) : Prop :=
  ∀ {V W : Context.{u}} (over : Map V W), Kan Cofibrations.original over →
    ∀ (seed : Map S V) (goal : Map T W), seed.thenMap over = inclusion.thenMap goal →
      ∃ chosen : Map T V, inclusion.thenMap chosen = seed ∧ chosen.thenMap over = goal

theorem comp {S T U : Context.{u}} {first : Map S T} {next : Map T U}
    (firstLifts : Lifts first) (nextLifts : Lifts next) : Lifts (first.thenMap next) := by
  intro V W over kan seed goal same
  obtain ⟨middle, atSeed, atMiddle⟩ := firstLifts over kan seed (next.thenMap goal) same
  obtain ⟨chosen, reads, projects⟩ := nextLifts over kan middle goal atMiddle
  exact ⟨chosen, (congrArg first.thenMap reads).trans atSeed, projects⟩

theorem transport {S T U : Context.{u}} {first : Map S T} {next : Map S U}
    (chart : Iso U T) (reads : next.thenMap chart.forward = first) (lifts : Lifts first) : Lifts next := by
  intro V W over kan seed goal same
  have restricted : seed.thenMap over = first.thenMap (chart.backward.thenMap goal) :=
    same.trans (Map.equal_of_apply_eq fun point =>
      (congrArg goal.apply (chart.backward_forward (next.apply point))).symm.trans
        (congrArg (fun map => goal.apply (chart.backward.apply (map.apply point))) reads))
  obtain ⟨chosen, atSeed, atGoal⟩ := lifts over kan seed (chart.backward.thenMap goal) restricted
  exact ⟨chart.forward.thenMap chosen, (congrArg (fun map => map.thenMap chosen) reads).trans atSeed,
    (congrArg chart.forward.thenMap atGoal).trans (Map.equal_of_apply_eq fun point => congrArg goal.apply (chart.backward_forward point))⟩

/-- A relative free Kan completion lifts against a chosen Kan map
    over any prescribed map from its whole completed carrier. -/
theorem completion {A : Context.{u}} (seed : Object A) : Lifts (seedUnit seed).val := by
  intro V W over kan start goal same
  let projection := over.pullbackProjection goal
  let initial : Move seed (total (R := (free seed).carrier) projection) :=
    ⟨⟨fun point => ⟨((seedUnit seed).val.apply point, start.apply point),
      congrArg (fun map => map.apply point) same⟩,
      fun point sub => Subtype.ext (Prod.ext ((seedUnit seed).val.natural point sub) (start.natural point sub))⟩,
      (seedUnit seed).property⟩
  let fib := pullbackKan over goal kan
  let selected := eliminate seed projection fib initial
  let chosen := selected.val.thenMap (over.pullbackForget goal)
  have sectionAt := eliminate_section seed projection fib initial rfl
  refine ⟨chosen, ?_, ?_⟩
  · exact congrArg (fun map => map.thenMap (over.pullbackForget goal)) (eliminate_seed seed projection fib initial)
  · apply Map.equal_of_apply_eq
    intro d point
    have known := (selected.val.apply point).property
    exact known.trans (congrArg goal.apply (congrArg (fun map => map.apply point) sectionAt))

theorem nativeCompletion {A : Context.{u}} (seed : Object A) (smallBase : Small.{u} A) (smallSeed : Small.{u} seed.total) :
    Lifts (nativeSeedUnit seed smallBase smallSeed) :=
  transport (nativeChart seed smallBase smallSeed) (nativeSeedUnit_reads seed smallBase smallSeed) (completion seed)

section Pushout

open SignatureNativePrefixCellAttachment (seed cell glue descend)

variable {S T X : Context.{u}} (inclusion : Map S T) (boundary : Map S X)

theorem pushout (lifts : Lifts inclusion) : Lifts (seed inclusion boundary) := by
  intro V W over kan start goal same
  let cellGoal := (cell inclusion boundary).thenMap goal
  have fits : (boundary.thenMap start).thenMap over = inclusion.thenMap cellGoal :=
    (congrArg boundary.thenMap same).trans (congrArg (fun map => map.thenMap goal) (glue inclusion boundary))
  obtain ⟨added, onGuard, alongGoal⟩ := lifts over kan (boundary.thenMap start) cellGoal fits
  let chosen := descend inclusion boundary start added onGuard.symm
  exact ⟨chosen, rfl, SignatureNativePrefixCellAttachment.ext inclusion boundary same alongGoal⟩

theorem pushoutCell (lifts : Lifts boundary) : Lifts (cell inclusion boundary) := by
  intro V W over kan cap goal same
  let seedGoal := (seed inclusion boundary).thenMap goal
  have fits : (inclusion.thenMap cap).thenMap over = boundary.thenMap seedGoal :=
    (congrArg inclusion.thenMap same).trans (congrArg (fun map => map.thenMap goal) (glue inclusion boundary).symm)
  obtain ⟨retained, onGuard, alongGoal⟩ := lifts over kan (inclusion.thenMap cap) seedGoal fits
  let chosen := descend inclusion boundary retained cap onGuard
  exact ⟨chosen, rfl, SignatureNativePrefixCellAttachment.ext inclusion boundary alongGoal same⟩

end Pushout

section Product

open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixCellAttachment (seed cell)
open SignatureNativePrefixCellAttachmentCubes (productIso parameter_seed parameter_cell)

private def swap (X Y : Context.{u}) : Map (Product X Y) (Product Y X) := ⟨Prod.swap, fun _ _ => rfl⟩

theorem flipTensor {S T : Context.{u}} (inclusion : Map S T) (Q : Context.{u})
    (lifts : Lifts (tensor inclusion (Map.identityMap Q))) : Lifts (tensor (Map.identityMap Q) inclusion) := by
  intro V W over kan cap goal same
  have fits : ((swap S Q).thenMap cap).thenMap over =
      (tensor inclusion (Map.identityMap Q)).thenMap ((swap T Q).thenMap goal) :=
    congrArg (swap S Q).thenMap same
  obtain ⟨chosen, reads, projects⟩ := lifts over kan ((swap S Q).thenMap cap) ((swap T Q).thenMap goal) fits
  exact ⟨(swap Q T).thenMap chosen, congrArg (swap Q S).thenMap reads, congrArg (swap Q T).thenMap projects⟩

private def backwards {A D : Context.{u}} (chart : Iso A D) : Iso D A :=
  ⟨chart.backward, chart.forward, chart.forward_backward, chart.backward_forward⟩

theorem productPushout {S T X : Context.{u}} (inclusion : Map S T) (boundary : Map S X) (Q : Context.{u})
    (lifts : Lifts (tensor inclusion (Map.identityMap Q))) : Lifts (tensor (seed inclusion boundary) (Map.identityMap Q)) :=
  let chart := productIso inclusion boundary Q
  let first := seed (tensor inclusion (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))
  transport (first := first) (next := tensor (seed inclusion boundary) (Map.identityMap Q)) (backwards chart)
    (Map.equal_of_apply_eq fun point => chart.backward_forward (first.apply point))
    (pushout (tensor inclusion (Map.identityMap Q)) (tensor boundary (Map.identityMap Q)) lifts)

theorem productPushoutCell {S T X : Context.{u}} (inclusion : Map S T) (boundary : Map S X) (Q : Context.{u})
    (lifts : Lifts (tensor boundary (Map.identityMap Q))) : Lifts (tensor (cell inclusion boundary) (Map.identityMap Q)) :=
  let chart := productIso inclusion boundary Q
  let first := cell (tensor inclusion (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))
  transport (first := first) (next := tensor (cell inclusion boundary) (Map.identityMap Q)) (backwards chart)
    (Map.equal_of_apply_eq fun point => chart.backward_forward (first.apply point))
    (pushoutCell (tensor inclusion (Map.identityMap Q)) (tensor boundary (Map.identityMap Q)) lifts)

end Product
end
end NatCubical.Glue.Sections.SignatureNativeKanLeftLifting
