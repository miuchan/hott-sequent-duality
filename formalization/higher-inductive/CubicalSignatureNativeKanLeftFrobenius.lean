import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeVerticalSliceAdjunction
import CubicalSignatureNativeRelativeKanCompletionBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeKanLeftFrobenius

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativeVerticalSliceAdjunction (push curry uncurry uncurry_curry uncurry_pre)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {S T A : Context.{u}} (inclusion : Map S T) (base : Map A T)

private abbrev source : Object T := ⟨S, inclusion⟩
private abbrev terminal (T : Context.{u}) : Object T := ⟨T, Map.identityMap T⟩
private abbrev arrow : Move (source inclusion) (terminal T) := ⟨inclusion, rfl⟩

private def diagonal : Map A (pull base (terminal T)).total :=
  ⟨fun point => ⟨(point, base.apply point), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (base.natural point sub))⟩

private theorem diagonal_reads :
    (inclusion.pullbackProjection base).thenMap (diagonal base) =
      (pullMove base (arrow inclusion)).val :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl point.property.symm)

/-- Original-face left lifting is stable under pullback along an
    original-face Kan map. Transposition uses the actual dependent
    product and retains the prescribed map on the full pulled seed. -/
theorem pullback (left : Lifts inclusion) (baseKan : Kan Cofibrations.original base) :
    Lifts (inclusion.pullbackProjection base) := by
  intro V W over kan cap goal faces
  let lifted : Object A := ⟨over.pullback goal, over.pullbackProjection goal⟩
  let liftedKan := pullbackKan over goal kan
  let first : Move (pull base (source inclusion)) lifted :=
    ⟨⟨fun point => ⟨(point.val.1, cap.apply point), congrArg (fun map => map.apply point) faces⟩,
      fun point sub => Subtype.ext (Prod.ext rfl (cap.natural point sub))⟩, rfl⟩
  let lower := curry base first
  obtain ⟨chosen, reads, projects⟩ := left (push base lifted).project
    (DependentProduct.kan baseKan liftedKan) lower.val (Map.identityMap T) lower.property
  let named : Move (terminal T) (push base lifted) := ⟨chosen, projects⟩
  let extension := uncurry base named
  have pastSeed : (arrow inclusion).thenDo named = lower := Subtype.ext reads
  have alongSeed : (pullMove base (arrow inclusion)).thenDo extension = first :=
    (uncurry_pre base (arrow inclusion) named).symm.trans
      ((congrArg (uncurry base) pastSeed).trans (uncurry_curry base first))
  let answer := ((diagonal base).thenMap extension.val).thenMap (over.pullbackForget goal)
  refine ⟨answer, ?_, ?_⟩
  · have fixed := (congrArg (fun m => m.thenMap extension.val) (diagonal_reads inclusion base)).trans
      (congrArg Subtype.val alongSeed)
    exact congrArg (fun m => m.thenMap (over.pullbackForget goal)) fixed
  · apply Map.equal_of_apply_eq
    intro d point
    let value := extension.val.apply ((diagonal base).apply point)
    exact value.property.trans
      (congrArg goal.apply (congrArg (fun m => m.apply ((diagonal base).apply point)) extension.property))

/-- Transport left lifting across the two exact carrier charts. -/
theorem of_square {S T V W : Context.{u}} (first : Map S T) (target : Map V W)
    (domain : Iso S V) (codomain : Iso T W)
    (reads : domain.forward.thenMap target = first.thenMap codomain.forward)
    (lifts : Lifts first) : Lifts target := by
  intro E Q over kan cap goal same
  have fits : (domain.forward.thenMap cap).thenMap over =
      first.thenMap (codomain.forward.thenMap goal) :=
    (congrArg domain.forward.thenMap same).trans (congrArg (fun m => m.thenMap goal) reads)
  obtain ⟨selected, atCap, atGoal⟩ := lifts over kan (domain.forward.thenMap cap) (codomain.forward.thenMap goal) fits
  let answer := codomain.backward.thenMap selected
  have middle : target.thenMap codomain.backward = domain.backward.thenMap first := by
    apply Map.equal_of_apply_eq
    intro d point
    have step := congrArg (fun m => codomain.backward.apply (m.apply (domain.backward.apply point))) reads
    exact ((congrArg (fun x => codomain.backward.apply (target.apply x)) (domain.forward_backward point)).symm.trans step).trans
      (codomain.backward_forward (first.apply (domain.backward.apply point)))
  refine ⟨answer, ?_, ?_⟩
  · exact (congrArg (fun m => m.thenMap selected) middle).trans
      ((congrArg domain.backward.thenMap atCap).trans
        (Map.equal_of_apply_eq fun point => congrArg cap.apply (domain.forward_backward point)))
  · exact (congrArg codomain.backward.thenMap atGoal).trans
      (Map.equal_of_apply_eq fun point => congrArg goal.apply (codomain.forward_backward point))

/-- An exact carrier isomorphism lifts against every original Kan map. -/
theorem of_iso {S T : Context.{u}} (chart : Iso S T) : Lifts chart.forward := by
  intro V W over kan cap goal same
  refine ⟨chart.backward.thenMap cap, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point => congrArg cap.apply (chart.backward_forward point)
  · exact (congrArg chart.backward.thenMap same).trans
      (Map.equal_of_apply_eq fun point => congrArg goal.apply (chart.forward_backward point))

private def flipPullback : Iso (inclusion.pullback base) (base.pullback inclusion) where
  forward := ⟨fun point => ⟨point.val.swap, point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨point.val.swap, point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The same pullback using the other order of the literal coordinates. -/
theorem pullbackForget (left : Lifts inclusion) (baseKan : Kan Cofibrations.original base) :
    Lifts (base.pullbackForget inclusion) :=
  of_square (inclusion.pullbackProjection base) (base.pullbackForget inclusion) (flipPullback inclusion base)
    ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩ rfl (pullback inclusion base left baseKan)

section Slice

open SignatureNativeRelativeKanBoxBaseChange (pullbackMove)
open SignatureNativeRelativeKanCompletionBaseChange (overTarget sourceIso targetIso pullbackMove_chart)

variable {A B : Context.{u}} (change : Map A B) {X Y : Object B} (move : Move X Y)

/-- Change the original result slice along a chosen Kan map. -/
theorem changeSlice (left : Lifts move.val) (relative : Kan Cofibrations.original change) :
    Lifts (pullbackMove change move).val := by
  let chart := sourceIso change move
  let target := targetIso change Y
  let raw := (overTarget change Y).pullbackForget move.val
  have projectionKan : Kan Cofibrations.original (overTarget change Y) := pullbackKan change Y.project relative
  let reversed : Iso _ _ := chart.symm
  have fits : reversed.forward.thenMap (pullbackMove change move).val = raw.thenMap target.forward := by
    refine (congrArg reversed.forward.thenMap (pullbackMove_chart change move).symm).trans ?_
    exact Map.equal_of_apply_eq fun point =>
      congrArg (fun x => target.forward.apply (raw.apply x)) (chart.forward_backward point)
  have lifted : Lifts raw := pullbackForget move.val (overTarget change Y) left projectionKan
  intro V W over kan cap goal same
  exact of_square raw (pullbackMove change move).val reversed target fits lifted over kan cap goal same

end Slice

end
end NatCubical.Glue.Sections.SignatureNativeKanLeftFrobenius
