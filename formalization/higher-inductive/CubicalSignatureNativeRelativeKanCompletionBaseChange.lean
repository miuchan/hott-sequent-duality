import CubicalSignatureNativeRelativeKanBoxBaseChange
import CubicalSignatureNativeRelativeKanCompletionWeak
import CubicalSignatureNativePrefixCompatibleTestArity

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletionBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanBoxAlgebras (algebra readChoices read_algebra preserved_fill)
open SignatureNativeRelativeKanBoxBaseChange (pullback pullbackMove pullbackMove_comp choices preserves_fillers)
open SignatureNativeRelativeKanBoxSignature (signature)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map)
open SignatureNativeRelativeKanCompletion (free chosen seedUnit seedUnit_weak lift lift_seed lift_filler lift_preserves lift_unique)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws pull_weak)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A B : Context.{u}} (change : Map A B) (seed : Object B)

private abbrev target := algebra (choices change (chosen seed))

/-- Complete after pulling back the original seed, then map to the
pulled-back completion by its actual chosen whole fillers. -/
def comparison : Move (free (pullback change seed)).carrier (pullback change (free seed).carrier) :=
  lift (pullback change seed) (target := target change seed) (pullbackMove change (seedUnit seed))

theorem compare_seed : (seedUnit (pullback change seed)).val.thenMap (comparison change seed).val =
    (pullbackMove change (seedUnit seed)).val :=
  lift_seed (pullback change seed) (target := target change seed) (pullbackMove change (seedUnit seed))

theorem compare_filler {d : Nat} (box : (boxes (free (pullback change seed)).carrier).At d) :
    (comparison change seed).val.apply ((chosen (pullback change seed)).fill.apply box) =
      (choices change (chosen seed)).fill.apply ((SignatureNativeRelativeKanBoxArity.map (comparison change seed)).apply box) :=
  (lift_filler (pullback change seed) (target := target change seed) (pullbackMove change (seedUnit seed)) box).trans
    (congrArg (fun map => map.apply ((SignatureNativeRelativeKanBoxArity.map (comparison change seed)).apply box))
      (read_algebra (choices change (chosen seed))))

section Naturality

open SignatureNativeRelativeKanBoxAlgebras (Choices)

private theorem preserves_of_fillers {X Y : Object A} {source : Choices X} {target : Choices Y} (move : Move X Y)
    (keeps : ∀ {d : Nat} (box : (boxes X).At d), move.val.apply (source.fill.apply box) =
      target.fill.apply ((SignatureNativeRelativeKanBoxArity.map move).apply box)) :
    Preserves (signature A) (algebra source) (algebra target) move :=
  Map.equal_of_apply_eq fun point =>
    (evaluateCube_map move.val (source.fill.apply point.1) point.2.down).trans
      (congrArg (fun value => evaluateCube Y.total value point.2.down) (keeps point.1))

private theorem preserves_comp {X Y Z : Algebra (signature A)}
    (f : Move X.carrier Y.carrier) (g : Move Y.carrier Z.carrier)
    (first : Preserves (signature A) X Y f) (second : Preserves (signature A) Y Z g) :
    Preserves (signature A) X Z (f.thenDo g) := by
  change X.operation.val.thenMap (f.val.thenMap g.val) =
    ((signature A).input.map (f.thenDo g)).val.thenMap Z.operation.val
  exact (congrArg (fun map => map.thenMap g.val) first).trans
    ((congrArg ((signature A).input.map f).val.thenMap second).trans
      (congrArg (fun map => map.val.thenMap Z.operation.val) ((signature A).input.map_comp f g)).symm)

private theorem pullback_preserves {X Y : Algebra (signature B)} (move : Move X.carrier Y.carrier)
    (keeps : Preserves (signature B) X Y move) :
    Preserves (signature A) (algebra (choices change (readChoices X))) (algebra (choices change (readChoices Y)))
      (pullbackMove change move) :=
  preserves_of_fillers (pullbackMove change move) (preserves_fillers change move (readChoices X) (preserved_fill move keeps))

variable {X Y : Object B} (move : Move X Y)

/-- Map the chosen completion by extending the actual map on its seed. -/
def onCompletion : Move (free X).carrier (free Y).carrier :=
  lift X (target := free Y) (move.thenDo (seedUnit Y))

theorem onCompletion_seed : (seedUnit X).val.thenMap (onCompletion move).val = (move.thenDo (seedUnit Y)).val :=
  lift_seed X (target := free Y) (move.thenDo (seedUnit Y))

theorem onCompletion_preserves : Preserves (signature B) (free X) (free Y) (onCompletion move) :=
  lift_preserves X (target := free Y) (move.thenDo (seedUnit Y))

set_option maxHeartbeats 1000000 in
/-- The canonical base-change comparison is natural in the original
seed, with strict preservation of the two actual seed squares. -/
theorem comparison_natural : (onCompletion (pullbackMove change move)).thenDo (comparison change Y) =
    (comparison change X).thenDo (pullbackMove change (onCompletion move)) := by
  let pulled := pullback change X
  let goal := target change Y
  let left : Move (free pulled).carrier goal.carrier :=
    (onCompletion (pullbackMove change move)).thenDo (comparison change Y)
  let right : Move (free pulled).carrier goal.carrier :=
    (comparison change X).thenDo (pullbackMove change (onCompletion move))
  let incoming : Move pulled goal.carrier := pullbackMove change (move.thenDo (seedUnit Y))
  have leftPreserves : Preserves (signature A) (free pulled) goal left :=
    preserves_comp (X := free pulled) (Y := free (pullback change Y)) (Z := goal)
      (onCompletion (pullbackMove change move)) (comparison change Y) (onCompletion_preserves (pullbackMove change move))
      (lift_preserves (pullback change Y) (target := goal) (pullbackMove change (seedUnit Y)))
  have rightPreserves : Preserves (signature A) (free pulled) goal right :=
    preserves_comp (X := free pulled) (Y := target change X) (Z := goal)
      (comparison change X) (pullbackMove change (onCompletion move))
      (lift_preserves pulled (target := target change X) (pullbackMove change (seedUnit X)))
      (pullback_preserves change (onCompletion move) (onCompletion_preserves move))
  have leftSeed : (seedUnit pulled).val.thenMap left.val = incoming.val :=
    (congrArg (fun map => map.thenMap (comparison change Y).val) (onCompletion_seed (pullbackMove change move))).trans
      ((congrArg (pullbackMove change move).val.thenMap (compare_seed change Y)).trans
        (congrArg Subtype.val (pullbackMove_comp change move (seedUnit Y))).symm)
  have rightSeed : (seedUnit pulled).val.thenMap right.val = incoming.val :=
    (congrArg (fun map => map.thenMap (pullbackMove change (onCompletion move)).val) (compare_seed change X)).trans
      ((congrArg Subtype.val (pullbackMove_comp change (seedUnit X) (onCompletion move))).symm.trans
        (congrArg (fun map => (pullbackMove change map).val) (Subtype.ext (onCompletion_seed move))))
  exact (lift_unique pulled (target := goal) incoming left leftPreserves leftSeed).trans
    (lift_unique pulled (target := goal) incoming right rightPreserves rightSeed).symm

end Naturality

section PullbackWeak

variable {X Y : Object B} (move : Move X Y)

abbrev overTarget (Y : Object B) := change.pullbackProjection Y.project

/-- The incoming literal pullback retains the original source and the new parameter. -/
def sourceIso : Iso (pullback change X).total ((overTarget change Y).pullback move.val) where
  forward := ⟨fun point => ⟨(point.val.2, ⟨(move.val.apply point.val.2, point.val.1),
      point.property.symm.trans (congrArg (fun map => map.apply point.val.2) move.property).symm⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (move.val.natural point.val.2 sub) rfl)))⟩
  backward := ⟨fun point => ⟨(point.val.2.val.2, point.val.1),
      (congrArg (fun map => map.apply point.val.1) move.property).symm.trans
        ((congrArg Y.project.apply point.property).symm.trans point.val.2.property.symm)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))

/-- Exchange the two coordinates of the literal target pullback. -/
def targetIso (Y : Object B) : Iso (change.pullback Y.project) (pullback change Y).total where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

theorem pullbackMove_chart :
    (((sourceIso change move).forward.thenMap ((overTarget change Y).pullbackForget move.val)).thenMap
      (targetIso change Y).forward) = (pullbackMove change move).val :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

theorem iso_weak {U V : Context.{u}} {test : Tests.{u}} (clock : Laws test) (chart : Iso U V) :
    test.weak chart.forward := by
  have left : chart.forward.thenMap chart.backward = Map.identityMap U :=
    Map.equal_of_apply_eq fun point => chart.backward_forward point
  have right : chart.backward.thenMap chart.forward = Map.identityMap V :=
    Map.equal_of_apply_eq fun point => chart.forward_backward point
  exact clock.inverseWeak chart.forward chart.backward (left.symm ▸ clock.identity U) (right.symm ▸ clock.identity V)

/-- The underlying map of a change of slice is literally the pullback
of the old arrow along the base-changed parameter projection. -/
theorem pullbackMove_weak {test : Tests.{u}} (clock : Laws test) (proper : RightProper test)
    (relative : test.relative change) (weak : test.weak move.val) : test.weak (pullbackMove change move).val := by
  let first := (sourceIso change move).forward
  let middle := (overTarget change Y).pullbackForget move.val
  let last := (targetIso change Y).forward
  have fibre : test.relative (overTarget change Y) := proper.baseFib change Y.project relative
  have pulls : test.weak middle := proper.baseWeak (overTarget change Y) move.val fibre weak
  exact (pullbackMove_chart change move) ▸ proper.compose _ last (proper.compose first middle (iso_weak clock (sourceIso change move)) pulls)
    (iso_weak clock (targetIso change Y))

end PullbackWeak

/-- Along a relative test fibration, the comparison between completing
then pulling back and pulling back then completing is weak. Its seed
identity and its preservation of whole fillers remain strict. -/
theorem comparison_weak {test : Tests.{u}} (clock : Laws test) (proper : RightProper test)
    (weakLaws : WeakLaws (fun {_ _} map => test.weak map)) (relative : test.relative change) :
    test.weak (comparison change seed).val :=
  weakLaws.step.cancelLeft _ _ (seedUnit_weak clock weakLaws (pullback change seed))
    ((compare_seed change seed).symm ▸ pullbackMove_weak change (seedUnit seed) clock proper relative
      (seedUnit_weak clock weakLaws seed))

/-- Between relative test-fibrant carriers the seed equivalence pulls
back along an arbitrary map by the genuine relative inverse homotopy. -/
theorem comparison_weak_of_fibrant {test : Tests.{u}} (clock : Laws test)
    (weakLaws : WeakLaws (fun {_ _} map => test.weak map)) (old : test.relative seed.project)
    (completed : test.relative (free seed).carrier.project) : test.weak (comparison change seed).val := by
  have pulled : test.weak (pullbackMove change (seedUnit seed)).val :=
    pull_weak clock (seedUnit seed) old completed (seedUnit_weak clock weakLaws seed) change
  exact weakLaws.step.cancelLeft _ _ (seedUnit_weak clock weakLaws (pullback change seed))
    ((compare_seed change seed).symm ▸ pulled)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletionBaseChange
