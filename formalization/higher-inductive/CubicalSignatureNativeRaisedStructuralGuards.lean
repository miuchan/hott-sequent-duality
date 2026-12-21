import CubicalSignatureNativeRaisedStructuralCharts
import CubicalSignatureNativeWrittenBinderCharts

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralGuards

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove WrittenTable)
open SignatureNativeRaisedStructuralCharts (Chart parameterChart)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos (Comparison compatible parameterArity parameter)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureNativeWrittenBinderCharts (resultComparison)

universe u

noncomputable section

variable {A K : Context.{u}}

section Guard

variable {F : Endofunctor A} {G : Endofunctor (raised A)} (body : Chart F G)
  (old : Parameter F K) (new : Parameter G (raised K))

/-- The semantic parameter on the promoted functor must restrict to
the exact original parameter, not just have the same target type. -/
def ParameterMatch : Prop :=
  ∀ X, (body.name X).val.thenMap (new.map (raiseObject X)) = raisedMap (old.map X)

variable (agreement : ParameterMatch body old new)
  (face : CofibrantParameterFace Cofibrations.original K)

abbrev faceUp := pullFace face WrittenTable.down

include agreement in
private theorem parameter_up (X : Object A) {d : Nat} (point : (F.obj X).total.At d) :
    ((new.map (raiseObject X)).apply ((body.name X).val.apply ⟨point⟩)).down = (old.map X).apply point :=
  congrArg (fun m => (m.apply ⟨point⟩).down) (agreement X)

include agreement in
private theorem parameter_down (X : Object A) {d : Nat} (point : (G.obj (raiseObject X)).total.At d) :
    (old.map X).apply (((body.read X).val.apply point).down) = ((new.map (raiseObject X)).apply point).down :=
  (parameter_up body old new agreement X ((body.read X).val.apply point).down).symm.trans
    (congrArg (fun value => ((new.map (raiseObject X)).apply value).down) (body.read_name_at X point))

/-- Exact guards pull back along the old parameter chart. The same
original face extent is tested on every generalized probe. -/
def guardChart : Chart (guard F old face) (guard G new (faceUp face)) where
  name X := ⟨⟨fun point => ⟨(body.name X).val.apply ⟨point.down.val⟩, by
      change face.Holds (((new.map (raiseObject X)).apply ((body.name X).val.apply ⟨point.down.val⟩)).down)
      rw [parameter_up body old new agreement X point.down.val]
      exact point.down.property⟩,
    fun point sub => Subtype.ext ((body.name X).val.natural ⟨point.down.val⟩ sub)⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply ⟨point.down.val⟩) (body.name X).property⟩
  read X := ⟨⟨fun point => ⟨⟨((body.read X).val.apply point.val).down, by
      change face.Holds ((old.map X).apply (((body.read X).val.apply point.val).down))
      rw [parameter_down body old new agreement X point.val]
      exact point.property⟩⟩,
    fun point sub => congrArg ULift.up (Subtype.ext (congrArg ULift.down ((body.read X).val.natural point.val sub)))⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val) (body.read X).property⟩
  name_read X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg ULift.up (Subtype.ext (congrArg ULift.down (body.name_read_at X ⟨point.down.val⟩))))
  read_name X := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (body.read_name_at X point.val))
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (body.natural_at f ⟨point.down.val⟩))

end Guard

theorem parameter_product_matches {F : Endofunctor A} {G : Endofunctor (raised A)} (body : Chart F G) (K : Context.{u}) :
    ParameterMatch (parameterChart body K) (parameter F K) (parameter G (raised K)) := fun _ => rfl

section Comparison

variable {F H I : Endofunctor A} {G J L : Endofunctor (raised A)}

/-- Interpret a semantic comparison at the upper universe, with an
exact equation on every raised original carrier. -/
def ComparisonMatch (left : Chart F G) (right : Chart H J) (old : Comparison F H) (new : Comparison G J) : Prop :=
  ∀ X, (left.name X).thenDo (new.value (raiseObject X)) = (raiseMove (old.value X)).thenDo (right.name X)

private theorem comparison_up {left : Chart F G} {right : Chart H J} {old : Comparison F H} {new : Comparison G J}
    (compatible : ComparisonMatch left right old new) (X : Object A) {d : Nat} (point : (F.obj X).total.At d) :
    (new.value (raiseObject X)).val.apply ((left.name X).val.apply ⟨point⟩) =
      (right.name X).val.apply ⟨(old.value X).val.apply point⟩ :=
  congrArg (fun move => move.val.apply ⟨point⟩) (compatible X)

private theorem comparison_down {left : Chart F G} {right : Chart H J} {old : Comparison F H} {new : Comparison G J}
    (compatible : ComparisonMatch left right old new) (X : Object A) {d : Nat}
    (point : (G.obj (raiseObject X)).total.At d) :
    (old.value X).val.apply (((left.read X).val.apply point).down) =
      ((right.read X).val.apply ((new.value (raiseObject X)).val.apply point)).down := by
  have reads := comparison_up compatible X ((left.read X).val.apply point).down
  exact (congrArg ULift.down (right.name_read_at X ⟨(old.value X).val.apply (((left.read X).val.apply point).down)⟩)).symm.trans
    (congrArg (fun value => ((right.read X).val.apply value).down)
      (reads.symm.trans (congrArg (new.value (raiseObject X)).val.apply (left.read_name_at X point))))

variable (left : Chart F G) (middle : Chart H J) (right : Chart I L)
  (before : Comparison F H) (after : Comparison I H) (beforeUp : Comparison G J) (afterUp : Comparison L J)
  (beforeMatches : ComparisonMatch left middle before beforeUp) (afterMatches : ComparisonMatch right middle after afterUp)

/-- Retain the original compatibility square, both arguments and the
actual comparison with their complete common value. -/
def comparisonChart : Chart (compatible before after) (compatible beforeUp afterUp) where
  name X := ⟨⟨fun point => ⟨((left.name X).val.apply ⟨point.down.val.1⟩, (right.name X).val.apply ⟨point.down.val.2⟩),
    (comparison_up afterMatches X point.down.val.2).trans
      ((congrArg (fun value => (middle.name X).val.apply ⟨value⟩) point.down.property).trans
        (comparison_up beforeMatches X point.down.val.1).symm)⟩,
    fun point sub => Subtype.ext (Prod.ext ((left.name X).val.natural ⟨point.down.val.1⟩ sub)
      ((right.name X).val.natural ⟨point.down.val.2⟩ sub))⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply ⟨point.down.val.1⟩) (left.name X).property⟩
  read X := ⟨⟨fun point => ⟨⟨(((left.read X).val.apply point.val.1).down, ((right.read X).val.apply point.val.2).down),
    (comparison_down afterMatches X point.val.2).trans
      ((congrArg (fun value => ((middle.read X).val.apply value).down) point.property).trans
        (comparison_down beforeMatches X point.val.1).symm)⟩⟩,
    fun point sub => congrArg ULift.up (Subtype.ext (Prod.ext (congrArg ULift.down ((left.read X).val.natural point.val.1 sub))
      (congrArg ULift.down ((right.read X).val.natural point.val.2 sub))))⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val.1) (left.read X).property⟩
  name_read X := Subtype.ext (Map.equal_of_apply_eq fun point => congrArg ULift.up (Subtype.ext (Prod.ext
    (congrArg ULift.down (left.name_read_at X ⟨point.down.val.1⟩))
    (congrArg ULift.down (right.name_read_at X ⟨point.down.val.2⟩)))))
  read_name X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext (left.read_name_at X point.val.1) (right.read_name_at X point.val.2)))
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext (left.natural_at move ⟨point.down.val.1⟩) (right.natural_at move ⟨point.down.val.2⟩)))

end Comparison

theorem result_matches {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) :
    ComparisonMatch chart (SignatureNativeRaisedStructuralCharts.fixed ⟨A, Map.identityMap A⟩)
      (resultComparison F) (resultComparison G) :=
  fun X => Subtype.ext (chart.name X).property

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralGuards
