import SyntacticCwFHammockDistinguishedBackwardInsertion
import SyntacticCwFHammockNumberedUnitPadding
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.InvertibleSquare (bottom)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open IdentitySubsets (Padding)
open FixedShapes (nerveWord)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- A numbered insertion read at the absolute position after the head and
the forward prefix is precisely padding in the protected tail chart. -/
theorem protectedPaddingOfInsertedSlot {k : Nat} {source : Fin k → Direction} {target : Fin (k+1) → Direction}
    {first : FixedShapes.Diagram M source X Y} {next : FixedShapes.Diagram M target X Y} {slot : Fin (k+1)}
    (before after : List Direction) (sourceSigns : List.ofFn source = .backward :: (before ++ after))
    (position : slot.val = before.length+1) (reads : FixedShapes.UnitInsertionReads first next slot) :
    Padding ((.backward, false) :: oneBackward before after) (FixedShapes.toWord first) (FixedShapes.toWord next) := by
  have padded := FixedShapes.paddingOfInsertedSlot first next slot reads
  rw [sourceSigns, position] at padded
  simpa [oneBackward, IdentitySubsets.preserveAll] using padded

theorem protectedPaddingOfInsertedSlotAtLength {k l : Nat} {source : Fin k → Direction} {target : Fin l → Direction}
    (length : l = k+1) {first : FixedShapes.Diagram M source X Y} {next : FixedShapes.Diagram M target X Y}
    {slot : Fin (k+1)} (before after : List Direction) (sourceSigns : List.ofFn source = .backward :: (before ++ after))
    (position : slot.val = before.length+1) (reads : FixedShapes.UnitInsertionReadsAtLength length first next slot) :
    Padding ((.backward, false) :: oneBackward before after) (FixedShapes.toWord first) (FixedShapes.toWord next) := by
  cases length
  exact protectedPaddingOfInsertedSlot M X Y before after sourceSigns position
    ⟨reads.beforeVertex, reads.afterVertex, reads.beforeSign, reads.afterSign,
      reads.beforeEdge, reads.afterEdge, reads.unitSign, reads.unitEdge⟩

private def renameWords {first next : List Direction} (read : first = next) :
    Simplicial.Map (IdentitySubsets.chart M X Y first) (IdentitySubsets.chart M X Y next) :=
  ⟨fun word => ⟨word.val, word.property.trans read⟩, fun _ _ => rfl⟩

/-- A numbered ladder is a protected chart simplex with exactly its first
backward arrow reserved as the head. -/
noncomputable def readNumbered {k : Nat} (sign : Fin k → Direction) (signs : List Direction)
    (reads : List.ofFn sign = .backward :: signs) :
    Simplicial.Map (Simplicial.nerve (FixedShapes.category M sign X Y)) (chart M X Y signs) :=
  ((IdentitySubsets.numbered M X Y sign).thenMap (renameWords M X Y reads)).thenMap (numberedChartInverse M X Y signs).inv

theorem readNumbered_reads {k n : Nat} (sign : Fin k → Direction) (signs : List Direction)
    (reads : List.ofFn sign = .backward :: signs) (simplex : Nerve.Simplex (FixedShapes.category M sign X Y) n) :
    ((numberedChart M X Y signs).apply ((readNumbered M X Y sign signs reads).apply simplex)).val = nerveWord simplex :=
  congrArg (fun f : Simplicial.Map (IdentitySubsets.chart M X Y (.backward :: signs))
      (IdentitySubsets.chart M X Y (.backward :: signs)) =>
    (f.apply (((IdentitySubsets.numbered M X Y sign).thenMap (renameWords M X Y reads)).apply simplex)).val)
    (numberedChartInverse M X Y signs).inv_forward

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

noncomputable def realizedReadNumbered {k : Nat} (sign : Fin k → Direction) (signs : List Direction)
    (reads : List.ofFn sign = .backward :: signs) :
    Inverse (eval.functor.map (readNumbered M X Y sign signs reads)) := by
  let numbered := IdentitySubsets.numberedInverse M X Y sign
  let forget := numberedChartInverse M X Y signs
  exact eval.composed
    (eval.composed (eval.strictInverse _ numbered.inv numbered.forward_inv numbered.inv_forward)
      (eval.strictInverse (renameWords M X Y reads) (renameWords M X Y reads.symm) rfl rfl))
    (eval.strictInverse forget.inv _ forget.inv_forward forget.forward_inv)

variable {k l : Nat} {source : Fin k → Direction} {target : Fin l → Direction} (before after : List Direction)
  (sourceSigns : List.ofFn source = .backward :: (before ++ after))
  (targetSigns : List.ofFn target = .backward :: (before ++ .backward :: after))
  (map : Simplicial.Map (Simplicial.nerve (FixedShapes.category M source X Y))
    (Simplicial.nerve (FixedShapes.category M target X Y)))
  (reads : ∀ {n} (point : Nerve.Simplex (FixedShapes.category M source X Y) n),
    Padding ((.backward, false) :: oneBackward before after) (nerveWord point) (nerveWord (map.apply point)))

include reads in
theorem numberedInsertion_square :
    map.thenMap (readNumbered M X Y target (before ++ .backward :: after) targetSigns) =
    (readNumbered M X Y source (before ++ after) sourceSigns).thenMap (insertBackward M X Y before after) := by
  apply Inverse.cancel_right (E := Simplicial.category) (numberedChartInverse M X Y (before ++ .backward :: after))
  apply Simplicial.Map.ext
  intro n simplex
  let raw := (readNumbered M X Y source (before ++ after) sourceSigns).apply simplex
  let entered := (insertBackward M X Y before after).apply raw
  let final := ((numberedChart M X Y (before ++ .backward :: after)).apply entered).val
  have originally := readNumbered_reads M X Y source (before ++ after) sourceSigns simplex
  have left := readNumbered_reads M X Y target (before ++ .backward :: after) targetSigns (map.apply simplex)
  have padded : Padding ((.backward, false) :: oneBackward before after)
      ((numberedChart M X Y (before ++ after)).apply raw).val final :=
    .keep .backward raw.val.1.leg (insertBackward_reads M X Y before after raw)
  have fromNerve : Padding ((.backward, false) :: oneBackward before after) (nerveWord simplex) final := originally ▸ padded
  exact Subtype.ext (left.trans ((reads simplex).unique_whole fromNerve))

/-- A realized inversion of the actual numbered insertion transfers to the
protected raw map when serialization verifies its literal unit position. -/
noncomputable def realizedInsertionOfNumbered (inverted : Inverse (eval.functor.map map)) :
    Inverse (eval.functor.map (insertBackward M X Y before after)) := by
  have square := (eval.functor.map_comp _ _).symm.trans
    ((congrArg eval.functor.map (numberedInsertion_square M X Y before after sourceSigns targetSigns map reads)).trans
      (eval.functor.map_comp _ _))
  exact bottom square (realizedReadNumbered M X Y eval source (before ++ after) sourceSigns)
    (realizedReadNumbered M X Y eval target (before ++ .backward :: after) targetSigns) inverted

end SyntacticCwF.Hammock.DistinguishedColumn
