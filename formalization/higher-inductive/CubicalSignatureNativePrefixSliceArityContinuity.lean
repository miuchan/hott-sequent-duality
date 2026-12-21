import CubicalSignatureNativePrefixRecursiveCellUniversality

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Sequence

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)

universe u

noncomputable section

variable {A : Context.{u}} (original : Sequence A)

def advance {a b : Nat} (later : a ≤ b) : Move (original.stage a) (original.stage b) :=
  ⟨original.chain.advance later, original.over.cocone.advance later⟩

theorem advance_refl (n : Nat) : original.advance (Nat.le_refl n) = Move.id (original.stage n) :=
  Subtype.ext (original.chain.advance_refl n)

theorem advance_step {a b : Nat} (later : a ≤ b) :
    original.advance (Nat.le_succ_of_le later) = (original.advance later).thenDo (original.step b) :=
  Subtype.ext (original.chain.advance_step later)

variable (F : Endofunctor A)

theorem image_advance {a b : Nat} (later : a ≤ b) :
    (original.map F).advance later = F.map (original.advance later) := by
  induction b with
  | zero =>
    have same : a = 0 := Nat.eq_zero_of_le_zero later
    subst a
    exact ((original.map F).advance_refl 0).trans
      ((congrArg (fun move => F.map move) (original.advance_refl 0)).trans (F.map_id _)).symm
  | succ b ih =>
    by_cases same : a = b+1
    · subst a
      exact ((original.map F).advance_refl (b+1)).trans
        ((congrArg (fun move => F.map move) (original.advance_refl (b+1))).trans (F.map_id _)).symm
    · have prior : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne later same)
      exact ((original.map F).advance_step prior).trans
        ((congrArg (fun move => move.thenDo (F.map (original.step b))) (ih prior)).trans
          ((F.map_comp (original.advance prior) (original.step b)).symm.trans
            (congrArg (fun move => F.map move) (original.advance_step prior)).symm))

private theorem leg_advance {a b : Nat} (later : a ≤ b) :
    (original.advance later).thenDo (original.leg b) = original.leg a :=
  Subtype.ext (original.chain.inclusion_advance later)

/-- The accumulated old input domain embeds in the arity at the limit
    even when new inputs do not occur in any earlier stage. -/
theorem comparison_mono (mono : ∀ n, Mono (F.map (original.leg n)).val) :
    Mono (original.comparison F).val := by
  intro d first next same
  obtain ⟨a, old, rfl⟩ := (original.map F).chain.represented first
  obtain ⟨b, other, rfl⟩ := (original.map F).chain.represented next
  have reads : ∀ n, ((original.map F).leg n).val.thenMap (original.comparison F).val = (F.map (original.leg n)).val :=
    (original.comparisonCone F).reads
  let later := max a b
  have here : a ≤ later := Nat.le_max_left _ _
  have there : b ≤ later := Nat.le_max_right _ _
  have through {n} (le : n ≤ later) : ((original.map F).advance le).val.thenMap (F.map (original.leg later)).val =
      (F.map (original.leg n)).val :=
    (congrArg (fun move => move.val.thenMap (F.map (original.leg later)).val) (original.image_advance F le)).trans
      ((F.map_comp_val (original.advance le) (original.leg later)).symm.trans
        (congrArg (fun move => (F.map move).val) (original.leg_advance le)))
  have equal := (congrArg (fun map => map.apply old) (reads a)).symm.trans
    (same.trans (congrArg (fun map => map.apply other) (reads b)))
  exact ((original.map F).chain.inclusion_equal_iff old other).2
    ⟨later, here, there, mono later d
      ((congrArg (fun map => map.apply old) (through here)).trans
        (equal.trans (congrArg (fun map => map.apply other) (through there)).symm))⟩

/-- A pointwise continuity proof must both descend all generalized
    cubes and recognize equal operations at a common actual stage. -/
structure ContinuousAtProbes : Prop where
  represented : ∀ {d} (point : (F.obj original.colimit).total.At d),
    ∃ n, ∃ value : (F.obj (original.stage n)).total.At d,
      (F.map (original.leg n)).val.apply value = point
  equalized : ∀ {a b d} (first : (F.obj (original.stage a)).total.At d) (next : (F.obj (original.stage b)).total.At d),
    (F.map (original.leg a)).val.apply first = (F.map (original.leg b)).val.apply next →
      ∃ later, ∃ fromA : a ≤ later, ∃ fromB : b ≤ later,
        (F.map (original.advance fromA)).val.apply first = (F.map (original.advance fromB)).val.apply next

variable {original F} (reads : ContinuousAtProbes original F)

private theorem atStage (n : Nat) {d : Nat} (point : (F.obj (original.stage n)).total.At d) :
    (original.comparison F).val.apply (((original.map F).leg n).val.apply point) =
      (F.map (original.leg n)).val.apply point :=
  congrArg (fun map => map.apply point) ((original.comparisonCone F).reads n)

include reads in
private theorem onto {d : Nat} (point : (F.obj original.colimit).total.At d) :
    ∃ before : (original.map F).colimit.total.At d, (original.comparison F).val.apply before = point := by
  obtain ⟨n, value, picked⟩ := reads.represented point
  exact ⟨((original.map F).leg n).val.apply value, (atStage n value).trans picked⟩

include reads in
private theorem oneToOne {d : Nat}
    {first next : (original.map F).colimit.total.At d}
    (same : (original.comparison F).val.apply first = (original.comparison F).val.apply next) : first = next := by
  obtain ⟨a, value, rfl⟩ := (original.map F).chain.represented first
  obtain ⟨b, chosen, rfl⟩ := (original.map F).chain.represented next
  have read := (atStage a value).symm.trans (same.trans (atStage b chosen))
  obtain ⟨later, left, right, equal⟩ := reads.equalized value chosen read
  apply ((original.map F).chain.inclusion_equal_iff value chosen).2
  exact ⟨later, left, right,
    (congrArg (fun map => map.val.apply value) (original.image_advance F left)).trans
      (equal.trans (congrArg (fun map => map.val.apply chosen) (original.image_advance F right)).symm)⟩

/-- The inverse to the actual comparison is natural by uniqueness of
    each generalized lift, even for nonmonic transition maps. -/
def ContinuousAtProbes.continuous : original.Continuous F where
  reads := rfl
  iso := {
    forward := (original.comparison F).val
    backward := ⟨fun point => Classical.choose (onto reads point), fun point sub => by
      apply oneToOne reads
      exact (((original.comparison F).val.natural (Classical.choose (onto reads point)) sub).symm.trans
        (congrArg (fun value => (F.obj original.colimit).total.restrict value sub)
          (Classical.choose_spec (onto reads point)))).trans
            (Classical.choose_spec (onto reads ((F.obj original.colimit).total.restrict point sub))).symm⟩
    backward_forward value := oneToOne reads (Classical.choose_spec (onto reads ((original.comparison F).val.apply value)))
    forward_backward value := Classical.choose_spec (onto reads value) }

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Sequence
