import SyntacticCwFHammockDistinguishedColumn
import SyntacticCwFHammockLengthFiltration

namespace SyntacticCwF.Hammock.DistinguishedColumn.TailFiltration

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting (Filtration Pushout)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialCellAttachment (Family)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

theorem rawRestriction_length {m n : Nat} (shape : Nerve.OrdinalMap m n) (word : Raw M X Y n) :
    (rawRestriction M X Y shape word).2.length = word.2.length :=
  Word.length_map _ _ _ _

/-- Measure only the reduced tail of the actual distinguished-column model. -/
noncomputable def lengths : Filtration (space M X Y) where
  contains length {_} word := word.2.val.length ≤ length
  restrict shape word bound :=
    Nat.le_trans (Word.length_reduce_le _) ((rawRestriction_length M X Y shape (toRaw M X Y word)).symm ▸ bound)
  grows le _ bound := Nat.le_trans bound le
  covers word := ⟨word.2.val.length, Nat.le_refl _⟩

noncomputable abbrev bounded (length : Nat) := (lengths M X Y).stage length

/-- A chart keeps its original head, with a raw tail of exactly the given length
starting at that head's own apex. -/
def wordsOfLength (length : Nat) : Simplicial.{u} :=
  ({ holds := fun word => word.2.length = length
     restrict := fun shape word measured => (rawRestriction_length M X Y shape word).trans measured } :
    Subobject (rawSpace M X Y)).domain

def alternatingChart (length : Nat) : Subobject (wordsOfLength M X Y length) where
  holds word := word.val.2.Alternating
  restrict shape word alternates := (Word.alternating_map (Column.marking M _) (Column.restrictFunctor M shape)
    (fun _ marked => Column.restrict_marked shape marked) word.val.2).mpr alternates

/-- The attaching boundary is a literal unit in the tail. It is stable under all
simplicial restrictions of the original columns. -/
def alternatingBoundary (length : Nat) : Subobject (alternatingChart M X Y length).domain where
  holds word := word.val.val.2.HasUnit
  restrict shape word unit := by
    obtain ⟨tail, step⟩ := (Word.alternating_reducible _ word.property).mpr unit
    have after := ((alternatingChart M X Y length).domain.restrict shape word).property
    exact (Word.alternating_reducible _ after).mp
      ⟨keepHead M shape tail, Word.Step.map (Column.marking M _) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) step⟩

private theorem boundary_length {n length : Nat} {word : Raw M X Y n} (measured : word.2.length = length+1)
    (reducible : ∃ tail, Word.Step word.2 tail) : (normalForm M X Y word).2.val.length ≤ length := by
  obtain ⟨tail, step⟩ := reducible
  have lengthEq := congrArg (fun reduced : Word.Reduced (M := Column.marking M n) word.1.apex
    (Column.constant M n Y) => reduced.val.length) (Word.reduce_eq_of_steps (.single step))
  have shorter := step.decreases
  rw [measured] at shorter
  change (Word.reduce word.2).val.length ≤ length
  rw [lengthEq]
  exact Nat.le_trans (Word.length_reduce_le tail) (Nat.le_of_lt_succ shorter)

noncomputable def attachBoundary (length : Nat) :
    Simplicial.Map (alternatingBoundary M X Y (length+1)).domain (bounded M X Y length) where
  apply word := ⟨normalForm M X Y word.val.val.val, boundary_length M X Y word.val.val.property
    ((Word.alternating_reducible _ word.val.property).mpr word.property)⟩
  natural shape word := Subtype.ext ((normalize M X Y).natural shape word.val.val.val)

noncomputable def chartFamily (length : Nat) : Family (bounded M X Y length) PUnit.{u+1} where
  cell _ := (alternatingChart M X Y (length+1)).domain
  boundary _ := alternatingBoundary M X Y (length+1)
  attach _ := attachBoundary M X Y length

noncomputable def reduceChart (length : Nat) :
    Simplicial.Map (chartFamily M X Y length).cells (bounded M X Y (length+1)) where
  apply word := ⟨normalForm M X Y word.2.val.val,
    Nat.le_trans (Word.length_reduce_le word.2.val.val.2) (Nat.le_of_eq word.2.val.property)⟩
  natural shape word := Subtype.ext ((normalize M X Y).natural shape word.2.val.val)

noncomputable def attachToSuccessor (length : Nat) :
    Simplicial.Map (chartFamily M X Y length).attachment (bounded M X Y (length+1)) :=
  (chartFamily M X Y length).glue ((lengths M X Y).step length) (reduceChart M X Y length)
    (Simplicial.Map.ext fun _ => rfl)

private theorem outsideIsReduced {length n : Nat} (fresh : (chartFamily M X Y length).NewSimplex n) :
    Word.IsReduced fresh.value.val.val.2 :=
  (Word.isReduced_iff _).mpr ⟨fresh.value.property, fresh.outside⟩

private theorem attach_fresh {length n : Nat} (fresh : (chartFamily M X Y length).NewSimplex n) :
    ((attachToSuccessor M X Y length).apply (.inr fresh)).val =
      (⟨fresh.value.val.val.1, ⟨fresh.value.val.val.2, outsideIsReduced M X Y fresh⟩⟩ : Normal M X Y n) := by
  change (⟨fresh.value.val.val.1, Word.reduce fresh.value.val.val.2⟩ : Normal M X Y n) = _
  exact congrArg (Sigma.mk fresh.value.val.val.1)
    (Word.reduce_reduced ⟨fresh.value.val.val.2, outsideIsReduced M X Y fresh⟩)

theorem attach_injective (length n : Nat) :
    Function.Injective ((attachToSuccessor M X Y length).apply (n := n)) := by
  intro first next same
  cases first with
  | inl old =>
    cases next with
    | inl other =>
      have reads := congrArg (fun simplex : (bounded M X Y (length+1)).grade n => simplex.val) same
      exact congrArg Sum.inl (Subtype.ext reads)
    | inr fresh =>
      have reads := (congrArg Subtype.val same).trans (attach_fresh M X Y fresh)
      have measured := congrArg (fun simplex : Normal M X Y n => simplex.2.val.length) reads
      change old.val.2.val.length = fresh.value.val.val.2.length at measured
      have bound : old.val.2.val.length ≤ length := old.property
      have exactLength : fresh.value.val.val.2.length = length+1 := fresh.value.val.property
      omega
  | inr fresh =>
    cases next with
    | inl old =>
      have reads := (congrArg Subtype.val same.symm).trans (attach_fresh M X Y fresh)
      have measured := congrArg (fun simplex : Normal M X Y n => simplex.2.val.length) reads
      change old.val.2.val.length = fresh.value.val.val.2.length at measured
      have bound : old.val.2.val.length ≤ length := old.property
      have exactLength : fresh.value.val.val.2.length = length+1 := fresh.value.val.property
      omega
    | inr other =>
      have both := (attach_fresh M X Y fresh).symm.trans ((congrArg Subtype.val same).trans (attach_fresh M X Y other))
      have reads : fresh.value.val.val = other.value.val.val := congrArg (toRaw M X Y) both
      have tagged : fresh = other := by
        cases fresh with
        | mk i value outside =>
          cases other with
          | mk j next outside' =>
            cases i
            cases j
            have valueEq : value = next := Subtype.ext (Subtype.ext reads)
            cases valueEq
            rfl
      exact congrArg Sum.inr tagged

theorem attach_surjective (length n : Nat) :
    Function.Surjective ((attachToSuccessor M X Y length).apply (n := n)) := by
  classical
  intro simplex
  by_cases earlier : simplex.val.2.val.length ≤ length
  · exact ⟨.inl ⟨simplex.val, earlier⟩, rfl⟩
  · have exactLength : simplex.val.2.val.length = length+1 :=
      Nat.le_antisymm simplex.property (Nat.succ_le_of_lt (Nat.lt_of_not_ge earlier))
    let word := (⟨toRaw M X Y simplex.val, exactLength⟩ : (wordsOfLength M X Y (length+1)).grade n)
    have normal := (Word.isReduced_iff simplex.val.2.val).mp simplex.val.2.property
    let fresh : (chartFamily M X Y length).NewSimplex n := ⟨PUnit.unit, ⟨word, normal.1⟩, normal.2⟩
    exact ⟨.inr fresh, Subtype.ext (attach_fresh M X Y fresh)⟩

/-- The genuine chart attachment is strictly isomorphic to the next tail length stage. -/
noncomputable def successorAttachment (length : Nat) :
    Inverse (E := Simplicial.category) (attachToSuccessor M X Y length) := by
  let assemble := attachToSuccessor M X Y length
  let recover {n} (target : (bounded M X Y (length+1)).grade n) :=
    Classical.choose (attach_surjective M X Y length n target)
  have sourceRead {n} (target : (bounded M X Y (length+1)).grade n) : assemble.apply (recover target) = target :=
    Classical.choose_spec (attach_surjective M X Y length n target)
  let inverse : Simplicial.Map (bounded M X Y (length+1)) (chartFamily M X Y length).attachment :=
    { apply := recover
      natural := fun shape target => attach_injective M X Y length _
        ((sourceRead _).trans ((assemble.natural shape (recover target)).trans (congrArg _ (sourceRead target))).symm) }
  exact ⟨inverse, Simplicial.Map.ext (fun source => attach_injective M X Y length _ (sourceRead (assemble.apply source))),
    Simplicial.Map.ext sourceRead⟩

private theorem oldLeg (length : Nat) :
    (chartFamily M X Y length).oldInclusion.thenMap (attachToSuccessor M X Y length) =
      (lengths M X Y).step length := rfl

private theorem newLeg (length : Nat) :
    (chartFamily M X Y length).cellInclusion.thenMap (attachToSuccessor M X Y length) =
      reduceChart M X Y length :=
  (chartFamily M X Y length).pushout.readsRight _ _ (Simplicial.Map.ext fun _ => rfl)

private theorem reverseOldLeg (length : Nat) :
    ((lengths M X Y).step length).thenMap (successorAttachment M X Y length).inv =
      (chartFamily M X Y length).oldInclusion := by
  let charts := chartFamily M X Y length
  let compare := successorAttachment M X Y length
  exact (congrArg (fun map => map.thenMap compare.inv) (oldLeg M X Y length).symm).trans
    (congrArg charts.oldInclusion.thenMap compare.forward_inv)

private theorem reverseNewLeg (length : Nat) :
    (reduceChart M X Y length).thenMap (successorAttachment M X Y length).inv =
      (chartFamily M X Y length).cellInclusion := by
  let charts := chartFamily M X Y length
  let compare := successorAttachment M X Y length
  exact (congrArg (fun map => map.thenMap compare.inv) (newLeg M X Y length).symm).trans
    (congrArg charts.cellInclusion.thenMap compare.forward_inv)

/-- The next stage is the actual pushout along the literal tail-unit boundary. -/
noncomputable def successorPushout (length : Nat) :
    Pushout (chartFamily M X Y length).attachingMap (chartFamily M X Y length).boundaryInclusion
      ((lengths M X Y).step length) (reduceChart M X Y length) where
  square := Simplicial.Map.ext fun _ => rfl
  glue old new agrees :=
    (successorAttachment M X Y length).inv.thenMap ((chartFamily M X Y length).pushout.glue old new agrees)
  readsLeft old new agrees :=
    (congrArg (fun map => map.thenMap ((chartFamily M X Y length).pushout.glue old new agrees))
      (reverseOldLeg M X Y length)).trans ((chartFamily M X Y length).pushout.readsLeft old new agrees)
  readsRight old new agrees :=
    (congrArg (fun map => map.thenMap ((chartFamily M X Y length).pushout.glue old new agrees))
      (reverseNewLeg M X Y length)).trans ((chartFamily M X Y length).pushout.readsRight old new agrees)
  unique {Z} first next old new := by
    let compare := attachToSuccessor M X Y length
    let charts := chartFamily M X Y length
    have oldRead : charts.oldInclusion.thenMap (compare.thenMap first) = charts.oldInclusion.thenMap (compare.thenMap next) := by
      change (charts.oldInclusion.thenMap compare).thenMap first = (charts.oldInclusion.thenMap compare).thenMap next
      rw [oldLeg]
      exact old
    have newRead : charts.cellInclusion.thenMap (compare.thenMap first) = charts.cellInclusion.thenMap (compare.thenMap next) := by
      change (charts.cellInclusion.thenMap compare).thenMap first = (charts.cellInclusion.thenMap compare).thenMap next
      rw [newLeg]
      exact new
    have same := charts.pushout.unique (compare.thenMap first) (compare.thenMap next) oldRead newRead
    apply Simplicial.Map.ext
    intro n value
    obtain ⟨original, rfl⟩ := attach_surjective M X Y length n value
    exact congrArg (fun map : Simplicial.Map charts.attachment Z => map.apply original) same

end SyntacticCwF.Hammock.DistinguishedColumn.TailFiltration
