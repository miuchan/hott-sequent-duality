import SyntacticCwFHammockMappingSpaces
import CubicalSignatureSimplicialCellAttachment

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting (Filtration Pushout)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialCellAttachment (Family)
open NatCubical.SimpleFunctions (ReductionPath)

universe u v w z

namespace LengthFiltration

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

abbrev Raw (n : Nat) :=
  Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)

private def rawRestrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (word : Raw M X Y n) :
    Raw M X Y m :=
  word.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ marked => Column.restrict_marked shape marked)

theorem rawRestrict_length {m n : Nat} (shape : Nerve.OrdinalMap m n) (word : Raw M X Y n) :
    (rawRestrict M X Y shape word).length = word.length :=
  Word.length_map _ _ _ _

/-- Filter the actual reduced hammock space by its horizontal length.
    A face or degeneracy can only shorten the reduced word. -/
noncomputable def lengths : Filtration (mappingSpace M X Y) where
  contains length {_} word := word.val.length ≤ length
  restrict shape word bound :=
    Nat.le_trans (Word.length_reduce_le _) ((rawRestrict_length M X Y shape word.val).symm ▸ bound)
  grows le _ bound := Nat.le_trans bound le
  covers word := ⟨word.val.length, Nat.le_refl _⟩

noncomputable abbrev bounded (length : Nat) := (lengths M X Y).stage length

/-- The exact-length unreduced charts, with all their original signs
    and intermediate marked columns. -/
def wordsOfLength (length : Nat) : Simplicial.{u} where
  grade n := { word : Raw M X Y n // word.length = length }
  restrict shape word := ⟨rawRestrict M X Y shape word.val,
    (rawRestrict_length M X Y shape word.val).trans word.property⟩
  ident word := Subtype.ext (Word.map_identity word.val)
  comp first next word := Subtype.ext (Word.map_comp (Column.marking M _) (Column.marking M _)
    (Column.restrictFunctor M next) (Column.restrictFunctor M first)
    (fun _ marked => Column.restrict_marked next marked) (fun _ marked => Column.restrict_marked first marked) word.val)

/-- A chart simplex belongs to the attaching boundary exactly when a
    column can be deleted or two columns can be fused. This condition
    follows through every restriction of the actual columns. -/
def reducibleBoundary (length : Nat) : Subobject (wordsOfLength M X Y length) where
  holds word := ∃ next, Word.Step word.val next
  restrict shape word inside := by
    obtain ⟨next, lower⟩ := inside
    exact ⟨rawRestrict M X Y shape next,
      Word.Step.map (Column.marking M _) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) lower⟩

/-- The alternating charts are closed under every simplicial operator. -/
def alternatingChart (length : Nat) : Subobject (wordsOfLength M X Y length) where
  holds word := word.val.Alternating
  restrict shape word alternates := (Word.alternating_map (Column.marking M _)
    (Column.restrictFunctor M shape) (fun _ marked => Column.restrict_marked shape marked) word.val).mpr alternates

/-- On an alternating chart the attaching boundary consists precisely
    of the simplices with a literal identity column. -/
def alternatingBoundary (length : Nat) : Subobject (alternatingChart M X Y length).domain where
  holds word := word.val.val.HasUnit
  restrict shape word unit :=
    (Word.alternating_reducible _ ((alternatingChart M X Y length).domain.restrict shape word).property).mp
      ((reducibleBoundary M X Y length).restrict shape word.val
        ((Word.alternating_reducible _ word.property).mpr unit))

private theorem boundary_length {n length : Nat} {word : Raw M X Y n} (reads : word.length = length + 1)
    (reducible : ∃ next, Word.Step word next) : (Word.reduce word).val.length ≤ length := by
  obtain ⟨next, step⟩ := reducible
  have same := congrArg (fun x : Grade M n X Y => x.val.length) (Word.reduce_eq_of_steps (.single step))
  have shorter : next.length ≤ length := by
    apply Nat.le_of_lt_succ
    have measured := step.decreases
    rw [reads] at measured
    exact measured
  rw [same]
  exact Nat.le_trans (Word.length_reduce_le next) shorter

/-- Boundary simplices attach by reducing the actual word to a
    strictly shorter one. -/
noncomputable def attachBoundary (length : Nat) :
    Simplicial.Map (alternatingBoundary M X Y (length+1)).domain (bounded M X Y length) where
  apply word := ⟨Word.reduce word.val.val.val, boundary_length M X Y word.val.val.property
    ((Word.alternating_reducible _ word.val.property).mpr word.property)⟩
  natural shape word := Subtype.ext (restrict_word M shape word.val.val.val).symm

/-- Only alternating sign charts contribute to the successor stage. -/
noncomputable def chartFamily (length : Nat) : Family (bounded M X Y length) PUnit.{u+1} where
  cell _ := (alternatingChart M X Y (length+1)).domain
  boundary _ := alternatingBoundary M X Y (length+1)
  attach _ := attachBoundary M X Y length

noncomputable def reduceChart (length : Nat) :
    Simplicial.Map (chartFamily M X Y length).cells (bounded M X Y (length+1)) where
  apply word := ⟨Word.reduce word.2.val.val,
    Nat.le_trans (Word.length_reduce_le word.2.val.val) (Nat.le_of_eq word.2.val.property)⟩
  natural shape word := Subtype.ext (restrict_word M shape word.2.val.val).symm

/-- Send the library's genuine pushout of the chart boundary to the
    corresponding successor of the actual length filtration. -/
noncomputable def attachToSuccessor (length : Nat) :
    Simplicial.Map (chartFamily M X Y length).attachment (bounded M X Y (length+1)) :=
  (chartFamily M X Y length).glue ((lengths M X Y).step length) (reduceChart M X Y length)
    (Simplicial.Map.ext fun _ => rfl)

private theorem outsideIsReduced {length n : Nat} (fresh : (chartFamily M X Y length).NewSimplex n) :
    Word.IsReduced fresh.value.val.val :=
  (Word.isReduced_iff _).mpr ⟨fresh.value.property, fresh.outside⟩

private theorem attach_fresh {length n : Nat} (fresh : (chartFamily M X Y length).NewSimplex n) :
    ((attachToSuccessor M X Y length).apply (.inr fresh)).val =
      ⟨fresh.value.val.val, outsideIsReduced M X Y fresh⟩ := by
  change Word.reduce fresh.value.val.val = _
  exact Word.reduce_reduced ⟨fresh.value.val.val, outsideIsReduced M X Y fresh⟩

theorem attach_injective (length n : Nat) :
    Function.Injective ((attachToSuccessor M X Y length).apply (n := n)) := by
  intro a b same
  cases a with
  | inl old =>
    cases b with
    | inl other =>
      have reads := congrArg (fun x : (bounded M X Y (length+1)).grade n => x.val) same
      exact congrArg Sum.inl (Subtype.ext reads)
    | inr fresh =>
      have reads := (congrArg Subtype.val same).trans (attach_fresh M X Y fresh)
      have len := congrArg (fun w : Grade M n X Y => w.val.length) reads
      change old.val.val.length = fresh.value.val.val.length at len
      have bound : old.val.val.length ≤ length := old.property
      have exactLength := fresh.value.val.property
      omega
  | inr fresh =>
    cases b with
    | inl old =>
      have reads := (congrArg Subtype.val same.symm).trans (attach_fresh M X Y fresh)
      have len := congrArg (fun w : Grade M n X Y => w.val.length) reads
      change old.val.val.length = fresh.value.val.val.length at len
      have bound : old.val.val.length ≤ length := old.property
      have exactLength := fresh.value.val.property
      omega
    | inr other =>
      have both := (attach_fresh M X Y fresh).symm.trans
        ((congrArg Subtype.val same).trans (attach_fresh M X Y other))
      have reads := congrArg (fun w : Grade M n X Y => w.val) both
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
  by_cases earlier : simplex.val.val.length ≤ length
  · exact ⟨.inl ⟨simplex.val, earlier⟩, rfl⟩
  · have exactLength : simplex.val.val.length = length+1 :=
      Nat.le_antisymm simplex.property (Nat.succ_le_of_lt (Nat.lt_of_not_ge earlier))
    let value := (⟨simplex.val.val, exactLength⟩ : (wordsOfLength M X Y (length+1)).grade n)
    have normal := (Word.isReduced_iff simplex.val.val).mp simplex.val.property
    let new : (chartFamily M X Y length).NewSimplex n :=
      ⟨PUnit.unit, ⟨value, normal.1⟩, normal.2⟩
    exact ⟨.inr new, Subtype.ext (attach_fresh M X Y new)⟩

/-- The successor length stage is strictly isomorphic to the
    boundary attachment of the exact-length charts. -/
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
  let F := chartFamily M X Y length
  let compare := successorAttachment M X Y length
  exact (congrArg (fun g => g.thenMap compare.inv) (oldLeg M X Y length).symm).trans
    (congrArg F.oldInclusion.thenMap compare.forward_inv)

private theorem reverseNewLeg (length : Nat) :
    (reduceChart M X Y length).thenMap (successorAttachment M X Y length).inv =
      (chartFamily M X Y length).cellInclusion := by
  let F := chartFamily M X Y length
  let compare := successorAttachment M X Y length
  exact (congrArg (fun g => g.thenMap compare.inv) (newLeg M X Y length).symm).trans
    (congrArg F.cellInclusion.thenMap compare.forward_inv)

/-- The successor stage itself has the pushout universal property,
    with the old inclusion and the original reduction of chart words. -/
noncomputable def successorPushout (length : Nat) :
    Pushout (chartFamily M X Y length).attachingMap (chartFamily M X Y length).boundaryInclusion
      ((lengths M X Y).step length) (reduceChart M X Y length) where
  square := Simplicial.Map.ext fun _ => rfl
  glue old new agrees :=
    (successorAttachment M X Y length).inv.thenMap ((chartFamily M X Y length).pushout.glue old new agrees)
  readsLeft old new agrees :=
    (congrArg (fun f => f.thenMap ((chartFamily M X Y length).pushout.glue old new agrees))
      (reverseOldLeg M X Y length)).trans ((chartFamily M X Y length).pushout.readsLeft old new agrees)
  readsRight old new agrees :=
    (congrArg (fun f => f.thenMap ((chartFamily M X Y length).pushout.glue old new agrees))
      (reverseNewLeg M X Y length)).trans ((chartFamily M X Y length).pushout.readsRight old new agrees)
  unique {Z} first next old new := by
    let compare := attachToSuccessor M X Y length
    let F := chartFamily M X Y length
    have oldRead : F.oldInclusion.thenMap (compare.thenMap first) = F.oldInclusion.thenMap (compare.thenMap next) := by
      change (F.oldInclusion.thenMap compare).thenMap first = (F.oldInclusion.thenMap compare).thenMap next
      rw [oldLeg]
      exact old
    have newRead : F.cellInclusion.thenMap (compare.thenMap first) = F.cellInclusion.thenMap (compare.thenMap next) := by
      change (F.cellInclusion.thenMap compare).thenMap first = (F.cellInclusion.thenMap compare).thenMap next
      rw [newLeg]
      exact new
    have same := F.pushout.unique (compare.thenMap first) (compare.thenMap next) oldRead newRead
    apply Simplicial.Map.ext
    intro n value
    obtain ⟨previous, rfl⟩ := attach_surjective M X Y length n value
    exact congrArg (fun map : Simplicial.Map F.attachment Z => map.apply previous) same

end LengthFiltration
end SyntacticCwF.Hammock
