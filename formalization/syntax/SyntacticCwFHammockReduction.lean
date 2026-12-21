import SyntacticCwFHammockWords
import CubicalContextualMixedPeaks

namespace SyntacticCwF.Hammock.Word

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v w z

variable {C : SortCategory.{u,v}} {M : Marking C} {X Y Z V : C.Obj}

abbrev Steps {X Y : C.Obj} := ReductionPath (Step : Word M X Y → Word M X Y → Prop)
abbrev Join {X Y : C.Obj} := ReductionJoin (Step : Word M X Y → Word M X Y → Prop)

private theorem fuse_inside {direction : Direction} (f : Edge M direction X Y) (g : Edge M direction Y Z)
    {tail : Word M Z V} {next : Word M Y V} (move : Step (.cons direction g tail) next) :
    Join (.cons direction (Edge.join M f g) tail) (.cons direction f next) := by
  cases move with
  | drop =>
    rw [Edge.join_identity]
    exact ReductionJoin.refl Step _
  | fuse g h tail =>
    refine ⟨.cons direction (Edge.join M (Edge.join M f g) h) tail, .single (.fuse _ _ _), ?_⟩
    rw [Edge.join_assoc]
    exact .single (.fuse _ _ _)
  | inside g move =>
    exact ⟨_, .single (.inside (Edge.join M f g) move), .single (.fuse f g _)⟩

/-- Every overlap of identity deletion and same-direction composition
    joins. The triple-fusion overlap uses associativity of the arrows in
    the orientation of the column. -/
theorem Step.local_peak {source left right : Word M X Y} (first : Step source left) (second : Step source right) :
    Join left right := by
  induction first with
  | drop direction tail =>
    cases second with
    | drop => exact ReductionJoin.refl Step _
    | fuse f g tail =>
      rw [Edge.identity_join]
      exact ReductionJoin.refl Step _
    | inside _ move => exact ⟨_, .single move, .single (.drop _ _)⟩
  | fuse f g tail =>
    cases second with
    | drop =>
      rw [Edge.identity_join]
      exact ReductionJoin.refl Step _
    | fuse => exact ReductionJoin.refl Step _
    | inside _ move => exact fuse_inside f g move
  | inside f first ih =>
    cases second with
    | drop => exact ⟨_, .single (.drop _ _), .single first⟩
    | fuse f g tail => exact (fuse_inside f g first).symm
    | inside g second => exact (ih second).map (Word.cons _ f) (.inside f)

theorem Step.wellFounded : WellFounded (fun next first : Word M X Y => Step first next) :=
  Subrelation.wf (fun step => step.decreases) (measure Word.length).wf

theorem confluent {source left right : Word M X Y} (first : Steps source left) (second : Steps source right) :
    Join left right :=
  ReductionPath.newman Step.wellFounded Step.local_peak first second

def IsReduced (word : Word M X Y) : Prop := ∀ next, ¬ Step word next

theorem reduced_exists (word : Word M X Y) : ∃ reduced, IsReduced reduced ∧ Steps word reduced := by
  classical
  induction word using (Step.wellFounded (M := M)).induction with
  | h word prior =>
    by_cases hasStep : ∃ next, Step word next
    · obtain ⟨next, step⟩ := hasStep
      obtain ⟨reduced, normal, path⟩ := prior next step
      exact ⟨reduced, normal, .more step path⟩
    · exact ⟨word, fun next step => hasStep ⟨next, step⟩, .refl word⟩

/-- The reduced hammock word, including its original fixed endpoints. -/
abbrev Reduced (X Y : C.Obj) := { word : Word M X Y // IsReduced word }

noncomputable def reduce (word : Word M X Y) : Reduced (M := M) X Y :=
  ⟨Classical.choose (reduced_exists word), (Classical.choose_spec (reduced_exists word)).1⟩

theorem toReduced (word : Word M X Y) : Steps word (reduce word).val :=
  (Classical.choose_spec (reduced_exists word)).2

theorem reduced_unique {first next source : Word M X Y} (left : IsReduced first) (right : IsReduced next)
    (reduceLeft : Steps source first) (reduceRight : Steps source next) : first = next := by
  obtain ⟨_, leftPath, rightPath⟩ := confluent reduceLeft reduceRight
  exact (leftPath.eq_of_normal left).trans (rightPath.eq_of_normal right).symm

theorem reduce_eq_of_steps {first next : Word M X Y} (moves : Steps first next) : reduce first = reduce next :=
  Subtype.ext (reduced_unique (reduce first).property (reduce next).property (toReduced first) (moves.trans (toReduced next)))

@[simp] theorem reduce_reduced (word : Reduced (M := M) X Y) : reduce word.val = word :=
  Subtype.ext (reduced_unique (reduce word.val).property word.property (toReduced word.val) (.refl _))

theorem Steps.append_right {first next : Word M X Y} (move : Steps first next) (last : Word M Y Z) :
    Steps (first.append last) (next.append last) :=
  move.lift (fun word => word.append last) (fun step => .single (step.append_right last))

theorem Steps.append_left (first : Word M X Y) {next last : Word M Y Z} (move : Steps next last) :
    Steps (first.append next) (first.append last) :=
  move.lift first.append (fun step => .single (Step.append_left first step))

theorem reduce_append (first : Word M X Y) (next : Word M Y Z) :
    reduce ((reduce first).val.append (reduce next).val) = reduce (first.append next) :=
  (reduce_eq_of_steps (((toReduced first).append_right next).trans ((toReduced next).append_left _))).symm

theorem Steps.map {D : SortCategory.{w,z}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    {first next : Word M X Y} (move : Steps first next) :
    Steps (first.map N F preserves) (next.map N F preserves) :=
  move.lift (Word.map N F preserves) (fun move => .single (Word.Step.map N F preserves move))

theorem reduce_map {D : SortCategory.{w,z}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f)) (word : Word M X Y) :
    reduce ((reduce word).val.map N F preserves) = reduce (word.map N F preserves) :=
  (reduce_eq_of_steps ((toReduced word).map N F preserves)).symm

theorem length_map {D : SortCategory.{w,z}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    (word : Word M X Y) : (word.map N F preserves).length = word.length := by
  induction word with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (· + 1) ih

theorem Steps.length_le {first next : Word M X Y} (steps : Steps first next) :
    next.length ≤ first.length := by
  induction steps with
  | refl => exact Nat.le_refl _
  | more step _ later => exact Nat.le_trans later (Nat.le_of_lt step.decreases)

theorem length_reduce_le (word : Word M X Y) : (reduce word).val.length ≤ word.length :=
  (toReduced word).length_le

end SyntacticCwF.Hammock.Word
