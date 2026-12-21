import SyntacticCwFHammockReduction
import CubicalSignatureAdaptiveRoofNerves

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v w z j k

variable {C : SortCategory.{u,v}} {M : Marking C}

/-- A unit column has equal endpoints and its arrow is the transported
    identity of that common object. -/
def Edge.IsUnit {X Y : C.Obj} {d : Direction} (arrow : Edge M d X Y) : Prop :=
  ∃ _ : X = Y, HEq arrow (Edge.identity M d X)

namespace Word

variable {X Y Z V : C.Obj}

def startsDifferent (direction : Direction) : Word M X Y → Prop
  | .nil _ => True
  | .cons d _ _ => direction ≠ d

/-- Consecutive columns point in opposite directions. -/
def Alternating : ∀ {X Y : C.Obj}, Word M X Y → Prop
  | _, _, .nil _ => True
  | _, _, .cons d _ tail => tail.startsDifferent d ∧ tail.Alternating

/-- At least one of the original columns is an identity. -/
def HasUnit : ∀ {X Y : C.Obj}, Word M X Y → Prop
  | _, _, .nil _ => False
  | _, _, .cons _ arrow tail => arrow.IsUnit ∨ tail.HasUnit

theorem nil_reduced (X : C.Obj) : IsReduced (.nil X : Word M X X) := by
  intro _ step
  cases step

theorem cons_reduced {d : Direction} (arrow : Edge M d X Y) (tail : Word M Y Z) :
    IsReduced (.cons d arrow tail) ↔ ¬ arrow.IsUnit ∧ tail.startsDifferent d ∧ IsReduced tail := by
  constructor
  · intro irreducible
    refine ⟨?_, ?_, fun next step => irreducible (.cons d arrow next) (.inside arrow step)⟩
    · rintro ⟨equal, unit⟩
      cases equal
      have same := eq_of_heq unit
      cases same
      exact irreducible tail (.drop d tail)
    · cases tail with
      | nil => exact True.intro
      | cons e second rest =>
        intro same
        change d = e at same
        cases same
        exact irreducible _ (.fuse arrow second rest)
  · rintro ⟨nonunit, alternates, tailReduced⟩ _ step
    cases step with
    | drop => exact nonunit ⟨rfl, HEq.rfl⟩
    | fuse => exact alternates rfl
    | inside _ step => exact tailReduced _ step

theorem isReduced_iff (word : Word M X Y) : word.IsReduced ↔ word.Alternating ∧ ¬ word.HasUnit := by
  induction word with
  | nil endpoint => exact ⟨fun _ => ⟨True.intro, id⟩, fun _ => nil_reduced endpoint⟩
  | cons direction arrow tail ih =>
    rw [cons_reduced, ih]
    simp only [Alternating, HasUnit, not_or]
    exact ⟨fun ⟨unit, changes, alt, tailUnit⟩ => ⟨⟨changes, alt⟩, unit, tailUnit⟩,
      fun ⟨⟨changes, alt⟩, unit, tailUnit⟩ => ⟨unit, changes, alt, tailUnit⟩⟩

theorem alternating_reducible (word : Word M X Y) (alternates : word.Alternating) :
    (∃ next, Step word next) ↔ word.HasUnit := by
  classical
  constructor
  · rintro ⟨next, reduces⟩
    apply Classical.byContradiction
    intro noUnit
    exact ((isReduced_iff word).mpr ⟨alternates, noUnit⟩) next reduces
  · intro unit
    apply Classical.byContradiction
    intro none
    have normal : word.IsReduced := fun next reduces => none ⟨next, reduces⟩
    exact (isReduced_iff word).mp normal |>.2 unit

theorem reduce_append_left (first : Word M X Y) (next : Word M Y Z) :
    reduce ((reduce first).val.append next) = reduce (first.append next) :=
  (reduce_eq_of_steps ((toReduced first).append_right next)).symm

theorem reduce_append_right (first : Word M X Y) (next : Word M Y Z) :
    reduce (first.append (reduce next).val) = reduce (first.append next) :=
  (reduce_eq_of_steps ((toReduced next).append_left first)).symm

def Reduced.identity (X : C.Obj) : Reduced (M := M) X X := ⟨.nil X, nil_reduced X⟩

noncomputable def Reduced.thenDo (first : Reduced (M := M) X Y) (next : Reduced (M := M) Y Z) :
    Reduced (M := M) X Z :=
  reduce (first.val.append next.val)

/-- Composition is concatenation of the actual words followed by their
    unique reduction. -/
noncomputable def reducedCategory (M : Marking C) : SortCategory.{u,max u v} where
  Obj := C.Obj
  Hom := Reduced (M := M)
  id := Reduced.identity
  thenDo := Reduced.thenDo
  id_then first := reduce_reduced first
  then_id first := (congrArg reduce (append_nil first.val)).trans (reduce_reduced first)
  assoc first next last :=
    (reduce_append_left (first.val.append next.val) last.val).trans
      ((congrArg reduce (append_assoc first.val next.val last.val)).trans
        (reduce_append_right first.val (next.val.append last.val)).symm)

section Functors

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable {D : SortCategory.{w,z}} {E : SortCategory.{j,k}} (N : Marking D) (P : Marking E)
  (F : Functor C D) (G : Functor D E)
  (preserves : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (later : ∀ {X Y} (f : D.Hom X Y), N.weak f → P.weak (G.map f))

theorem map_identity (word : Word M X Y) :
    word.map M (Nerve.identity C) (fun _ good => good) = word := by
  induction word with
  | nil => rfl
  | cons direction arrow tail ih =>
    cases direction <;> exact congrArg (Word.cons _ arrow) ih

theorem alternating_map (word : Word M X Y) :
    (word.map N F preserves).Alternating ↔ word.Alternating := by
  induction word with
  | nil => rfl
  | cons direction arrow tail ih =>
    have first : (tail.map N F preserves).startsDifferent direction = tail.startsDifferent direction := by
      cases tail <;> rfl
    exact and_congr (iff_of_eq first) ih

theorem map_comp (word : Word M X Y) :
    (word.map N F preserves).map P G later =
      word.map P (F.comp G) (fun f good => later (F.map f) (preserves f good)) := by
  induction word with
  | nil => rfl
  | cons direction arrow tail ih =>
    cases direction <;> exact congrArg (Word.cons _ (Edge.map M P (F.comp G)
      (fun f good => later (F.map f) (preserves f good)) arrow)) ih

/-- A functor preserving the marked arrows acts on reduced hammocks by
    mapping whole columns and reducing again. -/
noncomputable def mapReduced : Functor (reducedCategory M) (reducedCategory N) where
  obj := F.obj
  map word := reduce (word.val.map N F preserves)
  map_id _ := reduce_reduced (Reduced.identity _)
  map_comp first next :=
    (reduce_map N F preserves (first.val.append next.val)).trans
      ((congrArg reduce (map_append N F preserves first.val next.val)).trans
        (reduce_append (first.val.map N F preserves) (next.val.map N F preserves)).symm)

theorem mapReduced_identity :
    mapReduced (M := M) M (Nerve.identity C) (fun _ good => good) = Nerve.identity (reducedCategory M) := by
  refine Functor.ext_pointwise (first := mapReduced _ _ _) (next := Nerve.identity _) (fun _ => rfl) ?_
  intro X Y word
  apply heq_of_eq
  have same := congrArg (fun w : Word M X Y => reduce w) (map_identity (M := M) word.val)
  exact same.trans (reduce_reduced word)

theorem mapReduced_comp :
    (mapReduced N F preserves).comp (mapReduced P G later) =
      mapReduced P (F.comp G) (fun f good => later (F.map f) (preserves f good)) := by
  refine Functor.ext_pointwise (first := (mapReduced N F preserves).comp (mapReduced P G later))
    (next := mapReduced P (F.comp G) _) (fun _ => rfl) ?_
  intro _ _ word
  exact heq_of_eq ((reduce_map P G later (word.val.map N F preserves)).trans
    (congrArg reduce (map_comp N P F G preserves later word.val)))

end Functors

end Word
end SyntacticCwF.Hammock
