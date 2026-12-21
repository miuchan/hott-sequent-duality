import SyntacticCwFPathLocalization

namespace SyntacticCwF

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u v w t

/-- The chosen binary square used to name both whole endpoints. -/
structure ContextSquare (D : SortCategory.{u,v}) (Y : D.Obj) where
  total : D.Obj
  first : D.Hom total Y
  second : D.Hom total Y
  pair : ∀ {X : D.Obj}, D.Hom X Y → D.Hom X Y → D.Hom X total
  pair_first : ∀ {X : D.Obj} (a b : D.Hom X Y), D.thenDo (pair a b) first = a
  pair_second : ∀ {X : D.Obj} (a b : D.Hom X Y), D.thenDo (pair a b) second = b
  ext : ∀ {X : D.Obj} {a b : D.Hom X total},
    D.thenDo a first = D.thenDo b first → D.thenDo a second = D.thenDo b second → a = b

/-- Contextual path induction supplies the left lifting property of
    reflexivity. The two display certificates are the ordered endpoint
    telescope and its projection onto the first original endpoint. -/
structure DisplayPaths (C : Comprehension.{u,v,w,t}) where
  path : ∀ Y : C.contexts.Obj, ContextPath C.contexts Y
  square : ∀ Y : C.contexts.Obj, ContextSquare C.contexts Y
  ends : ∀ Y : C.contexts.Obj, C.contexts.Hom (path Y).total (square Y).total
  ends_first : ∀ Y, C.contexts.thenDo (ends Y) (square Y).first = (path Y).source
  ends_second : ∀ Y, C.contexts.thenDo (ends Y) (square Y).second = (path Y).target
  endDisplay : ∀ Y, Telescope C (square Y).total (path Y).total
  endProjection : ∀ Y, (endDisplay Y).projection = ends Y
  sourceDisplay : ∀ Y, Telescope C Y (path Y).total
  sourceProjection : ∀ Y, (sourceDisplay Y).projection = (path Y).source
  reflexivity : ∀ Y, C.LiftsProjections (path Y).refl

/-- The empty context and the display presenting each context over it. -/
structure TerminalTelescopes (C : Comprehension.{u,v,w,t}) where
  empty : C.contexts.Obj
  forget : ∀ X, C.contexts.Hom X empty
  unique : ∀ {X} (f : C.contexts.Hom X empty), f = forget X
  context : ∀ X, Telescope C empty X
  context_projection : ∀ X, (context X).projection = forget X

namespace DisplayPaths

variable {C : Comprehension.{u,v,w,t}} (paths : DisplayPaths C)

local infixr:70 " ≫ " => C.contexts.thenDo

/-- Extend a whole path tuple along a substitution with the display LLP.
    Each endpoint is prescribed independently over the destination. -/
theorem extend {X Z Y : C.contexts.Obj} {i : C.contexts.Hom X Z} (lifts : C.LiftsProjections i)
    (a b : C.contexts.Hom Z Y) (initial : C.contexts.Hom X (paths.path Y).total)
    (onFirst : initial ≫ (paths.path Y).source = i ≫ a)
    (onSecond : initial ≫ (paths.path Y).target = i ≫ b) :
    ∃ whole : C.contexts.Hom Z (paths.path Y).total,
      i ≫ whole = initial ∧ whole ≫ (paths.path Y).source = a ∧ whole ≫ (paths.path Y).target = b := by
  let square := paths.square Y
  let goal := square.pair a b
  have commutes : i ≫ goal = initial ≫ (paths.endDisplay Y).projection := by
    rw [paths.endProjection Y]
    apply square.ext
    · exact (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo i) (square.pair_first a b)).trans
        (onFirst.symm.trans (((C.contexts.assoc _ _ _).trans (congrArg (C.contexts.thenDo initial) (paths.ends_first Y))).symm)))
    · exact (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo i) (square.pair_second a b)).trans
        (onSecond.symm.trans (((C.contexts.assoc _ _ _).trans (congrArg (C.contexts.thenDo initial) (paths.ends_second Y))).symm)))
  obtain ⟨whole, readsDiagonal, reads⟩ := (paths.endDisplay Y).leftLifts lifts initial goal commutes
  have endpoints : whole ≫ paths.ends Y = goal := (congrArg (C.contexts.thenDo whole) (paths.endProjection Y)).symm.trans reads
  exact ⟨whole, readsDiagonal,
    (congrArg (C.contexts.thenDo whole) (paths.ends_first Y)).symm.trans
      ((C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ square.first) endpoints).trans (square.pair_first a b))),
    (congrArg (C.contexts.thenDo whole) (paths.ends_second Y)).symm.trans
      ((C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ square.second) endpoints).trans (square.pair_second a b)))⟩

/-- Reversal is built by extending reflexivity to the swapped
    endpoints, including exact judgmental endpoints. -/
theorem reverse {X Y : C.contexts.Obj} {f g : C.contexts.Hom X Y} (same : (paths.path Y).Rel f g) :
    (paths.path Y).Rel g f := by
  let p := paths.path Y
  obtain ⟨given, left, right⟩ := same
  obtain ⟨move, _, readsLeft, readsRight⟩ := paths.extend (paths.reflexivity Y) p.target p.source p.refl
    (p.refl_source.trans p.refl_target.symm) (p.refl_target.trans p.refl_source.symm)
  exact ⟨given ≫ move, (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo given) readsLeft).trans right),
    (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo given) readsRight).trans left)⟩

theorem map {X Y Z : C.contexts.Obj} {f g : C.contexts.Hom X Y} (arrow : C.contexts.Hom Y Z) (same : (paths.path Y).Rel f g) :
    (paths.path Z).Rel (f ≫ arrow) (g ≫ arrow) := by
  let p := paths.path Y
  let q := paths.path Z
  obtain ⟨given, left, right⟩ := same
  obtain ⟨graph, lower, upper⟩ := q.reflexive arrow
  have start : p.refl ≫ p.source ≫ arrow = arrow :=
    (C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ arrow) p.refl_source).trans (C.contexts.id_then _))
  have finish : p.refl ≫ p.target ≫ arrow = arrow :=
    (C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ arrow) p.refl_target).trans (C.contexts.id_then _))
  obtain ⟨whole, _, first, next⟩ := paths.extend (paths.reflexivity Y) (p.source ≫ arrow) (p.target ≫ arrow)
    graph (lower.trans start.symm) (upper.trans finish.symm)
  exact ⟨given ≫ whole,
    (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo given) first).trans
      ((C.contexts.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ arrow) left))),
    (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo given) next).trans
      ((C.contexts.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ arrow) right)))⟩

theorem contract (Y : C.contexts.Obj) :
    (paths.path (paths.path Y).total).Rel ((paths.path Y).source ≫ (paths.path Y).refl) (C.contexts.id (paths.path Y).total) := by
  let p := paths.path Y
  obtain ⟨graph, lower, upper⟩ := (paths.path p.total).reflexive p.refl
  have fromSource : p.refl ≫ p.source ≫ p.refl = p.refl :=
    (C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ p.refl) p.refl_source).trans (C.contexts.id_then _))
  obtain ⟨whole, _, left, right⟩ := paths.extend (paths.reflexivity Y) (p.source ≫ p.refl) (C.contexts.id p.total)
    graph (lower.trans fromSource.symm) (upper.trans (C.contexts.then_id _).symm)
  exact ⟨whole, left, right⟩

section Concatenation

variable (products : DependentProducts C)

include products in
/-- For concatenation, pull reflexivity back along the actual
    telescope of possible second paths. Π abstraction preserves the
    extension property there. Then extend the prescribed second path
    with its original endpoint held fixed. -/
theorem concatenate {X Y : C.contexts.Obj} {f g h : C.contexts.Hom X Y}
    (first : (paths.path Y).Rel f g) (next : (paths.path Y).Rel g h) :
    (paths.path Y).Rel f h := by
  let p := paths.path Y
  let both := (paths.sourceDisplay Y).reindex p.target
  let special := both.telescope.reindex p.refl
  let a := special.pullback.right
  let left := both.pullback.left
  let right := both.pullback.right
  have lifted : C.LiftsProjections a := both.telescope.lifted_lifts products p.refl (paths.reflexivity Y)
  have boundary : a ≫ left = special.pullback.left ≫ p.refl :=
    (congrArg (C.contexts.thenDo a) both.projection_eq).symm.trans special.pullback.square.symm
  have shared : left ≫ p.target = right ≫ p.source :=
    both.pullback.square.trans (congrArg (C.contexts.thenDo right) (paths.sourceProjection Y))
  have firstBoundary : (a ≫ right) ≫ p.source = a ≫ left ≫ p.source := by
    calc
      _ = a ≫ left ≫ p.target := (C.contexts.assoc _ _ _).trans (congrArg (C.contexts.thenDo a) shared.symm)
      _ = special.pullback.left := (C.contexts.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ p.target) boundary).trans
          ((C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo special.pullback.left) p.refl_target).trans (C.contexts.then_id _))))
      _ = a ≫ left ≫ p.source := ((C.contexts.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ p.source) boundary).trans
          ((C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo special.pullback.left) p.refl_source).trans (C.contexts.then_id _))))).symm
  obtain ⟨merged, _, atStart, atEnd⟩ := paths.extend lifted (left ≫ p.source) (right ≫ p.target)
    (a ≫ right) firstBoundary (C.contexts.assoc _ _ _)
  obtain ⟨firstPath, lower, middle⟩ := first
  obtain ⟨nextPath, middle', upper⟩ := next
  have fits : firstPath ≫ p.target = nextPath ≫ (paths.sourceDisplay Y).projection :=
    middle.trans (middle'.symm.trans (congrArg (C.contexts.thenDo nextPath) (paths.sourceProjection Y)).symm)
  let paired := both.pullback.lift firstPath nextPath fits
  exact ⟨paired ≫ merged,
    (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo paired) atStart).trans
      ((C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ p.source) (both.pullback.lift_left _ _ _)).trans lower))),
    (C.contexts.assoc _ _ _).trans ((congrArg (C.contexts.thenDo paired) atEnd).trans
      ((C.contexts.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ p.target) (both.pullback.lift_right _ _ _)).trans upper)))⟩

/-- All path operations used by the ordinary syntactic localization
    follow from the original finite displays and Π lifting. -/
def toPathObjects : PathObjects C.contexts :=
  ⟨paths.path, paths.reverse, paths.concatenate products, paths.map, paths.contract⟩

/-- A context substitution with the display LLP has one inverse,
    judgmentally on one side and up to the chosen whole path on the
    other. This derives the weakness of anodyne maps without assuming it. -/
theorem weak_of_lifts (terminal : TerminalTelescopes C) {X Y : C.contexts.Obj}
    (i : C.contexts.Hom X Y) (lifts : C.LiftsProjections i) : (paths.toPathObjects products).Weak i := by
  have base := (terminal.unique (i ≫ terminal.forget Y)).trans
    (terminal.unique (C.contexts.id X ≫ (terminal.context X).projection)).symm
  obtain ⟨retract, retracts, _⟩ := (terminal.context X).leftLifts lifts
    (C.contexts.id X) (terminal.forget Y) base
  let P := paths.path Y
  obtain ⟨named, first, next⟩ := P.reflexive i
  have diagonal : i ≫ retract ≫ i = i :=
    (C.contexts.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ i) retracts).trans (C.contexts.id_then _))
  obtain ⟨lift, _, lower, upper⟩ := paths.extend lifts (retract ≫ i) (C.contexts.id Y) named
    (first.trans diagonal.symm) (next.trans (C.contexts.then_id _).symm)
  exact ⟨retract, retracts ▸ (paths.path X).reflexive _, ⟨lift, lower, upper⟩⟩

end Concatenation
end DisplayPaths
end SyntacticCwF
