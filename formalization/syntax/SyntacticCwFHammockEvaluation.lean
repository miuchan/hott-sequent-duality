import SyntacticCwFHammockColumns
import SyntacticCwFHammockReducedCategory

namespace SyntacticCwF.Hammock.Evaluation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v w z

section Words

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,z}} (M : Marking C) (F : Functor C D)

/-- The original marks are sent to isomorphisms in the ordinary
    target category. -/
abbrev Inverts : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), M.weak f → Nonempty (Inverse (E := D) (F.map f))

variable (inverts : Inverts M F)

private noncomputable def chosenInverse {X Y : C.Obj} (f : C.Hom X Y) (marked : M.weak f) :
    Inverse (E := D) (F.map f) :=
  Classical.choice (inverts f marked)

/-- Forward columns are evaluated directly and backward columns by
    the inverse of the original marked arrow. -/
noncomputable def edge {X Y : C.Obj} : ∀ {direction}, Edge M direction X Y → D.Hom (F.obj X) (F.obj Y)
  | .forward => F.map
  | .backward => fun f => (chosenInverse M F inverts f.val f.property).inv

theorem edge_identity (direction : Direction) (X : C.Obj) :
    edge M F inverts (Edge.identity M direction X) = D.id (F.obj X) := by
  cases direction
  · exact F.map_id X
  · exact Inverse.inv_of_id (chosenInverse M F inverts (C.id X) (M.identity X)) (F.map_id X)

theorem edge_join {X Y Z : C.Obj} {direction : Direction}
    (first : Edge M direction X Y) (next : Edge M direction Y Z) :
    edge M F inverts (Edge.join M first next) = D.thenDo (edge M F inverts first) (edge M F inverts next) := by
  cases direction
  · exact F.map_comp first next
  · exact Inverse.inverse_comp
      (chosenInverse M F inverts next.val next.property)
      (chosenInverse M F inverts first.val first.property)
      (chosenInverse M F inverts (C.thenDo next.val first.val) (M.compose next.property first.property))
      (F.map_comp next.val first.val).symm

/-- Evaluate an original, possibly unreduced word in the ordinary
    target, respecting the signed order of its edges. -/
noncomputable def word : ∀ {X Y : C.Obj}, Word M X Y → D.Hom (F.obj X) (F.obj Y)
  | _, _, .nil X => D.id (F.obj X)
  | _, _, .cons _ f tail => D.thenDo (edge M F inverts f) (word tail)

theorem word_append {X Y Z : C.Obj} (first : Word M X Y) (next : Word M Y Z) :
    word M F inverts (first.append next) = D.thenDo (word M F inverts first) (word M F inverts next) := by
  induction first with
  | nil => exact (D.id_then (word M F inverts next)).symm
  | cons _ head tail ih =>
    exact (congrArg (D.thenDo (edge M F inverts head)) (ih next)).trans
      (D.assoc (edge M F inverts head) (word M F inverts tail) (word M F inverts next)).symm

theorem word_step {X Y : C.Obj} {before after : Word M X Y} (step : Word.Step before after) :
    word M F inverts before = word M F inverts after := by
  induction step with
  | drop direction tail =>
    exact (congrArg (fun f => D.thenDo f (word M F inverts tail)) (edge_identity M F inverts direction _)).trans
      (D.id_then (word M F inverts tail))
  | fuse first next tail =>
    exact (D.assoc (edge M F inverts first) (edge M F inverts next) (word M F inverts tail)).symm.trans
      (congrArg (fun f => D.thenDo f (word M F inverts tail)) (edge_join M F inverts first next).symm)
  | inside head _ ih =>
    exact congrArg (D.thenDo (edge M F inverts head)) ih

theorem word_steps {X Y : C.Obj} {before after : Word M X Y} (steps : Word.Steps before after) :
    word M F inverts before = word M F inverts after := by
  induction steps with
  | refl => rfl
  | more first _ rest => exact (word_step M F inverts first).trans rest

theorem word_reduce {X Y : C.Obj} (f : Word M X Y) :
    word M F inverts (Word.reduce f).val = word M F inverts f :=
  (word_steps M F inverts (Word.toReduced f)).symm

/-- The degreewise ordinary evaluation is a functor on the actual
    category of reduced words. -/
noncomputable def reducedFunctor : Functor (Word.reducedCategory M) D where
  obj := F.obj
  map f := word M F inverts f.val
  map_id _ := rfl
  map_comp first next :=
    (word_reduce M F inverts (first.val.append next.val)).trans (word_append M F inverts first.val next.val)

end Words

section Rows

variable {C : SortCategory.{u,u}} {D : SortCategory.{w,z}} (M : Marking C) (F : Functor C D)
  (inverts : Inverts M F) {m n : Nat}

/-- Evaluate the original columns and transformations at the
    specified row of the ordinal diagram. -/
def rowView (row : Fin (n+1)) : Functor (Column.category M n) C where
  obj column := column.diagram.obj row
  map arrow := arrow.component row
  map_id _ := rfl
  map_comp _ _ := rfl

include inverts in
private theorem invertsAt (row : Fin (n+1)) :
    Inverts (Column.marking M n) ((rowView M row).comp F) :=
  fun arrow good => inverts (arrow.component row) (good row)

variable {A B T : Column M n}

/-- Evaluate an original hammock word at a specified row. -/
noncomputable def atRow (row : Fin (n+1)) (h : Word (Column.marking M n) A B) :
    D.Hom (F.obj (A.diagram.obj row)) (F.obj (B.diagram.obj row)) :=
  word (Column.marking M n) ((rowView M row).comp F) (invertsAt M F inverts row) h

private noncomputable def edgeAt (row : Fin (n+1)) {direction : Direction}
    (arrow : Edge (Column.marking M n) direction A B) :
    D.Hom (F.obj (A.diagram.obj row)) (F.obj (B.diagram.obj row)) :=
  edge (Column.marking M n) ((rowView M row).comp F) (invertsAt M F inverts row) arrow

private theorem edgeAt_natural {i j : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom i j) {direction : Direction}
    (arrow : Edge (Column.marking M n) direction A B) :
    D.thenDo (F.map (A.diagram.map vertical)) (edgeAt M F inverts j arrow) =
      D.thenDo (edgeAt M F inverts i arrow) (F.map (B.diagram.map vertical)) := by
  cases direction
  · exact (F.map_comp (A.diagram.map vertical) (arrow.component j)).symm.trans
      ((congrArg F.map (arrow.natural vertical)).trans (F.map_comp (arrow.component i) (B.diagram.map vertical)))
  · let x := F.map (A.diagram.map vertical)
    let y := F.map (B.diagram.map vertical)
    let f := F.map (arrow.val.component i)
    let g := F.map (arrow.val.component j)
    let lower := chosenInverse M F inverts (arrow.val.component i) (arrow.property i)
    let upper := chosenInverse M F inverts (arrow.val.component j) (arrow.property j)
    have commutes : D.thenDo y g = D.thenDo f x :=
      (F.map_comp (B.diagram.map vertical) (arrow.val.component j)).symm.trans
        ((congrArg F.map (arrow.val.natural vertical)).trans
          (F.map_comp (arrow.val.component i) (A.diagram.map vertical)))
    change D.thenDo x upper.inv = D.thenDo lower.inv y
    apply Inverse.cancel_right upper
    have first : D.thenDo (D.thenDo x upper.inv) g = x :=
      (D.assoc x upper.inv g).trans ((congrArg (D.thenDo x) upper.inv_forward).trans (D.then_id x))
    have next : D.thenDo (D.thenDo lower.inv y) g = x :=
      (D.assoc lower.inv y g).trans ((congrArg (D.thenDo lower.inv) commutes).trans
        ((D.assoc lower.inv f x).symm.trans
          ((congrArg (fun leg => D.thenDo leg x) lower.inv_forward).trans (D.id_then x))))
    exact first.trans next.symm

/-- Every marked vertical transition commutes with the evaluated
    whole word. Backward columns use the inverse of their actual
    commuting horizontal square. -/
theorem row_natural {i j : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom i j) :
    ∀ {source target : Column M n} (h : Word (Column.marking M n) source target),
      D.thenDo (F.map (source.diagram.map vertical)) (atRow M F inverts j h) =
        D.thenDo (atRow M F inverts i h) (F.map (target.diagram.map vertical))
  | _, _, .nil source =>
    (D.then_id (F.map (source.diagram.map vertical))).trans (D.id_then (F.map (source.diagram.map vertical))).symm
  | source, target, .cons (Y := middle) _ arrow tail => by
    let low := F.map (source.diagram.map vertical)
    let mid := F.map (middle.diagram.map vertical)
    let high := F.map (target.diagram.map vertical)
    let first := edgeAt M F inverts i arrow
    let next := edgeAt M F inverts j arrow
    let restFirst := atRow M F inverts i tail
    let restNext := atRow M F inverts j tail
    change D.thenDo low (D.thenDo next restNext) = D.thenDo (D.thenDo first restFirst) high
    calc
      _ = D.thenDo (D.thenDo low next) restNext := (D.assoc low next restNext).symm
      _ = D.thenDo (D.thenDo first mid) restNext :=
        congrArg (fun e => D.thenDo e restNext) (edgeAt_natural M F inverts vertical arrow)
      _ = D.thenDo first (D.thenDo mid restNext) := D.assoc first mid restNext
      _ = D.thenDo first (D.thenDo restFirst high) :=
        congrArg (D.thenDo first) (row_natural vertical tail)
      _ = _ := (D.assoc first restFirst high).symm

/-- Along a marked vertical transition the rows agree after
    conjugation by the actual images of the two outer vertical arrows. -/
theorem row_conjugate {i j : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom i j)
    (h : Word (Column.marking M n) A B) :
    atRow M F inverts j h =
      D.thenDo (chosenInverse M F inverts (A.diagram.map vertical) (A.marked vertical)).inv
        (D.thenDo (atRow M F inverts i h) (F.map (B.diagram.map vertical))) := by
  let lower := F.map (A.diagram.map vertical)
  let inverse := chosenInverse M F inverts (A.diagram.map vertical) (A.marked vertical)
  let upper := atRow M F inverts j h
  calc
    _ = D.thenDo (D.id _) upper := (D.id_then upper).symm
    _ = D.thenDo (D.thenDo inverse.inv lower) upper :=
      congrArg (fun leg => D.thenDo leg upper) inverse.inv_forward.symm
    _ = D.thenDo inverse.inv (D.thenDo lower upper) := D.assoc inverse.inv lower upper
    _ = _ := congrArg (D.thenDo inverse.inv) (row_natural M F inverts vertical h)

/-- At fixed constant endpoints each row computes literally the same
    ordinary arrow as row zero. -/
theorem atRow_eq_zero {X Y : C.Obj} (row : Fin (n+1))
    (h : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    atRow M F inverts row h = atRow M F inverts 0 h := by
  have agrees := row_natural M F inverts (i := 0) (j := row) ⟨Nat.zero_le row.val⟩ h
  change D.thenDo (F.map (C.id X)) (atRow M F inverts row h) =
    D.thenDo (atRow M F inverts 0 h) (F.map (C.id Y)) at agrees
  let upper : D.Hom (F.obj X) (F.obj Y) := atRow M F inverts row h
  let lower : D.Hom (F.obj X) (F.obj Y) := atRow M F inverts 0 h
  have first : D.thenDo (F.map (C.id X)) upper = upper :=
    (congrArg (fun f => D.thenDo f upper) (F.map_id X)).trans (D.id_then upper)
  have next : D.thenDo lower (F.map (C.id Y)) = lower :=
    (congrArg (D.thenDo lower) (F.map_id Y)).trans (D.then_id lower)
  exact first.symm.trans (agrees.trans next)

theorem atRow_append (row : Fin (n+1))
    (first : Word (Column.marking M n) A B) (next : Word (Column.marking M n) B T) :
    atRow M F inverts row (first.append next) =
      D.thenDo (atRow M F inverts row first) (atRow M F inverts row next) :=
  word_append (Column.marking M n) ((rowView M row).comp F) (invertsAt M F inverts row) first next

theorem atRow_reduce (row : Fin (n+1)) (h : Word (Column.marking M n) A B) :
    atRow M F inverts row (Word.reduce h).val = atRow M F inverts row h :=
  word_reduce (Column.marking M n) ((rowView M row).comp F) (invertsAt M F inverts row) h

/-- Evaluating a restricted raw word is exactly evaluation at the
    corresponding original row. -/
theorem atRow_restrict (shape : Nerve.OrdinalMap m n) (row : Fin (m+1)) :
    ∀ {source target : Column M n} (h : Word (Column.marking M n) source target),
      atRow M F inverts row
        (h.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ weak => Column.restrict_marked shape weak)) =
        atRow M F inverts (shape.value row) h
  | _, _, .nil _ => rfl
  | _, _, .cons direction arrow tail => by
    cases direction
    · exact congrArg (D.thenDo (edgeAt M F inverts (shape.value row) arrow)) (atRow_restrict shape row tail)
    · exact congrArg (D.thenDo (edgeAt M F inverts (shape.value row) arrow)) (atRow_restrict shape row tail)

variable {X Y Z : C.Obj}

/-- The ordinary evaluation of a reduced hammock with fixed endpoints. -/
noncomputable def atZero
    (h : Word.Reduced (M := Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    D.Hom (F.obj X) (F.obj Y) :=
  atRow M F inverts 0 h.val

theorem atZero_reduce (h : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    atZero M F inverts (Word.reduce h) = atRow M F inverts 0 h :=
  atRow_reduce M F inverts 0 h

/-- Evaluation is unchanged by any face or degeneracy, including
    the reduction performed after restricting the columns. -/
theorem atZero_restrict (shape : Nerve.OrdinalMap m n)
    (h : Word.Reduced (M := Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    atZero M F inverts ((Word.mapReduced (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ weak => Column.restrict_marked shape weak)).map h) = atZero M F inverts h :=
  (atRow_reduce M F inverts 0 _).trans
    ((atRow_restrict M F inverts shape 0 h.val).trans (atRow_eq_zero M F inverts (shape.value 0) h.val))

/-- Evaluating concatenation followed by reduction gives the exact
    composite in the original ordinary target. -/
theorem atZero_comp
    (first : Word.Reduced (M := Column.marking M n) (Column.constant M n X) (Column.constant M n Y))
    (next : Word.Reduced (M := Column.marking M n) (Column.constant M n Y) (Column.constant M n Z)) :
    atZero M F inverts (first.thenDo next) = D.thenDo (atZero M F inverts first) (atZero M F inverts next) :=
  (atRow_reduce M F inverts 0 _).trans (atRow_append M F inverts 0 first.val next.val)

theorem atZero_identity (X : C.Obj) :
    atZero M F inverts (Word.Reduced.identity (M := Column.marking M n) (Column.constant M n X)) = D.id (F.obj X) := rfl


/-- A single constant forward edge evaluates to the original image. -/
theorem atZero_singleForward (f : C.Hom X Y) :
    atZero M F inverts (Word.reduce (.cons .forward (Column.constantHom M n f)
      (Word.nil (M := Column.marking M n) (Column.constant M n Y)))) = F.map f :=
  (atZero_reduce M F inverts _).trans (D.then_id (F.map f))

/-- A single constant backward marked edge evaluates to any supplied
    inverse of that original image. -/
theorem atZero_singleBackward (f : C.Hom Y X) (marked : M.weak f) (inverse : Inverse (E := D) (F.map f)) :
    atZero M F inverts (Word.reduce (.cons .backward
      ⟨Column.constantHom M n f, Column.constant_marked M n marked⟩ (Word.nil (M := Column.marking M n) (Column.constant M n Y)))) = inverse.inv :=
  (atZero_reduce M F inverts _).trans
    ((D.then_id (chosenInverse M F inverts f marked).inv).trans ((chosenInverse M F inverts f marked).unique inverse))

/-- The two-column word reads exactly the ordinary fraction of the
    two original row-zero legs. -/
theorem atZero_twoColumns (apex : Column M n) (left : Column.Hom apex (Column.constant M n X))
    (marked : (Column.marking M n).weak left) (right : Column.Hom apex (Column.constant M n Y))
    (inverse : Inverse (E := D) (F.map (left.component 0))) :
    atZero M F inverts (Word.reduce (.cons .backward ⟨left, marked⟩
      (.cons .forward right (Word.nil (M := Column.marking M n) (Column.constant M n Y))))) =
      D.thenDo inverse.inv (F.map (right.component 0)) := by
  let original := chosenInverse M F inverts (left.component 0) (marked 0)
  have first : D.thenDo original.inv (D.thenDo (F.map (right.component 0)) (D.id (F.obj Y))) =
      D.thenDo original.inv (F.map (right.component 0)) :=
    congrArg (D.thenDo original.inv) (D.then_id (F.map (right.component 0)))
  exact (atZero_reduce M F inverts _).trans (first.trans
    (congrArg (fun f => D.thenDo f (F.map (right.component 0))) (original.unique inverse)))

end Rows

end SyntacticCwF.Hammock.Evaluation
