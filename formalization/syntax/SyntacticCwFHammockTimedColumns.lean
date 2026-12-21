import SyntacticCwFHammockFunctoriality

namespace SyntacticCwF.Hammock.TimedColumns

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D)
  (F G : Functor C D) (change : Transformation F G)
  (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (next : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f))
  (cross : ∀ X, N.weak (change.component X))

private abbrev atSide (side : Bool) (x : C.Obj) := if side then G.obj x else F.obj x

private def along {x y : C.Obj} (f : C.Hom x y) {a b : Bool} (step : Nerve.TimeArrow a b) :
    D.Hom (atSide F G a x) (atSide F G b y) :=
  match step with
  | .stay false => F.map f
  | .stay true => G.map f
  | .cross => D.thenDo (F.map f) (change.component y)

include first next cross in
private theorem along_marked {x y : C.Obj} (f : C.Hom x y) (weak : M.weak f) {a b : Bool}
    (step : Nerve.TimeArrow a b) : N.weak (along F G change f step) := by
  cases step with
  | stay =>
    cases a
    · exact first f weak
    · exact next f weak
  | cross => exact N.compose (first f weak) (cross y)

private abbrev phase {n : Nat} (time : Nerve.OrdinalMap n 1) (i : Fin (n+1)) : Bool :=
  if (time.value i).val = 0 then false else true

/-- The actual nerve homotopy of a marked column, with all intermediate
    vertical edges still marked. The crossing edge is the original first
    vertical map followed by the component of the transformation. -/
def column {n : Nat} (time : Nerve.OrdinalMap n 1) (old : Column M n) : Column N n where
  diagram := Nerve.homotopy change old.diagram time
  marked arrow := along_marked M N F G change first next cross (old.diagram.map arrow) (old.marked arrow) _

private def sideMap {x y : C.Obj} (f : C.Hom x y) : (side : Bool) → D.Hom (atSide F G side x) (atSide F G side y)
  | false => F.map f
  | true => G.map f

include first next in
private theorem sideMap_marked {x y : C.Obj} (f : C.Hom x y) (weak : M.weak f) (side : Bool) :
    N.weak (sideMap F G f side) := by
  cases side
  · exact first f weak
  · exact next f weak

private theorem sideSquare {A B X Y : C.Obj}
    (v : C.Hom A B) (w : C.Hom X Y) (s : C.Hom A X) (t : C.Hom B Y)
    (commutes : C.thenDo v t = C.thenDo s w) {a b : Bool} (step : Nerve.TimeArrow a b) :
    D.thenDo (along F G change v step) (sideMap F G t b) =
      D.thenDo (sideMap F G s a) (along F G change w step) := by
  cases step with
  | stay =>
    cases a
    · exact (F.map_comp v t).symm.trans ((congrArg F.map commutes).trans (F.map_comp s w))
    · exact (G.map_comp v t).symm.trans ((congrArg G.map commutes).trans (G.map_comp s w))
  | cross =>
    change D.thenDo (D.thenDo (F.map v) (change.component B)) (G.map t) =
      D.thenDo (F.map s) (D.thenDo (F.map w) (change.component Y))
    calc
      _ = D.thenDo (F.map v) (D.thenDo (change.component B) (G.map t)) := D.assoc _ _ _
      _ = D.thenDo (F.map v) (D.thenDo (F.map t) (change.component Y)) :=
        congrArg (D.thenDo (F.map v)) (change.natural t).symm
      _ = D.thenDo (D.thenDo (F.map v) (F.map t)) (change.component Y) := (D.assoc _ _ _).symm
      _ = D.thenDo (D.thenDo (F.map s) (F.map w)) (change.component Y) :=
        congrArg (fun map => D.thenDo map (change.component Y))
          ((F.map_comp v t).symm.trans ((congrArg F.map commutes).trans (F.map_comp s w)))
      _ = _ := D.assoc _ _ _

variable {n : Nat} (time : Nerve.OrdinalMap n 1)

private def horizontal {old new : Column M n} (f : Column.Hom old new) :
    Column.Hom (column M N F G change first next cross time old) (column M N F G change first next cross time new) where
  component i := sideMap F G (f.component i) (phase time i)
  natural {i j} v := sideSquare F G change (old.diagram.map v) (new.diagram.map v) (f.component i) (f.component j)
    (f.natural v) _

/-- Choosing the indicated functor in each original row acts on the
    actual degree category of columns and commuting maps. -/
def functor : Functor (Column.category M n) (Column.category N n) where
  obj := column M N F G change first next cross time
  map := horizontal M N F G change first next cross time
  map_id old := Column.hom_ext fun i => by
    change sideMap F G (C.id (old.diagram.obj i)) (phase time i) = D.id (atSide F G (phase time i) (old.diagram.obj i))
    cases phase time i
    · exact F.map_id _
    · exact G.map_id _
  map_comp f g := Column.hom_ext fun i => by
    change sideMap F G (C.thenDo (f.component i) (g.component i)) (phase time i) =
      D.thenDo (sideMap F G (f.component i) (phase time i)) (sideMap F G (g.component i) (phase time i))
    cases phase time i
    · exact F.map_comp _ _
    · exact G.map_comp _ _

theorem preserves {old new : Column M n} (f : Column.Hom old new) (weak : (Column.marking M n).weak f) :
    (Column.marking N n).weak ((functor M N F G change first next cross time).map f) :=
  fun i => sideMap_marked M N F G first next (f.component i) (weak i) (phase time i)

private def before (x : C.Obj) : (side : Bool) → D.Hom (F.obj x) (atSide F G side x)
  | false => D.id (F.obj x)
  | true => change.component x

private def after (x : C.Obj) : (side : Bool) → D.Hom (atSide F G side x) (G.obj x)
  | false => change.component x
  | true => D.id (G.obj x)

private theorem before_natural {x y : C.Obj} (f : C.Hom x y) {a b : Bool} (step : Nerve.TimeArrow a b) :
    D.thenDo (F.map f) (before F G change y b) = D.thenDo (before F G change x a) (along F G change f step) := by
  cases step with
  | stay =>
    cases a
    · exact (D.then_id _).trans (D.id_then _).symm
    · exact change.natural f
  | cross => exact (D.id_then _).symm

private theorem after_natural {x y : C.Obj} (f : C.Hom x y) {a b : Bool} (step : Nerve.TimeArrow a b) :
    D.thenDo (along F G change f step) (after F G change y b) = D.thenDo (after F G change x a) (G.map f) := by
  cases step with
  | stay =>
    cases a
    · exact change.natural f
    · exact (D.then_id _).trans (D.id_then _).symm
  | cross => exact (D.then_id _).trans (change.natural f)

/-- The forward entrance from the constant F-end into the timed column
    of the original endpoint. -/
def enter (x : C.Obj) :
    Column.Hom (Column.constant N n (F.obj x)) (column M N F G change first next cross time (Column.constant M n x)) where
  component i := before F G change x (phase time i)
  natural _ := (congrArg (fun f => D.thenDo f (before F G change x _)) (F.map_id x).symm).trans
    (before_natural F G change (C.id x) _)

/-- The forward exit from the timed column of the original endpoint
    to its constant G-end. -/
def leave (x : C.Obj) :
    Column.Hom (column M N F G change first next cross time (Column.constant M n x)) (Column.constant N n (G.obj x)) where
  component i := after F G change x (phase time i)
  natural _ := (after_natural F G change (C.id x) _).trans
    (congrArg (D.thenDo (after F G change x _)) (G.map_id x))

theorem restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (Column.restrictFunctor M shape).comp (functor M N F G change first next cross (shape.comp time)) =
      (functor M N F G change first next cross time).comp (Column.restrictFunctor N shape) := rfl

theorem restrict_enter {m : Nat} (shape : Nerve.OrdinalMap m n) (x : C.Obj) :
    Column.restrictHom (enter M N F G change first next cross time x) shape =
      enter M N F G change first next cross (shape.comp time) x := rfl

theorem restrict_leave {m : Nat} (shape : Nerve.OrdinalMap m n) (x : C.Obj) :
    Column.restrictHom (leave M N F G change first next cross time x) shape =
      leave M N F G change first next cross (shape.comp time) x := rfl

theorem zero_eq :
    functor M N F G change first next cross (Nerve.constantTime n false) =
      Column.mapFunctor N F first n := by
  let rows (x : Column M n) : column M N F G change first next cross (Nerve.constantTime n false) x =
      Column.mapColumn N F first x := Column.ext (Nerve.homotopy_zero change x.diagram)
  apply Functor.ext_pointwise rows
  intro x y f
  exact Column.hom_heq (rows x) (rows y) (fun _ => HEq.rfl)

theorem one_eq :
    functor M N F G change first next cross (Nerve.constantTime n true) =
      Column.mapFunctor N G next n := by
  let rows (x : Column M n) : column M N F G change first next cross (Nerve.constantTime n true) x =
      Column.mapColumn N G next x := Column.ext (Nerve.homotopy_one change x.diagram)
  apply Functor.ext_pointwise rows
  intro x y f
  exact Column.hom_heq (rows x) (rows y) (fun _ => HEq.rfl)

theorem zero_column (x : C.Obj) :
    column M N F G change first next cross (Nerve.constantTime n false) (Column.constant M n x) =
      Column.constant N n (F.obj x) :=
  (congrArg (fun f : Functor (Column.category M n) (Column.category N n) => f.obj (Column.constant M n x))
    (zero_eq M N F G change first next cross)).trans
    (Column.map_constant N F first n x)

theorem one_column (x : C.Obj) :
    column M N F G change first next cross (Nerve.constantTime n true) (Column.constant M n x) =
      Column.constant N n (G.obj x) :=
  (congrArg (fun f : Functor (Column.category M n) (Column.category N n) => f.obj (Column.constant M n x))
    (one_eq M N F G change first next cross)).trans
    (Column.map_constant N G next n x)

theorem zero_enter (x : C.Obj) :
    HEq (enter M N F G change first next cross (Nerve.constantTime n false) x)
      (Column.identity (Column.constant N n (F.obj x))) :=
  Column.hom_heq rfl (zero_column M N F G change first next cross x) (fun _ => HEq.rfl)

theorem zero_leave (x : C.Obj) :
    HEq (leave M N F G change first next cross (Nerve.constantTime n false) x)
      (Column.constantHom N n (change.component x)) :=
  Column.hom_heq (zero_column M N F G change first next cross x) rfl (fun _ => HEq.rfl)

theorem one_enter (x : C.Obj) :
    HEq (enter M N F G change first next cross (Nerve.constantTime n true) x)
      (Column.constantHom N n (change.component x)) :=
  Column.hom_heq rfl (one_column M N F G change first next cross x) (fun _ => HEq.rfl)

theorem one_leave (x : C.Obj) :
    HEq (leave M N F G change first next cross (Nerve.constantTime n true) x)
      (Column.identity (Column.constant N n (G.obj x))) :=
  Column.hom_heq (one_column M N F G change first next cross x) rfl (fun _ => HEq.rfl)

/-- The timed column has its canonical marked map to the last
    column for an arbitrary original vertical diagram. -/
def toLast (old : Column M n) :
    Column.Hom (column M N F G change first next cross time old) (Column.mapColumn N G next old) where
  component i := after F G change (old.diagram.obj i) (phase time i)
  natural arrow := after_natural F G change (old.diagram.map arrow) _

theorem toLast_marked (old : Column M n) :
    (Column.marking N n).weak (toLast M N F G change first next cross time old) := by
  intro i
  change N.weak (after F G change (old.diagram.obj i) (phase time i))
  cases phase time i
  · exact cross _
  · exact N.identity _

/-- A dependent predicate on a timed return holds when it holds
    separately for the original comparison and the last identity.
    The two possible source objects are retained in the predicate. -/
theorem toLast_component_cases (old : Column M n) (i : Fin (n+1))
    (valid : ∀ {A : D.Obj}, D.Hom A (G.obj (old.diagram.obj i)) → Prop)
    (fromFirst : valid (change.component (old.diagram.obj i)))
    (fromLast : valid (D.id (G.obj (old.diagram.obj i)))) :
    valid ((toLast M N F G change first next cross time old).component i) := by
  change valid (after F G change (old.diagram.obj i) (phase time i))
  cases phase time i
  · exact fromFirst
  · exact fromLast

theorem restrict_toLast {m : Nat} (shape : Nerve.OrdinalMap m n) (old : Column M n) :
    Column.restrictHom (toLast M N F G change first next cross time old) shape =
      toLast M N F G change first next cross (shape.comp time) (old.restrict shape) := rfl

theorem zero_toLast (old : Column M n) :
    HEq (toLast M N F G change first next cross (Nerve.constantTime n false) old)
      (show Column.Hom (Column.mapColumn N F first old) (Column.mapColumn N G next old) from
        ⟨fun i => change.component (old.diagram.obj i), fun arrow => change.natural (old.diagram.map arrow)⟩) :=
  Column.hom_heq (Column.ext (Nerve.homotopy_zero change old.diagram)) rfl (fun _ => HEq.rfl)

theorem one_toLast (old : Column M n) :
    HEq (toLast M N F G change first next cross (Nerve.constantTime n true) old)
      (Column.identity (Column.mapColumn N G next old)) :=
  Column.hom_heq (Column.ext (Nerve.homotopy_one change old.diagram)) rfl (fun _ => HEq.rfl)


/-- The first whole column has its canonical map to the timed column. -/
def fromFirst (old : Column M n) :
    Column.Hom (Column.mapColumn N F first old) (column M N F G change first next cross time old) where
  component i := before F G change (old.diagram.obj i) (phase time i)
  natural arrow := before_natural F G change (old.diagram.map arrow) _

/-- The only row maps in this entrance are the first identities and
    the actual components of the given transformation. -/
theorem fromFirst_component_cases (old : Column M n) (i : Fin (n+1))
    (valid : ∀ {A : D.Obj}, D.Hom (F.obj (old.diagram.obj i)) A → Prop)
    (fromFirst : valid (D.id (F.obj (old.diagram.obj i))))
    (fromLast : valid (change.component (old.diagram.obj i))) :
    valid ((TimedColumns.fromFirst M N F G change first next cross time old).component i) := by
  change valid (before F G change (old.diagram.obj i) (phase time i))
  cases phase time i
  · exact fromFirst
  · exact fromLast

theorem restrict_fromFirst {m : Nat} (shape : Nerve.OrdinalMap m n) (old : Column M n) :
    Column.restrictHom (fromFirst M N F G change first next cross time old) shape =
      fromFirst M N F G change first next cross (shape.comp time) (old.restrict shape) := rfl

theorem zero_fromFirst (old : Column M n) :
    HEq (fromFirst M N F G change first next cross (Nerve.constantTime n false) old)
      (Column.identity (Column.mapColumn N F first old)) :=
  Column.hom_heq rfl (Column.ext (Nerve.homotopy_zero change old.diagram)) (fun _ => HEq.rfl)

theorem one_fromFirst (old : Column M n) :
    HEq (fromFirst M N F G change first next cross (Nerve.constantTime n true) old)
      (show Column.Hom (Column.mapColumn N F first old) (Column.mapColumn N G next old) from
        ⟨fun i => change.component (old.diagram.obj i), fun arrow => change.natural (old.diagram.map arrow)⟩) :=
  Column.hom_heq rfl (Column.ext (Nerve.homotopy_one change old.diagram)) (fun _ => HEq.rfl)



/-- Read the component of a timed return at a specified lower row. -/
theorem toLast_zero (old : Column M n) (i : Fin (n+1)) (side : time.value i = 0) :
    HEq ((toLast M N F G change first next cross time old).component i) (change.component (old.diagram.obj i)) := by
  change HEq (after F G change (old.diagram.obj i) (phase time i)) _
  have atZero : phase time i = false :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atZero]
  rfl

theorem toLast_one (old : Column M n) (i : Fin (n+1)) (side : time.value i = 1) :
    HEq ((toLast M N F G change first next cross time old).component i) (D.id (G.obj (old.diagram.obj i))) := by
  change HEq (after F G change (old.diagram.obj i) (phase time i)) _
  have atOne : phase time i = true :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atOne]
  rfl

theorem fromFirst_zero (old : Column M n) (i : Fin (n+1)) (side : time.value i = 0) :
    HEq ((fromFirst M N F G change first next cross time old).component i) (D.id (F.obj (old.diagram.obj i))) := by
  change HEq (before F G change (old.diagram.obj i) (phase time i)) _
  have atZero : phase time i = false :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atZero]
  rfl

theorem fromFirst_one (old : Column M n) (i : Fin (n+1)) (side : time.value i = 1) :
    HEq ((fromFirst M N F G change first next cross time old).component i) (change.component (old.diagram.obj i)) := by
  change HEq (before F G change (old.diagram.obj i) (phase time i)) _
  have atOne : phase time i = true :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atOne]
  rfl

section Between

variable (H I : Functor C D) (changeRight : Transformation H I)
  (leftMarked : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (H.map f))
  (rightMarked : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (I.map f))
  (changeMarked : ∀ X, N.weak (changeRight.component X))
  (lower : Transformation F H) (upper : Transformation G I)
  (square : ∀ x, D.thenDo (change.component x) (upper.component x) =
    D.thenDo (lower.component x) (changeRight.component x))

private def betweenRow (x : C.Obj) : (side : Bool) → D.Hom (atSide F G side x) (atSide H I side x)
  | false => lower.component x
  | true => upper.component x

include square in
private theorem between_natural {x y : C.Obj} (f : C.Hom x y) {a b : Bool} (step : Nerve.TimeArrow a b) :
    D.thenDo (along F G change f step) (betweenRow F G H I lower upper y b) =
      D.thenDo (betweenRow F G H I lower upper x a) (along H I changeRight f step) := by
  cases step with
  | stay =>
    cases a
    · exact lower.natural f
    · exact upper.natural f
  | cross =>
    change D.thenDo (D.thenDo (F.map f) (change.component y)) (upper.component y) =
      D.thenDo (lower.component x) (D.thenDo (H.map f) (changeRight.component y))
    exact (D.assoc _ _ _).trans ((congrArg (D.thenDo (F.map f)) (square y)).trans
      ((D.assoc _ _ _).symm.trans ((congrArg (fun g => D.thenDo g (changeRight.component y))
        (lower.natural f)).trans (D.assoc _ _ _))))

/-- An exact square of transformations gives a map between two timed
    moving columns, with all cross-time squares supplied by naturality. -/
def between (old : Column M n) :
    Column.Hom (column M N F G change first next cross time old)
      (column M N H I changeRight leftMarked rightMarked changeMarked time old) where
  component i := betweenRow F G H I lower upper (old.diagram.obj i) (phase time i)
  natural arrow := between_natural F G change H I changeRight lower upper square (old.diagram.map arrow) _

theorem between_marked (V : Marking D) (old : Column M n)
    (lowerMark : ∀ i, V.weak (lower.component i)) (upperMark : ∀ i, V.weak (upper.component i))
    (i : Fin (n+1)) : V.weak
      ((between M N F G change first next cross time H I changeRight leftMarked rightMarked changeMarked
        lower upper square old).component i) := by
  change V.weak (betweenRow F G H I lower upper (old.diagram.obj i) (phase time i))
  cases phase time i
  · exact lowerMark _
  · exact upperMark _

theorem between_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) (old : Column M n) :
    Column.restrictHom (between M N F G change first next cross time H I changeRight leftMarked rightMarked changeMarked
      lower upper square old) shape =
      between M N F G change first next cross (shape.comp time) H I changeRight leftMarked rightMarked changeMarked
        lower upper square (old.restrict shape) := rfl


/-- Evaluate an actual square of timed transformations in a lower
    row of any mixed-time simplex. -/
theorem between_zero (old : Column M n) (i : Fin (n+1)) (side : time.value i = 0) :
    HEq ((between M N F G change first next cross time H I changeRight leftMarked rightMarked changeMarked
      lower upper square old).component i) (lower.component (old.diagram.obj i)) := by
  change HEq (betweenRow F G H I lower upper (old.diagram.obj i) (phase time i)) _
  have atZero : phase time i = false :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atZero]
  rfl

theorem between_one (old : Column M n) (i : Fin (n+1)) (side : time.value i = 1) :
    HEq ((between M N F G change first next cross time H I changeRight leftMarked rightMarked changeMarked
      lower upper square old).component i) (upper.component (old.diagram.obj i)) := by
  change HEq (betweenRow F G H I lower upper (old.diagram.obj i) (phase time i)) _
  have atOne : phase time i = true :=
    congrArg (fun k : Fin 2 => if k.val = 0 then false else true) side
  rw [atOne]
  rfl

end Between


end SyntacticCwF.Hammock.TimedColumns
