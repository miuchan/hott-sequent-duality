import SyntacticCwFHammockLowCompression

namespace SyntacticCwF.Hammock.LowCompression.IdentitySeam

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u
variable {C : SortCategory.{u,u}} (M : Marking C) (k l : Nat) (X Y : C.Obj)
local infixr:70 " ≫ " => C.thenDo

/-- A short row has the two forward strings joined by their actual
    final edge, with no intervening backward edge. -/
structure Short where
  initial : Nerve.Simplex C k
  left : C.Hom (initial.obj 0) X
  leftMarked : M.weak left
  suffix : Nerve.Simplex C l
  finish : suffix.obj (Fin.last l) = Y
  join : C.Hom (initial.obj (Fin.last k)) (suffix.obj 0)

variable {M k l X Y}

namespace Short

/-- Duplicate the original seam vertex and insert its literal
    backward identity, keeping every original vertex and arrow. -/
def insert (row : Short M k l X Y) : Row M k l X Y :=
  ⟨row.initial, row.suffix.obj 0, row.join, row.left, row.leftMarked, row.suffix,
    row.finish, C.id _, M.identity _⟩

/-- Short ladders are exactly the original strict ladders of their
    identity-inserted rows. The backward square forces the two copies
    of the seam to use the same original vertical arrow. -/
def category (M : Marking C) (k l : Nat) (X Y : C.Obj) : SortCategory.{u,u} where
  Obj := Short M k l X Y
  Hom a b := Row.Move a.insert b.insert
  id a := (Row.category M k l X Y).id a.insert
  thenDo a b := (Row.category M k l X Y).thenDo a b
  id_then f := (Row.category M k l X Y).id_then f
  then_id f := (Row.category M k l X Y).then_id f
  assoc f g h := (Row.category M k l X Y).assoc f g h

def insertion (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (category M k l X Y) (Row.category M k l X Y) where
  obj := insert
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem seamMove {first next : Short M k l X Y} (move : Row.Move first.insert next.insert) :
    move.tip = move.suffix.component 0 :=
  (C.id_then move.tip).symm.trans (move.backward.symm.trans (C.then_id (move.suffix.component 0)))

end Short

variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)

/-- An actual decoration of an identity-inserted row, with the
    original entry simultaneously splitting the two named legs. -/
structure Object (M : Marking C) (k l : Nat) (X Y : C.Obj) where
  short : Short M k l X Y
  apex : C.Obj
  cover : C.Hom apex (short.suffix.obj 0)
  coverCertified : V cover
  exit : C.Hom apex (short.suffix.obj 0)
  enter : C.Hom (short.suffix.obj 0) apex
  enterMarked : M.weak enter
  coverRead : enter ≫ cover = C.id (short.suffix.obj 0)
  exitRead : enter ≫ exit = C.id (short.suffix.obj 0)

variable {V}

/-- Its underlying decoration in the original positive-length
    zigzag category, with the same literal identity seam. -/
def actual (d : Object V M k l X Y) : Decorated V M k l X Y :=
  ⟨d.short.insert, d.apex, d.cover, d.coverCertified, d.exit, d.enter, d.enterMarked, d.coverRead, d.exitRead⟩

def category (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (M : Marking C) (k l : Nat) (X Y : C.Obj) : SortCategory.{u,u} where
  Obj := Object V M k l X Y
  Hom a b := Decorated.Move (actual a) (actual b)
  id a := (Decorated.category V M k l X Y).id (actual a)
  thenDo a b := (Decorated.category V M k l X Y).thenDo a b
  id_then f := (Decorated.category V M k l X Y).id_then f
  then_id f := (Decorated.category V M k l X Y).then_id f
  assoc f g h := (Decorated.category V M k l X Y).assoc f g h

def includeDecorated (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (category V M k l X Y) (Decorated.category V M k l X Y) where
  obj := actual
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the decoration and the specified inserted identity. -/
def insertedProjection (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (category V M k l X Y) (Short.category M k l X Y) where
  obj d := d.short
  map f := f.row
  map_id _ := rfl
  map_comp _ _ := rfl

variable (system : HypercoverSystem (D := C) V)
  (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)

/-- The compressed short zigzag omits the literal inserted identity
    and keeps exactly the final forward composite through the exit. -/
def compressedShort (d : Decorated V M k l X Y) : Short M k l X Y :=
  let c := compressedInserted system coverWeak d
  ⟨c.initial, c.left, c.leftMarked, c.suffix, c.finish, c.last⟩

theorem compressedShort_insert (d : Decorated V M k l X Y) :
    (compressedShort system coverWeak d).insert = compressedInserted system coverWeak d :=
  rfl

/-- Low's compression functor to the short zigzags. Its insertion is
    definitionally the compressed-inserted row functor. -/
def compress (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Functor (Decorated.category V M k l X Y) (Short.category M k l X Y) where
  obj := compressedShort system coverWeak
  map := compressedMove system coverWeak cancelRight
  map_id := (compressedFunctor system coverWeak cancelRight).map_id
  map_comp := (compressedFunctor system coverWeak cancelRight).map_comp

def insertedCompressed (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Functor (category V M k l X Y) (Short.category M k l X Y) :=
  (includeDecorated V M k l X Y).comp (compress system coverWeak cancelRight)

private theorem lift_marked (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (d : Object V M k l X Y) (i : Fin (k+1)) :
    M.weak (PullbackStrings.liftSection system (data (actual d)) d.enter d.coverRead i) := by
  let projected := PullbackStrings.chosen system (data (actual d)) i
  have reads : PullbackStrings.liftSection system (data (actual d)) d.enter d.coverRead i ≫ projected.left =
      C.id (d.short.initial.obj i) :=
    PullbackStrings.liftSection_left system (data (actual d)) d.enter d.coverRead i
  exact cancelRight (coverWeak projected.left (PullbackStrings.projection_marked system (data (actual d)) i))
    (reads.symm ▸ M.identity _)

private theorem lift_join (d : Object V M k l X Y) :
    PullbackStrings.liftSection system (data (actual d)) d.enter d.coverRead (Fin.last k) ≫
      (compressedShort system coverWeak (actual d)).join = d.short.join ≫ C.id (d.short.suffix.obj 0) := by
  let input := data (actual d)
  let tip := Fin.last k
  let paired := PullbackStrings.liftSection system input d.enter d.coverRead tip
  let projection := (PullbackStrings.chosen system input tip).right
  change paired ≫ projection ≫ d.exit = d.short.join ≫ C.id (d.short.suffix.obj 0)
  have reads : paired ≫ projection = d.short.join ≫ d.enter :=
    (PullbackStrings.liftSection_right system input d.enter d.coverRead tip).trans
      (congrArg (fun k => k ≫ d.enter) (PullbackStrings.Data.toTip_last input))
  exact (C.assoc paired projection d.exit).symm.trans
    ((congrArg (fun k => k ≫ d.exit) reads).trans
      ((C.assoc d.short.join d.enter d.exit).trans (congrArg (C.thenDo d.short.join) d.exitRead)))

/-- At the literal identity seam the original decorating entry
    lifts to every original prefix vertex, with unchanged suffix. -/
def toCompressedAt (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (d : Object V M k l X Y) : Row.Move d.short.insert (compressedShort system coverWeak (actual d)).insert where
  initial := ⟨fun i => PullbackStrings.liftSection system (data (actual d)) d.enter d.coverRead i,
    fun step => PullbackStrings.liftSection_natural system (data (actual d)) d.enter d.coverRead step⟩
  prefixMarked := lift_marked system coverWeak cancelRight d
  tip := C.id _
  tipMarked := M.identity _
  suffix :=
    { component := fun i => C.id (d.short.suffix.obj i)
      natural f := (C.then_id (d.short.suffix.map f)).trans (C.id_then _).symm }
  suffixMarked i := M.identity (d.short.suffix.obj i)
  finish := by
    change HEq (C.id (d.short.suffix.obj (Fin.last l))) (C.id Y)
    rw [d.short.finish]
  left :=
    (C.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ d.short.left)
        (PullbackStrings.liftSection_left system (data (actual d)) d.enter d.coverRead 0)).trans (C.id_then _))
  last := lift_join system coverWeak d
  backward := rfl

private theorem section_outer_natural {first next : Object V M k l X Y}
    (move : Decorated.Move (actual first) (actual next)) :
    first.enter ≫ move.apex = move.row.tip ≫ next.enter :=
  move.enter.symm.trans (congrArg (fun g => g ≫ next.enter) (Short.seamMove move.row).symm)

/-- The exact Low identity-seam transformation from the original
    short row to the compressed one. The chosen sections commute with
    every strict decorated ladder via both original pullback legs. -/
def toCompressed (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Transformation (insertedProjection V M k l X Y)
      (insertedCompressed (k := k) (l := l) (X := X) (Y := Y) system coverWeak cancelRight) where
  component := toCompressedAt system coverWeak cancelRight
  natural {first next} move := by
    apply Row.Move.ext
    · intro i
      exact (PullbackStrings.liftSection_move system (dataMove move) first.enter next.enter
        first.coverRead next.coverRead (section_outer_natural move) i).symm
    · exact (C.then_id move.row.tip).trans ((Short.seamMove move.row).trans (C.id_then _).symm)
    · intro i
      exact (C.then_id (move.row.suffix.component i)).trans (C.id_then _).symm

/-- The second Low comparison is an actual simplicial homotopy of
    the strict short-row nerves, including every ordinal restriction. -/
def insertedComparison (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :=
  Nerve.transformationHomotopy (toCompressed (k := k) (l := l) (X := X) (Y := Y) system coverWeak cancelRight)

end SyntacticCwF.Hammock.LowCompression.IdentitySeam
