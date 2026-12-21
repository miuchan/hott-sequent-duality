import SyntacticCwFHammockRoofComposition

namespace SyntacticCwF.Hammock.RoofComposition

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose refine refine_id refine_compose refine_left refine_right)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y Z : C.Obj}
local infixr:70 " ≫ " => C.thenDo

/-- One row of the literal four-column comparison, with its fixed
    exterior objects. The two backward edges are marked. -/
structure Row (X Z : C.Obj) where
  first : C.Obj
  middle : C.Obj
  last : C.Obj
  left : C.Hom first X
  leftMarked : M.weak left
  across : C.Hom first middle
  backward : C.Hom last middle
  backwardMarked : M.weak backward
  right : C.Hom last Z

namespace Row

/-- A vertical row move consists of three marked internal arrows
    and the four original commuting squares. -/
structure Move (first next : Row M X Z) where
  firstMap : C.Hom first.first next.first
  firstMarked : M.weak firstMap
  middleMap : C.Hom first.middle next.middle
  middleMarked : M.weak middleMap
  lastMap : C.Hom first.last next.last
  lastMarked : M.weak lastMap
  left : firstMap ≫ next.left = first.left
  across : firstMap ≫ next.across = first.across ≫ middleMap
  backward : lastMap ≫ next.backward = first.backward ≫ middleMap
  right : lastMap ≫ next.right = first.right

theorem Move.ext {first next : Row M X Z} {a b : Move M first next}
    (left : a.firstMap = b.firstMap) (middle : a.middleMap = b.middleMap) (right : a.lastMap = b.lastMap) :
    a = b := by
  cases a
  cases b
  cases left
  cases middle
  cases right
  rfl

private theorem paste {A B C₁ D E F : C.Obj}
    {a : C.Hom A B} {a' : C.Hom B C₁} {b : C.Hom D E} {b' : C.Hom E F}
    {f : C.Hom A D} {g : C.Hom B E} {h : C.Hom C₁ F}
    (first : a ≫ g = f ≫ b) (next : a' ≫ h = g ≫ b') :
    (a ≫ a') ≫ h = f ≫ b ≫ b' :=
  (C.assoc a a' h).trans ((congrArg (C.thenDo a) next).trans
    ((C.assoc a g b').symm.trans ((congrArg (fun m => m ≫ b') first).trans (C.assoc f b b'))))

/-- The genuine ordinary category of these rows and strict moves. -/
def category (X Z : C.Obj) : SortCategory.{u,u} where
  Obj := Row M X Z
  Hom := Move M
  id a := ⟨C.id a.first, M.identity _, C.id a.middle, M.identity _, C.id a.last, M.identity _,
    C.id_then _, (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm, C.id_then _⟩
  thenDo a b := ⟨a.firstMap ≫ b.firstMap, M.compose a.firstMarked b.firstMarked,
    a.middleMap ≫ b.middleMap, M.compose a.middleMarked b.middleMarked, a.lastMap ≫ b.lastMap,
    M.compose a.lastMarked b.lastMarked,
    (C.assoc _ _ _).trans ((congrArg (C.thenDo a.firstMap) b.left).trans a.left),
    paste a.across b.across, paste a.backward b.backward,
    (C.assoc _ _ _).trans ((congrArg (C.thenDo a.lastMap) b.right).trans a.right)⟩
  id_then f := Move.ext M (C.id_then f.firstMap) (C.id_then f.middleMap) (C.id_then f.lastMap)
  then_id f := Move.ext M (C.then_id f.firstMap) (C.then_id f.middleMap) (C.then_id f.lastMap)
  assoc f g h := Move.ext M (C.assoc f.firstMap g.firstMap h.firstMap)
    (C.assoc f.middleMap g.middleMap h.middleMap) (C.assoc f.lastMap g.lastMap h.lastMap)

variable {M} {n m : Nat} (s : Nerve.Simplex (category M X Z) n)

def firstColumn : Column M n where
  diagram :=
    { obj := fun i => (s.obj i).first
      map := fun v => (s.map v).firstMap
      map_id := fun i => congrArg Move.firstMap (s.map_id i)
      map_comp := fun a b => congrArg Move.firstMap (s.map_comp a b) }
  marked v := (s.map v).firstMarked

def middleColumn : Column M n where
  diagram :=
    { obj := fun i => (s.obj i).middle
      map := fun v => (s.map v).middleMap
      map_id := fun i => congrArg Move.middleMap (s.map_id i)
      map_comp := fun a b => congrArg Move.middleMap (s.map_comp a b) }
  marked v := (s.map v).middleMarked

def lastColumn : Column M n where
  diagram :=
    { obj := fun i => (s.obj i).last
      map := fun v => (s.map v).lastMap
      map_id := fun i => congrArg Move.lastMap (s.map_id i)
      map_comp := fun a b => congrArg Move.lastMap (s.map_comp a b) }
  marked v := (s.map v).lastMarked

def leftEdge : Column.Hom (firstColumn s) (Column.constant M n X) where
  component i := (s.obj i).left
  natural {i _} v := (s.map v).left.trans (C.then_id (s.obj i).left).symm

def acrossEdge : Column.Hom (firstColumn s) (middleColumn s) where
  component i := (s.obj i).across
  natural v := (s.map v).across

def backwardEdge : Column.Hom (lastColumn s) (middleColumn s) where
  component i := (s.obj i).backward
  natural v := (s.map v).backward

def rightEdge : Column.Hom (lastColumn s) (Column.constant M n Z) where
  component i := (s.obj i).right
  natural {i _} v := (s.map v).right.trans (C.then_id (s.obj i).right).symm

/-- Transpose an actual simplex of row moves to its four horizontal
    columns, keeping every chosen marked arrow and square. -/
def word : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Z) :=
  .cons .backward ⟨leftEdge s, fun i => (s.obj i).leftMarked⟩ (.cons .forward (acrossEdge s)
    (.cons .backward ⟨backwardEdge s, fun i => (s.obj i).backwardMarked⟩
      (.cons .forward (rightEdge s) (Word.nil (M := Column.marking M n) (Column.constant M n Z)))))

theorem word_restrict (shape : Nerve.OrdinalMap m n) :
    word (Nerve.restrict s shape) =
      (word s).map (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) := rfl

end Row

variable {W : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (system : HypercoverSystem (D := C) W)
  (marked : ∀ {A B} (f : C.Hom A B), W f → M.weak f)
  (refinementMarked : ∀ {A B} {first next : Cocycle (D := C) W A B},
    (move : Cocycle.Refinement W first next) → M.weak move.value)

private abbrev Roofs (A B : C.Obj) := Cocycle.category (D := C) W A B

/-- The strict product of the two input roof categories. An ordinal
    simplex here is a pair of ordinal simplices in the original roof nerves. -/
def roofPairs (X Y Z : C.Obj) : SortCategory.{u,u} where
  Obj := Cocycle W X Y × Cocycle W Y Z
  Hom a b := (Roofs (W := W) X Y).Hom a.1 b.1 × (Roofs (W := W) Y Z).Hom a.2 b.2
  id a := ((Roofs (W := W) X Y).id a.1, (Roofs (W := W) Y Z).id a.2)
  thenDo a b := ((Roofs (W := W) X Y).thenDo a.1 b.1, (Roofs (W := W) Y Z).thenDo a.2 b.2)
  id_then f := Prod.ext ((Roofs (W := W) X Y).id_then f.1) ((Roofs (W := W) Y Z).id_then f.2)
  then_id f := Prod.ext ((Roofs (W := W) X Y).then_id f.1) ((Roofs (W := W) Y Z).then_id f.2)
  assoc a b c := Prod.ext ((Roofs (W := W) X Y).assoc a.1 b.1 c.1) ((Roofs (W := W) Y Z).assoc a.2 b.2 c.2)

variable {m n : Nat}

/-- Pair two actual simplices, preserving all original roof refinements. -/
def pairSimplex (a : Nerve.Simplex (Roofs (W := W) X Y) n) (b : Nerve.Simplex (Roofs (W := W) Y Z) n) :
    Nerve.Simplex (roofPairs X Y Z (W := W)) n where
  obj i := (a.obj i, b.obj i)
  map f := (a.map f, b.map f)
  map_id i := Prod.ext (a.map_id i) (b.map_id i)
  map_comp f g := Prod.ext (a.map_comp f g) (b.map_comp f g)

/-- The chosen hypercover composite in every row, using the full
    original functorial pullback refinement. -/
def composed : Functor (roofPairs X Y Z (W := W)) (Roofs (W := W) X Z) where
  obj roof := compose system roof.1 roof.2
  map f := refine system f.1 f.2
  map_id roof := refine_id system roof.1 roof.2
  map_comp f g := refine_compose system f.1 f.2 g.1 g.2

/-- The upper row through the chosen pullback. The third horizontal
    arrow is the identity on the original second apex. -/
def pullbackRows : Functor (roofPairs X Y Z (W := W)) (Row.category M X Z) where
  obj roof :=
    let p := pair system roof.1 roof.2
    ⟨p.apex, roof.2.apex, roof.2.apex, (compose system roof.1 roof.2).left,
      marked _ (compose system roof.1 roof.2).cover, p.right, C.id _, M.identity _, roof.2.right⟩
  map f := ⟨(refine system f.1 f.2).value, refinementMarked (refine system f.1 f.2),
    f.2.value, refinementMarked f.2, f.2.value, refinementMarked f.2,
    (refine system f.1 f.2).left, refine_right system f.1 f.2,
    (C.then_id f.2.value).trans (C.id_then f.2.value).symm, f.2.right⟩
  map_id roof := Row.Move.ext M (congrArg Cocycle.Refinement.value (refine_id system roof.1 roof.2)) rfl rfl
  map_comp f g := Row.Move.ext M (congrArg Cocycle.Refinement.value (refine_compose system f.1 f.2 g.1 g.2)) rfl rfl

/-- The lower row contains the unchanged concatenation of the two
    original roofs. -/
def concatenatedRows : Functor (roofPairs X Y Z (W := W)) (Row.category M X Z) where
  obj roof := ⟨roof.1.apex, Y, roof.2.apex, roof.1.left, marked _ roof.1.cover,
    roof.1.right, roof.2.left, marked _ roof.2.cover, roof.2.right⟩
  map f := ⟨f.1.value, refinementMarked f.1, C.id Y, M.identity Y,
    f.2.value, refinementMarked f.2, f.1.left,
    f.1.right.trans (C.then_id _).symm, f.2.left.trans (C.then_id _).symm, f.2.right⟩
  map_id _ := rfl
  map_comp _ _ := Row.Move.ext M rfl (C.id_then _).symm rfl

/-- The actual transition between the rows is the original pullback
    projection, the second roof's marked denominator, and identity.
    Naturality uses the exact pullback refinement projection. -/
def rowsChange :
    Transformation (pullbackRows M system marked refinementMarked (X := X) (Y := Y) (Z := Z))
      (concatenatedRows M marked refinementMarked (X := X) (Y := Y) (Z := Z)) where
  component roof :=
    let p := pair system roof.1 roof.2
    ⟨p.left, marked _ (system.baseChange roof.1.right roof.2.left roof.2.cover).property,
      roof.2.left, marked _ roof.2.cover, C.id roof.2.apex, M.identity _,
      rfl, p.square, rfl, C.id_then _⟩
  natural move := Row.Move.ext M (refine_left system move.1 move.2)
    (move.2.left.trans (C.then_id _).symm) ((C.then_id _).trans (C.id_then _).symm)

private abbrev input (X Y Z : C.Obj) :=
  simplicialProduct (Simplicial.nerve (Roofs (W := W) X Y)) (Simplicial.nerve (Roofs (W := W) Y Z))

/-- The simplicial map from the original strict roof nerve given by
    its actual signed two columns followed by reduction. -/
noncomputable def roofMap (A B : C.Obj) : Simplicial.Map (Simplicial.nerve (Roofs (W := W) A B)) (mappingSpace M A B) where
  apply s := Word.reduce (RoofWords.word M W refinementMarked marked s)
  natural shape s :=
    ((restrict_word M shape (RoofWords.word M W refinementMarked marked s)).trans
      (congrArg Word.reduce (RoofWords.word_restrict M W refinementMarked marked s shape).symm)).symm

/-- Compose roofs by the chosen pullback in every original row, and
    then draw that whole roof simplex as a hammock. -/
noncomputable def pullbackMap : Simplicial.Map (input X Y Z (W := W)) (mappingSpace M X Z) where
  apply roofs := (roofMap M marked refinementMarked X Z).apply (Nerve.map (composed system) (pairSimplex roofs.1 roofs.2))
  natural shape roofs := (roofMap M marked refinementMarked X Z).natural shape
    (Nerve.map (composed system) (pairSimplex roofs.1 roofs.2))

/-- Draw the two original roof simplices and concatenate their words
    in the actual hammock mapping space. -/
noncomputable def concatenatedMap : Simplicial.Map (input X Y Z (W := W)) (mappingSpace M X Z) where
  apply roofs := (composition M X Y Z).apply
    ((roofMap M marked refinementMarked X Y).apply roofs.1, (roofMap M marked refinementMarked Y Z).apply roofs.2)
  natural shape roofs := by
    let f := roofMap M marked refinementMarked X Y
    let g := roofMap M marked refinementMarked Y Z
    have arrows : (f.apply ((Simplicial.nerve (Roofs (W := W) X Y)).restrict shape roofs.1),
        g.apply ((Simplicial.nerve (Roofs (W := W) Y Z)).restrict shape roofs.2)) =
        ((mappingSpace M X Y).restrict shape (f.apply roofs.1),
          (mappingSpace M Y Z).restrict shape (g.apply roofs.2)) :=
      Prod.ext (f.natural shape roofs.1) (g.natural shape roofs.2)
    exact (congrArg (composition M X Y Z).apply arrows).trans
      ((composition M X Y Z).natural shape (f.apply roofs.1, g.apply roofs.2))

private theorem pullbackRows_word (a : Nerve.Simplex (Roofs (W := W) X Y) n) (b : Nerve.Simplex (Roofs (W := W) Y Z) n) :
    Word.reduce (Row.word (Nerve.map (pullbackRows M system marked refinementMarked) (pairSimplex a b))) =
      (pullbackMap M system marked refinementMarked (X := X) (Y := Y) (Z := Z)).apply (a, b) := by
  let rows := Nerve.map (pullbackRows M system marked refinementMarked) (pairSimplex a b)
  let head : Edge (Column.marking M n) .backward (Column.constant M n X) (Row.firstColumn rows) :=
    ⟨Row.leftEdge rows, fun i => (rows.obj i).leftMarked⟩
  let across : Edge (Column.marking M n) .forward (Row.firstColumn rows) (Row.middleColumn rows) :=
    Row.acrossEdge rows
  let right : Edge (Column.marking M n) .forward (Row.middleColumn rows) (Column.constant M n Z) :=
    Row.rightEdge rows
  let dropped : Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Z) :=
    .cons .backward head (.cons .forward across
      (.cons .forward right (Word.nil (M := Column.marking M n) (Column.constant M n Z))))
  have drops : Word.Step (Row.word rows) dropped := .inside head (.inside across (.drop .backward _))
  have fuses : Word.Step dropped
      (RoofWords.word M W refinementMarked marked (Nerve.map (composed system) (pairSimplex a b))) :=
    .inside head (.fuse across right _)
  exact Word.reduce_eq_of_steps (.more drops (.single fuses))

private theorem concatenatedRows_word (a : Nerve.Simplex (Roofs (W := W) X Y) n) (b : Nerve.Simplex (Roofs (W := W) Y Z) n) :
    Word.reduce (Row.word (Nerve.map (concatenatedRows M marked refinementMarked) (pairSimplex a b))) =
      (concatenatedMap M marked refinementMarked (X := X) (Y := Y) (Z := Z)).apply (a, b) :=
  (Word.reduce_append (RoofWords.word M W refinementMarked marked a) (RoofWords.word M W refinementMarked marked b)).symm

/-- Pullback composition and word concatenation are simplicially
    homotopic on the product of the original two strict roof nerves.
    At any degree and time, the actual row diagram is the nerve
    cylinder of the strict transformation with components
    `(pullback.left, second.left, identity)`. -/
noncomputable def compositionHomotopy :
    Simplicial.Homotopy (pullbackMap M system marked refinementMarked (X := X) (Y := Y) (Z := Z))
      (concatenatedMap M marked refinementMarked (X := X) (Y := Y) (Z := Z)) where
  value roofs time := Word.reduce
    (Row.word (Nerve.homotopy (rowsChange M system marked refinementMarked) (pairSimplex roofs.1 roofs.2) time))
  zero roofs :=
    (congrArg (fun rows => Word.reduce (Row.word rows))
      (Nerve.homotopy_zero (rowsChange M system marked refinementMarked) (pairSimplex roofs.1 roofs.2))).trans
        (pullbackRows_word M system marked refinementMarked roofs.1 roofs.2)
  one roofs :=
    (congrArg (fun rows => Word.reduce (Row.word rows))
      (Nerve.homotopy_one (rowsChange M system marked refinementMarked) (pairSimplex roofs.1 roofs.2))).trans
        (concatenatedRows_word M marked refinementMarked roofs.1 roofs.2)
  natural shape roofs time := by
    let rows := Nerve.homotopy (rowsChange M system marked refinementMarked) (pairSimplex roofs.1 roofs.2) time
    have reads := Nerve.homotopy_restrict (rowsChange M system marked refinementMarked)
      (pairSimplex roofs.1 roofs.2) time shape
    exact (congrArg (fun s => Word.reduce (Row.word s)) reads).trans
      ((congrArg Word.reduce (Row.word_restrict rows shape)).trans (restrict_word M shape (Row.word rows)).symm)

end SyntacticCwF.Hammock.RoofComposition
