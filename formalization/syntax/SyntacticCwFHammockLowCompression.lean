import SyntacticCwFHammockPullbackStrings
import CubicalSignatureGuardedHomotopyZigzags

namespace SyntacticCwF.Hammock.LowCompression

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags (SimplicialZigzag)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (k l : Nat) (X Y : C.Obj)
local infixr:70 " ≫ " => C.thenDo

/-- A row of shape `[-1; k+1; -1; l]`: the final forward edge of
    the nonempty left string is written separately. The right string
    ends at the prescribed target, even when its length is zero. -/
structure Row where
  initial : Nerve.Simplex C k
  tip : C.Obj
  last : C.Hom (initial.obj (Fin.last k)) tip
  left : C.Hom (initial.obj 0) X
  leftMarked : M.weak left
  suffix : Nerve.Simplex C l
  finish : suffix.obj (Fin.last l) = Y
  backward : C.Hom (suffix.obj 0) tip
  backwardMarked : M.weak backward

variable {M k l X Y}

namespace Row

/-- A strict marked ladder between the two displayed forward strings,
    retaining the original seam and exterior arrows. -/
structure Move (first next : Row M k l X Y) where
  initial : Transformation first.initial next.initial
  prefixMarked : ∀ i, M.weak (initial.component i)
  tip : C.Hom first.tip next.tip
  tipMarked : M.weak tip
  suffix : Transformation first.suffix next.suffix
  suffixMarked : ∀ i, M.weak (suffix.component i)
  finish : HEq (suffix.component (Fin.last l)) (C.id Y)
  left : initial.component 0 ≫ next.left = first.left
  last : initial.component (Fin.last k) ≫ next.last = first.last ≫ tip
  backward : suffix.component 0 ≫ next.backward = first.backward ≫ tip

private theorem transformationExt {J : SortCategory} {A B : Functor J C}
    {f g : Transformation A B} (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f
  cases g
  have reads := funext same
  cases reads
  rfl

theorem Move.ext {first next : Row M k l X Y} {a b : Move first next}
    (initial : ∀ i, a.initial.component i = b.initial.component i) (tip : a.tip = b.tip)
    (suffix : ∀ i, a.suffix.component i = b.suffix.component i) : a = b := by
  have left := transformationExt initial
  have right := transformationExt suffix
  cases a
  cases b
  cases left
  cases tip
  cases right
  rfl

private def identityTrans {J : SortCategory} (F : Functor J C) : Transformation F F where
  component i := C.id (F.obj i)
  natural a := (C.then_id (F.map a)).trans (C.id_then (F.map a)).symm

private theorem id_heq {A B : C.Obj} (reads : A = B) : HEq (C.id A) (C.id B) := by
  cases reads
  rfl

private theorem comp_id {A B D E : C.Obj} (a : A = E) (b : B = E) (d : D = E) {f : C.Hom A B} {g : C.Hom B D}
    (first : HEq f (C.id E)) (next : HEq g (C.id E)) : HEq (f ≫ g) (C.id E) := by
  cases a
  cases b
  cases d
  cases eq_of_heq first
  cases eq_of_heq next
  exact heq_of_eq (C.id_then _)

theorem paste {A B G D E F : C.Obj}
    {a : C.Hom A B} {b : C.Hom B G} {c : C.Hom D E} {d : C.Hom E F}
    {p : C.Hom A D} {q : C.Hom B E} {r : C.Hom G F}
    (first : a ≫ q = p ≫ c) (next : b ≫ r = q ≫ d) :
    (a ≫ b) ≫ r = p ≫ c ≫ d :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo a) next).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ d) first).trans (C.assoc _ _ _))))

def category (M : Marking C) (k l : Nat) (X Y : C.Obj) : SortCategory.{u,u} where
  Obj := Row M k l X Y
  Hom := Move
  id a := ⟨identityTrans a.initial, fun i => M.identity (a.initial.obj i), C.id a.tip, M.identity _,
    identityTrans a.suffix, fun i => M.identity (a.suffix.obj i), id_heq a.finish,
    C.id_then _, (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm⟩
  thenDo {a b c} f g :=
    ⟨LocalizedEquivalence.compose f.initial g.initial, fun i => M.compose (f.prefixMarked i) (g.prefixMarked i),
      f.tip ≫ g.tip, M.compose f.tipMarked g.tipMarked,
      LocalizedEquivalence.compose f.suffix g.suffix, fun i => M.compose (f.suffixMarked i) (g.suffixMarked i),
      comp_id a.finish b.finish c.finish f.finish g.finish,
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (f.initial.component 0)) g.left).trans f.left),
      paste f.last g.last, paste f.backward g.backward⟩
  id_then _ := Move.ext (fun _ => C.id_then _) (C.id_then _) (fun _ => C.id_then _)
  then_id _ := Move.ext (fun _ => C.then_id _) (C.then_id _) (fun _ => C.then_id _)
  assoc _ _ _ := Move.ext (fun _ => C.assoc _ _ _) (C.assoc _ _ _) (fun _ => C.assoc _ _ _)

end Row

variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)

/-- The actual Low decoration `tip ← cover → suffix₀` of the
    original backward seam, including its strict unit triangles. -/
structure Decorated (M : Marking C) (k l : Nat) (X Y : C.Obj) where
  row : Row M k l X Y
  apex : C.Obj
  cover : C.Hom apex row.tip
  coverCertified : V cover
  exit : C.Hom apex (row.suffix.obj 0)
  enter : C.Hom (row.suffix.obj 0) apex
  enterMarked : M.weak enter
  coverRead : enter ≫ cover = row.backward
  exitRead : enter ≫ exit = C.id (row.suffix.obj 0)

variable {V}

namespace Decorated

/-- A strict ladder of decorated rows preserves all three actual
    arrows at the extra apex. -/
structure Move (first next : Decorated V M k l X Y) where
  row : Row.Move first.row next.row
  apex : C.Hom first.apex next.apex
  apexMarked : M.weak apex
  cover : apex ≫ next.cover = first.cover ≫ row.tip
  exit : apex ≫ next.exit = first.exit ≫ row.suffix.component 0
  enter : row.suffix.component 0 ≫ next.enter = first.enter ≫ apex

theorem Move.ext {first next : Decorated V M k l X Y} {a b : Move first next}
    (row : a.row = b.row) (apex : a.apex = b.apex) : a = b := by
  cases a
  cases b
  cases row
  cases apex
  rfl

def category (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    SortCategory.{u,u} where
  Obj := Decorated V M k l X Y
  Hom := Move
  id a := ⟨(Row.category M k l X Y).id a.row, C.id a.apex, M.identity _,
    (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm,
    (C.id_then _).trans (C.then_id _).symm⟩
  thenDo a b := ⟨(Row.category M k l X Y).thenDo a.row b.row, a.apex ≫ b.apex, M.compose a.apexMarked b.apexMarked,
    Row.paste a.cover b.cover, Row.paste a.exit b.exit, Row.paste a.enter b.enter⟩
  id_then f := Move.ext ((Row.category M k l X Y).id_then f.row) (C.id_then f.apex)
  then_id f := Move.ext ((Row.category M k l X Y).then_id f.row) (C.then_id f.apex)
  assoc a b c := Move.ext ((Row.category M k l X Y).assoc a.row b.row c.row) (C.assoc a.apex b.apex c.apex)

end Decorated

variable (system : HypercoverSystem (D := C) V)
  (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
  (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)

def data (d : Decorated V M k l X Y) : PullbackStrings.Data V k :=
  ⟨d.row.initial, d.row.tip, d.row.last, d.apex, d.cover, d.coverCertified⟩

def dataMove {first next : Decorated V M k l X Y} (move : Decorated.Move first next) :
    PullbackStrings.Move (data first) (data next) :=
  ⟨move.row.initial, move.row.tip, move.apex, move.row.last, move.cover⟩

private theorem dataMove_marked (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    {first next : Decorated V M k l X Y} (move : Decorated.Move first next)
    (i : Fin (k+1)) : M.weak (PullbackStrings.moveAt system (dataMove move) i) := by
  let old := PullbackStrings.chosen system (data first) i
  let new := PullbackStrings.chosen system (data next) i
  have reads : PullbackStrings.moveAt system (dataMove move) i ≫ new.left = old.left ≫ move.row.initial.component i :=
    PullbackStrings.moveAt_left system (dataMove move) i
  exact cancelRight (coverWeak new.left (PullbackStrings.projection_marked system (data next) i))
    (reads.symm ▸ M.compose (coverWeak old.left (PullbackStrings.projection_marked system (data first) i)) (move.row.prefixMarked i))

private theorem exitWeak
    (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g)
    (d : Decorated V M k l X Y) : M.weak d.exit :=
  cancelLeft (f := d.enter) (g := d.exit) d.enterMarked (d.exitRead.symm ▸ M.identity _)

/-- The middle row in Low's comparison. Its initial is the actual
    pullback string, its tip is the decorating apex, and its new
    backward arrow is the original decorating entry. -/
def middle (d : Decorated V M k l X Y) : Row M k l X Y :=
  let p := PullbackStrings.chosen system (data d)
  ⟨PullbackStrings.chain system (data d), d.apex, (p (Fin.last k)).right,
    (p 0).left ≫ d.row.left,
    M.compose (coverWeak _ (PullbackStrings.projection_marked system (data d) 0)) d.row.leftMarked,
    d.row.suffix, d.row.finish, d.enter, d.enterMarked⟩

/-- The compressed row with a literal identity inserted at its
    seam. The final left forward edge is followed by the actual exit. -/
def compressedInserted (d : Decorated V M k l X Y) : Row M k l X Y :=
  let p := PullbackStrings.chosen system (data d)
  ⟨PullbackStrings.chain system (data d), d.row.suffix.obj 0, (p (Fin.last k)).right ≫ d.exit,
    (p 0).left ≫ d.row.left,
    M.compose (coverWeak _ (PullbackStrings.projection_marked system (data d) 0)) d.row.leftMarked,
    d.row.suffix, d.row.finish, C.id _, M.identity _⟩

private theorem inducedLeft {first next : Decorated V M k l X Y} (move : Decorated.Move first next) :
    PullbackStrings.moveAt system (dataMove move) 0 ≫ ((PullbackStrings.chosen system (data next) 0).left ≫ next.row.left) =
      (PullbackStrings.chosen system (data first) 0).left ≫ first.row.left :=
  (C.assoc _ _ _).symm.trans
    ((congrArg (fun p => p ≫ next.row.left) (PullbackStrings.moveAt_left system (dataMove move) 0)).trans
      ((C.assoc _ _ _).trans (congrArg (C.thenDo (PullbackStrings.chosen system (data first) 0).left) move.row.left)))

def middleMove
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    {first next : Decorated V M k l X Y} (move : Decorated.Move first next) :
    Row.Move (middle system coverWeak first) (middle system coverWeak next) :=
  ⟨PullbackStrings.moveChain system (dataMove move), dataMove_marked system coverWeak cancelRight move,
    move.apex, move.apexMarked, move.row.suffix, move.row.suffixMarked, move.row.finish, inducedLeft system move,
    PullbackStrings.moveAt_right system (dataMove move) (Fin.last k), move.enter⟩

def compressedMove
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    {first next : Decorated V M k l X Y} (move : Decorated.Move first next) :
    Row.Move (compressedInserted system coverWeak first) (compressedInserted system coverWeak next) where
  initial := PullbackStrings.moveChain system (dataMove move)
  prefixMarked := dataMove_marked system coverWeak cancelRight move
  tip := move.row.suffix.component 0
  tipMarked := move.row.suffixMarked 0
  suffix := move.row.suffix
  suffixMarked := move.row.suffixMarked
  finish := move.row.finish
  left := inducedLeft system move
  last :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ next.exit)
      (PullbackStrings.moveAt_right system (dataMove move) (Fin.last k))).trans
      ((C.assoc _ _ _).trans ((congrArg (C.thenDo (PullbackStrings.chosen system (data first) (Fin.last k)).right) move.exit).trans
        (C.assoc _ _ _).symm)))
  backward := (C.then_id _).trans (C.id_then _).symm

def middleFunctor
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) : Functor (Decorated.category V M k l X Y) (Row.category M k l X Y) where
  obj := middle system coverWeak
  map := middleMove system coverWeak cancelRight
  map_id d := Row.Move.ext (fun i => PullbackStrings.moveAt_id system (data d) i) rfl (fun _ => rfl)
  map_comp a b := Row.Move.ext (fun i => PullbackStrings.moveAt_comp system (dataMove a) (dataMove b) i) rfl (fun _ => rfl)

def compressedFunctor
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) : Functor (Decorated.category V M k l X Y) (Row.category M k l X Y) where
  obj := compressedInserted system coverWeak
  map := compressedMove system coverWeak cancelRight
  map_id d := Row.Move.ext (fun i => PullbackStrings.moveAt_id system (data d) i) rfl (fun _ => rfl)
  map_comp a b := Row.Move.ext (fun i => PullbackStrings.moveAt_comp system (dataMove a) (dataMove b) i) rfl (fun _ => rfl)

def originalFunctor : Functor (Decorated.category V M k l X Y) (Row.category M k l X Y) where
  obj d := d.row
  map f := f.row
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The three comparisons at the seam are the original cover, the
    original exit, and the unchanged right string, respectively. -/
def toOriginalAt (d : Decorated V M k l X Y) : Row.Move (middle system coverWeak d) d.row where
  initial := ⟨fun i => (PullbackStrings.chosen system (data d) i).left,
    fun arrow => PullbackStrings.forward_left system (data d) arrow⟩
  prefixMarked i := coverWeak _ (PullbackStrings.projection_marked system (data d) i)
  tip := d.cover
  tipMarked := coverWeak _ d.coverCertified
  suffix := Row.identityTrans d.row.suffix
  suffixMarked i := M.identity (d.row.suffix.obj i)
  finish := Row.id_heq d.row.finish
  left := rfl
  last := ((PullbackStrings.chosen system (data d) (Fin.last k)).square.symm.trans
    (congrArg (fun a => (PullbackStrings.chosen system (data d) (Fin.last k)).left ≫ a)
      (PullbackStrings.Data.toTip_last (data d)))).symm
  backward := (C.id_then _).trans d.coverRead.symm

def toCompressedAt
    (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g)
    (d : Decorated V M k l X Y) : Row.Move (middle system coverWeak d) (compressedInserted system coverWeak d) where
  initial := Row.identityTrans (PullbackStrings.chain system (data d))
  prefixMarked _ := M.identity _
  tip := d.exit
  tipMarked := exitWeak cancelLeft d
  suffix := Row.identityTrans d.row.suffix
  suffixMarked i := M.identity (d.row.suffix.obj i)
  finish := Row.id_heq d.row.finish
  left := C.id_then _
  last := C.id_then _
  backward := (C.id_then _).trans d.exitRead.symm

/-- Both comparisons are natural on the actual strict decorated
    ladders. The initial proof uses the original pullback projection. -/
def toOriginal
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Transformation (middleFunctor (k := k) (l := l) (X := X) (Y := Y) system coverWeak cancelRight) (originalFunctor (V := V) (M := M) (k := k) (l := l) (X := X) (Y := Y)) where
  component := toOriginalAt system coverWeak
  natural move := Row.Move.ext (fun i => PullbackStrings.moveAt_left system (dataMove move) i)
    move.cover (fun i => (C.then_id (move.row.suffix.component i)).trans (C.id_then _).symm)

def toCompressed
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (_cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g) :
    Transformation (middleFunctor (k := k) (l := l) (X := X) (Y := Y) system coverWeak cancelRight)
      (compressedFunctor system coverWeak cancelRight) where
  component := toCompressedAt system coverWeak _cancelLeft
  natural move := Row.Move.ext (fun i => (C.then_id (PullbackStrings.moveAt system (dataMove move) i)).trans (C.id_then _).symm)
    move.exit (fun i => (C.then_id (move.row.suffix.component i)).trans (C.id_then _).symm)

/-- The literal Low zigzag in all degrees, at positive left length
    `k+1` and arbitrary right length `l`, including zero. -/
theorem comparison
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (_cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g) :
    SimplicialZigzag (originalFunctor (V := V) (M := M) (k := k) (l := l) (X := X) (Y := Y))
      (compressedFunctor (k := k) (l := l) (X := X) (Y := Y) system coverWeak cancelRight) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (toOriginal system coverWeak cancelRight))))
    (.step (Nerve.transformationHomotopy (toCompressed system coverWeak cancelRight _cancelLeft)))

end SyntacticCwF.Hammock.LowCompression
