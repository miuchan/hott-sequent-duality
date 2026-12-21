import SyntacticCwFHammockMovingRoofComparisons

namespace SyntacticCwF.Hammock.SixColumnDiagrams

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u
variable {C : SortCategory.{u,u}} (M : Marking C) (A E : C.Obj)
local infixr:70 " ≫ " => C.thenDo

/-- A horizontally padded word with three consecutive roofs. All
    three backward slots use the original marking. -/
structure Row where
  first : C.Obj
  firstSeam : C.Obj
  second : C.Obj
  secondSeam : C.Obj
  third : C.Obj
  before : C.Hom first A
  across : C.Hom first firstSeam
  next : C.Hom second firstSeam
  onward : C.Hom second secondSeam
  last : C.Hom third secondSeam
  after : C.Hom third E
  beforeMarked : M.weak before
  nextMarked : M.weak next
  lastMarked : M.weak last

variable {M A E}

/-- Exact strict squares between two padded words with unchanged
    exterior objects. The interior maps can carry an independent
    ambient marking when the word is rendered. -/
structure Move (p q : Row M A E) where
  first : C.Hom p.first q.first
  firstSeam : C.Hom p.firstSeam q.firstSeam
  second : C.Hom p.second q.second
  secondSeam : C.Hom p.secondSeam q.secondSeam
  third : C.Hom p.third q.third
  before : first ≫ q.before = p.before
  across : first ≫ q.across = p.across ≫ firstSeam
  next : second ≫ q.next = p.next ≫ firstSeam
  onward : second ≫ q.onward = p.onward ≫ secondSeam
  last : third ≫ q.last = p.last ≫ secondSeam
  after : third ≫ q.after = p.after

theorem Move.ext {p q : Row M A E} {f g : Move p q}
    (first : f.first = g.first) (firstSeam : f.firstSeam = g.firstSeam) (second : f.second = g.second)
    (secondSeam : f.secondSeam = g.secondSeam) (third : f.third = g.third) : f = g := by
  cases f
  cases g
  cases first
  cases firstSeam
  cases second
  cases secondSeam
  cases third
  rfl

private theorem exterior {P Q R T : C.Obj} {f : C.Hom P Q} {g : C.Hom Q R} {u : C.Hom P T}
    {v : C.Hom Q T} {w : C.Hom R T} (first : f ≫ v = u) (next : g ≫ w = v) : (f ≫ g) ≫ w = u :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo f) next).trans first)

variable (M A E)

def category : SortCategory.{u,u} where
  Obj := Row M A E
  Hom := Move
  id p := ⟨C.id p.first, C.id p.firstSeam, C.id p.second, C.id p.secondSeam, C.id p.third,
    C.id_then _, (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm,
    (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm, C.id_then _⟩
  thenDo f g := ⟨f.first ≫ g.first, f.firstSeam ≫ g.firstSeam, f.second ≫ g.second,
    f.secondSeam ≫ g.secondSeam, f.third ≫ g.third, exterior f.before g.before,
    MovingRoofs.paste f.across g.across, MovingRoofs.paste f.next g.next,
    MovingRoofs.paste f.onward g.onward, MovingRoofs.paste f.last g.last, exterior f.after g.after⟩
  id_then _ := Move.ext (C.id_then _) (C.id_then _) (C.id_then _) (C.id_then _) (C.id_then _)
  then_id _ := Move.ext (C.then_id _) (C.then_id _) (C.then_id _) (C.then_id _) (C.then_id _)
  assoc _ _ _ := Move.ext (C.assoc _ _ _) (C.assoc _ _ _) (C.assoc _ _ _) (C.assoc _ _ _) (C.assoc _ _ _)


/-- The five interior arrows of an exact phase transition preserve
    the chosen ambient marking. -/
structure Marked (Ambient : Marking C) {p q : Row M A E} (f : Move p q) : Prop where
  first : Ambient.weak f.first
  firstSeam : Ambient.weak f.firstSeam
  second : Ambient.weak f.second
  secondSeam : Ambient.weak f.secondSeam
  third : Ambient.weak f.third

theorem marked_id (Ambient : Marking C) (p : Row M A E) : Marked M A E Ambient ((category M A E).id p) :=
  ⟨Ambient.identity _, Ambient.identity _, Ambient.identity _, Ambient.identity _, Ambient.identity _⟩

theorem marked_comp (Ambient : Marking C) {p q r : Row M A E} {f : Move p q} {g : Move q r}
    (first : Marked M A E Ambient f) (next : Marked M A E Ambient g) :
    Marked M A E Ambient ((category M A E).thenDo f g) :=
  ⟨Ambient.compose first.first next.first, Ambient.compose first.firstSeam next.firstSeam,
    Ambient.compose first.second next.second, Ambient.compose first.secondSeam next.secondSeam,
    Ambient.compose first.third next.third⟩


/-- Keep the original strong backward labels on the words and an
    independently prescribed marking on each actual phase map. -/
def markedCategory (ambient : Marking C) : SortCategory.{u,u} where
  Obj := Row M A E
  Hom p q := { f : Move p q // Marked M A E ambient f }
  id p := ⟨(category M A E).id p, marked_id M A E ambient p⟩
  thenDo f g := ⟨(category M A E).thenDo f.val g.val, marked_comp M A E ambient f.property g.property⟩
  id_then f := Subtype.ext ((category M A E).id_then f.val)
  then_id f := Subtype.ext ((category M A E).then_id f.val)
  assoc f g h := Subtype.ext ((category M A E).assoc f.val g.val h.val)

end SyntacticCwF.Hammock.SixColumnDiagrams
