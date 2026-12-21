import SyntacticCwFHammockTimedColumns
import SyntacticCwFHammockSuccessorRealization
import SyntacticCwFHammockWeakInverses

namespace SyntacticCwF.Hammock.MarkedTransformation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D)
  (F G : Functor C D) (change : Transformation F G)
  (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (next : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f))
  (cross : ∀ X, N.weak (change.component X))

private abbrev timed {n : Nat} (clock : Nerve.OrdinalMap n 1) :=
  TimedColumns.functor M N F G change first next cross clock

private abbrev marks {n : Nat} (clock : Nerve.OrdinalMap n 1) {A B : Column M n}
    (arrow : Column.Hom A B) (weak : (Column.marking M n).weak arrow) :=
  TimedColumns.preserves M N F G change first next cross clock arrow weak

private abbrev single {n : Nat} {A B : Column N n} (f : Column.Hom A B) :
    Word (Column.marking N n) A B :=
  Word.cons .forward f (Word.nil (M := Column.marking N n) B)

private abbrev entering {n : Nat} (clock : Nerve.OrdinalMap n 1) (X : C.Obj) :=
  single N (TimedColumns.enter M N F G change first next cross clock X)

private abbrev leaving {n : Nat} (clock : Nerve.OrdinalMap n 1) (Y : C.Obj) :=
  single N (TimedColumns.leave M N F G change first next cross clock Y)

private abbrev cut {n : Nat} {X Y : C.Obj} (shape : Nerve.OrdinalMap n 1)
    (word : LengthFiltration.Raw M X Y n) :=
  word.map (Column.marking N n) (timed M N F G change first next cross shape)
    (marks M N F G change first next cross shape)

/-- The complete raw hammock at a chosen clock consists of the forward
    entrance, the original word with its actual timed rows, and the
    forward exit. Neither original endpoint is allowed to vary. -/
def raw {n : Nat} {X Y : C.Obj} (clock : Nerve.OrdinalMap n 1)
    (word : LengthFiltration.Raw M X Y n) : LengthFiltration.Raw N (F.obj X) (G.obj Y) n :=
  ((entering M N F G change first next cross clock X).append
    (cut M N F G change first next cross clock word)).append
      (leaving M N F G change first next cross clock Y)

private abbrev restricted {A : SortCategory.{u,u}} (P : Marking A) {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {a b : Column P n} (word : Word (Column.marking P n) a b) :=
  word.map (Column.marking P m) (Column.restrictFunctor P shape) (fun _ proof => Column.restrict_marked shape proof)

private theorem cut_restrict {m n : Nat} {X Y : C.Obj} (shape : Nerve.OrdinalMap m n)
    (clock : Nerve.OrdinalMap n 1) (word : LengthFiltration.Raw M X Y n) :
    cut M N F G change first next cross (shape.comp clock) (restricted M shape word) =
      restricted N shape (cut M N F G change first next cross clock word) := by
  let early := timed M N F G change first next cross (shape.comp clock)
  let later := timed M N F G change first next cross clock
  have lhs := Word.map_comp (Column.marking M m) (Column.marking N m)
    (Column.restrictFunctor M shape) early (fun _ proof => Column.restrict_marked shape proof)
    (marks M N F G change first next cross (shape.comp clock)) word
  have rhs := Word.map_comp (Column.marking N n) (Column.marking N m) later
    (Column.restrictFunctor N shape) (marks M N F G change first next cross clock)
    (fun _ proof => Column.restrict_marked shape proof) word
  exact lhs.trans rhs.symm

theorem raw_restrict {m n : Nat} {X Y : C.Obj} (shape : Nerve.OrdinalMap m n)
    (clock : Nerve.OrdinalMap n 1) (word : LengthFiltration.Raw M X Y n) :
    raw M N F G change first next cross (shape.comp clock) (restricted M shape word) =
      restricted N shape (raw M N F G change first next cross clock word) := by
  let pre := entering M N F G change first next cross clock X
  let mid := cut M N F G change first next cross clock word
  let post := leaving M N F G change first next cross clock Y
  have read : restricted N shape ((pre.append mid).append post) =
      ((restricted N shape pre).append (restricted N shape mid)).append (restricted N shape post) :=
    (Word.map_append (Column.marking N m) (Column.restrictFunctor N shape) (fun _ proof => Column.restrict_marked shape proof)
      (pre.append mid) post).trans
      (congrArg (·.append (restricted N shape post))
        (Word.map_append (Column.marking N m) (Column.restrictFunctor N shape)
          (fun _ proof => Column.restrict_marked shape proof) pre mid))
  exact (congrArg (fun mapped => ((restricted N shape pre).append mapped).append (restricted N shape post))
    (cut_restrict M N F G change first next cross shape clock word)).trans read.symm

private theorem reduce_middle {K : SortCategory.{u,u}} {P : Marking K} {A B C D : K.Obj}
    (before : Word P A B) (after : Word P C D) {x y : Word P B C}
    (same : Word.reduce x = Word.reduce y) :
    Word.reduce ((before.append x).append after) = Word.reduce ((before.append y).append after) := by
  have part : Word.reduce (before.append x) = Word.reduce (before.append y) :=
    (Word.reduce_append before x).symm.trans
      ((congrArg ((Word.reduce before).thenDo) same).trans (Word.reduce_append before y))
  exact (Word.reduce_append (before.append x) after).symm.trans
    ((congrArg (·.thenDo (Word.reduce after)) part).trans (Word.reduce_append (before.append y) after))

private def value {n : Nat} {X Y : C.Obj} (word : Grade M n X Y) (clock : Nerve.OrdinalMap n 1) :
    Grade N n (F.obj X) (G.obj Y) :=
  Word.reduce (raw M N F G change first next cross clock word.val)

private theorem value_restrict {m n : Nat} {X Y : C.Obj} (shape : Nerve.OrdinalMap m n)
    (word : Grade M n X Y) (clock : Nerve.OrdinalMap n 1) :
    value M N F G change first next cross ((restriction M shape).map word) (shape.comp clock) =
      (restriction N shape).map (value M N F G change first next cross word clock) := by
  let clock' := shape.comp clock
  let later := timed M N F G change first next cross clock'
  let written := restricted M shape word.val
  have selected : (restriction M shape).map word = Word.reduce written := rfl
  have middle := Word.reduce_map (Column.marking N m) later (marks M N F G change first next cross clock') written
  rw [selected]
  exact (reduce_middle (entering M N F G change first next cross clock' X)
    (leaving M N F G change first next cross clock' Y) middle).trans
    ((congrArg Word.reduce (raw_restrict M N F G change first next cross shape clock word.val)).trans
      (restrict_word N shape (raw M N F G change first next cross clock word.val)).symm)

private theorem appendHEq {K : SortCategory.{u,u}} {P : Marking K} {A B C A' B' C' : K.Obj}
    (a : A = A') (b : B = B') (c : C = C') {x : Word P A B} {y : Word P B C}
    {x' : Word P A' B'} {y' : Word P B' C'} (first : HEq x x') (next : HEq y y') :
    HEq (x.append y) (x'.append y') := by
  cases a
  cases b
  cases c
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

private theorem singleHEq {n : Nat} {A B A' B' : Column N n} (a : A = A') (b : B = B')
    {f : Column.Hom A B} {g : Column.Hom A' B'} (same : HEq f g) :
    HEq (single N f) (single N g) := by
  cases a
  cases b
  cases eq_of_heq same
  rfl

private theorem wordMapHEq {K L : SortCategory.{u,u}} {P : Marking K} {Q : Marking L}
    {f g : Functor K L} (same : f = g) (keeps : ∀ {X Y} (h : K.Hom X Y), P.weak h → Q.weak (f.map h))
    (also : ∀ {X Y} (h : K.Hom X Y), P.weak h → Q.weak (g.map h)) {X Y : K.Obj} (w : Word P X Y) :
    HEq (w.map Q f keeps) (w.map Q g also) := by
  cases same
  rfl

private theorem zero_raw {n : Nat} {X Y : C.Obj} (w : LengthFiltration.Raw M X Y n) :
    raw M N F G change first next cross (Nerve.constantTime n false) w =
      ((forwardWord N n (D.id (F.obj X))).append (LengthFiltration.mappedWord M N F first X Y w)).append
        (forwardWord N n (change.component Y)) := by
  let eqX := TimedColumns.zero_column M N F G change first next cross (n := n) X
  let eqY := TimedColumns.zero_column M N F G change first next cross (n := n) Y
  have mid := wordMapHEq (TimedColumns.zero_eq M N F G change first next cross (n := n))
    (marks M N F G change first next cross (Nerve.constantTime n false))
    (fun _ proof => Column.map_marked N F first proof) w
  have mapped := mid.trans (LengthFiltration.mappedWord_heq M N F first X Y w).symm
  have before := singleHEq N rfl eqX (TimedColumns.zero_enter M N F G change first next cross X)
  have after := singleHEq N eqY rfl (TimedColumns.zero_leave M N F G change first next cross Y)
  exact eq_of_heq (appendHEq rfl eqY rfl (appendHEq rfl eqX eqY before mapped) after)

private theorem one_raw {n : Nat} {X Y : C.Obj} (w : LengthFiltration.Raw M X Y n) :
    raw M N F G change first next cross (Nerve.constantTime n true) w =
      ((forwardWord N n (change.component X)).append (LengthFiltration.mappedWord M N G next X Y w)).append
        (forwardWord N n (D.id (G.obj Y))) := by
  let eqX := TimedColumns.one_column M N F G change first next cross (n := n) X
  let eqY := TimedColumns.one_column M N F G change first next cross (n := n) Y
  have mid := wordMapHEq (TimedColumns.one_eq M N F G change first next cross (n := n))
    (marks M N F G change first next cross (Nerve.constantTime n true))
    (fun _ proof => Column.map_marked N G next proof) w
  have mapped := mid.trans (LengthFiltration.mappedWord_heq M N G next X Y w).symm
  have before := singleHEq N rfl eqX (TimedColumns.one_enter M N F G change first next cross X)
  have after := singleHEq N eqY rfl (TimedColumns.one_leave M N F G change first next cross Y)
  exact eq_of_heq (appendHEq rfl eqY rfl (appendHEq rfl eqX eqY before mapped) after)

private theorem mappedReduced {n : Nat} {X Y : C.Obj} (w : Grade M n X Y) :
    Word.reduce (LengthFiltration.mappedWord M N F first X Y w.val) =
      (mapMappingSpace N F first X Y).apply w :=
  (LengthFiltration.mapped_reduce M N F first X Y w.val).symm.trans
    (congrArg (mapMappingSpace N F first X Y).apply (Word.reduce_reduced w))

private theorem value_zero {n : Nat} {X Y : C.Obj} (w : Grade M n X Y) :
    value M N F G change first next cross w (Nerve.constantTime n false) =
      ((mapMappingSpace N F first X Y).thenMap (postPoint N (F.obj X) (forward N (change.component Y)))).apply w := by
  let idWord := forwardWord N n (D.id (F.obj X))
  let mid := LengthFiltration.mappedWord M N F first X Y w.val
  let endWord := forwardWord N n (change.component Y)
  let idReads := congrArg (fun f => f.apply (n := n) PUnit.unit) (forward_id N (F.obj X))
  have start : Word.reduce (idWord.append mid) = Word.reduce mid :=
    (Word.reduce_append idWord mid).symm.trans
      ((congrArg (fun f => f.thenDo (Word.reduce mid)) idReads).trans (left_unit N (Word.reduce mid)))
  exact (congrArg Word.reduce (zero_raw M N F G change first next cross w.val)).trans
    ((Word.reduce_append (idWord.append mid) endWord).symm.trans
      (congrArg (·.thenDo (Word.reduce endWord)) (start.trans (mappedReduced M N F first w))))

private theorem value_one {n : Nat} {X Y : C.Obj} (w : Grade M n X Y) :
    value M N F G change first next cross w (Nerve.constantTime n true) =
      ((mapMappingSpace N G next X Y).thenMap (prePoint N (G.obj Y) (forward N (change.component X)))).apply w := by
  let beginWord := forwardWord N n (change.component X)
  let mid := LengthFiltration.mappedWord M N G next X Y w.val
  let idWord := forwardWord N n (D.id (G.obj Y))
  let idReads := congrArg (fun f => f.apply (n := n) PUnit.unit) (forward_id N (G.obj Y))
  have finish : (Word.reduce (beginWord.append mid)).thenDo (Word.reduce idWord) = Word.reduce (beginWord.append mid) :=
    (congrArg (Word.reduce (beginWord.append mid)).thenDo idReads).trans (right_unit N (Word.reduce (beginWord.append mid)))
  exact (congrArg Word.reduce (one_raw M N F G change first next cross w.val)).trans
    ((Word.reduce_append (beginWord.append mid) idWord).symm.trans (finish.trans
      ((Word.reduce_append beginWord mid).symm.trans (congrArg (Word.reduce beginWord).thenDo (mappedReduced M N G next w)))))

/-- A pointwise marked natural transformation induces the actual
    simplicial homotopy on reduced hammocks. Postcomposing the first
    route by the target component and precomposing the second route by
    the source component are its literal two endpoints. -/
def homotopy (X Y : C.Obj) :
    Simplicial.Homotopy
      ((mapMappingSpace N F first X Y).thenMap (postPoint N (F.obj X) (forward N (change.component Y))))
      ((mapMappingSpace N G next X Y).thenMap (prePoint N (G.obj Y) (forward N (change.component X)))) where
  value := value M N F G change first next cross
  zero := value_zero M N F G change first next cross
  one := value_one M N F G change first next cross
  natural := value_restrict M N F G change first next cross

end
end SyntacticCwF.Hammock.MarkedTransformation
