import SyntacticCwFHammockHorizontalSubcomplex

namespace SyntacticCwF.Hammock.IndependentReductionGrid

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open HorizontalReplacement (strongBackwards horizontalSubcomplex)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C) (X : Simplicial.{u})

/-- A marked column varying simplicially with the whole parameter simplex. -/
structure ColumnFamily where
  read {n : Nat} : X.grade n → Column M n
  natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (x : X.grade n) :
    read (X.restrict shape x) = (read x).restrict shape

def constantColumn (A : C.Obj) : ColumnFamily M X where
  read := fun {_} _ => Column.constant M _ A
  natural _ _ := rfl

private abbrev restrictWord {m n : Nat} (shape : Nerve.OrdinalMap m n) {A B : Column M n}
    (word : Word (Column.marking M n) A B) :=
  word.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)

/-- A single local timed replacement, retaining its original two moving cuts. -/
structure TimedBlock (A B : ColumnFamily M X) where
  word {n : Nat} (x : X.grade n) (time : Nerve.OrdinalMap n 1) : Word (Column.marking M n) (A.read x) (B.read x)
  strong {n : Nat} (x : X.grade n) (time : Nerve.OrdinalMap n 1) : strongBackwards M (V := V.weak) (word x time)
  natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (x : X.grade n) (time : Nerve.OrdinalMap n 1) :
    HEq (word (X.restrict shape x) (shape.comp time)) (restrictWord M shape (word x time))

/-- Every cut in a finite ordered family of disjoint blocks is named.
    All blocks may share exterior parameter data. -/
inductive Blocks : ColumnFamily M X → ColumnFamily M X → Nat → Type u
  | nil (A : ColumnFamily M X) : Blocks A A 0
  | cons {A B D : ColumnFamily M X} {k : Nat} (head : TimedBlock M V X A B) (tail : Blocks B D k) : Blocks A D (k+1)

private theorem appendHEq {n : Nat} {A B D A' B' D' : Column M n}
    {first : Word (Column.marking M n) A B} {next : Word (Column.marking M n) B D}
    {first' : Word (Column.marking M n) A' B'} {next' : Word (Column.marking M n) B' D'}
    (start : A = A') (mid : B = B') (finish : D = D') (left : HEq first first') (right : HEq next next') :
    HEq (first.append next) (first'.append next') := by
  cases start
  cases mid
  cases finish
  cases left
  cases right
  rfl

variable {A B : ColumnFamily M X} {k : Nat}

def word {n : Nat} (x : X.grade n) :
    ∀ {A B k}, Blocks M V X A B k → (Fin k → Nerve.OrdinalMap n 1) → Word (Column.marking M n) (A.read x) (B.read x)
  | _, _, 0, .nil A, _ => Word.nil (M := Column.marking M n) (A.read x)
  | _, _, _+1, .cons head tail, time => (head.word x (time 0)).append (word x tail (fun i => time i.succ))

theorem word_strong {n : Nat} (x : X.grade n) :
    ∀ {A B k} (blocks : Blocks M V X A B k) (time : Fin k → Nerve.OrdinalMap n 1),
      strongBackwards M (V := V.weak) (word M V X x blocks time)
  | _, _, 0, .nil _, _ => trivial
  | _, _, _+1, .cons head tail, time => HorizontalReplacement.append_strong M V _ _ (head.strong x (time 0))
    (word_strong x tail (fun i => time i.succ))

/-- Independent reductions can be timed separately without changing
    any relative restriction or shared moving seam. -/
theorem word_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (x : X.grade n) :
    ∀ {A B k} (blocks : Blocks M V X A B k) (time : Fin k → Nerve.OrdinalMap n 1),
      HEq (word M V X (X.restrict shape x) blocks (fun i => shape.comp (time i)))
        (restrictWord M shape (word M V X x blocks time))
  | _, _, 0, .nil A, _ => by
    change HEq (Word.nil (M := Column.marking M m) (A.read (X.restrict shape x)))
      (Word.nil (M := Column.marking M m) ((A.read x).restrict shape))
    rw [A.natural]
  | A, B, _+1, @Blocks.cons _ _ _ _ _ mid _ _ head tail, time => by
    exact (appendHEq M (A.natural shape x) (mid.natural shape x) (B.natural shape x)
      (head.natural shape x (time 0)) (word_natural shape x tail (fun i => time i.succ))).trans
      (heq_of_eq (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ mark => Column.restrict_marked shape mark) (head.word x (time 0))
        (word M V X x tail (fun i => time i.succ))).symm)

/-- The actual simplicial product of `k` interval simplicial sets. -/
def times (k : Nat) : Simplicial.{u} where
  grade n := ULift.{u} (Fin k → Nerve.OrdinalMap n 1)
  restrict shape t := ⟨fun i => shape.comp (t.down i)⟩
  ident _ := ULift.ext (funext fun _ => rfl)
  comp _ _ _ := ULift.ext (funext fun _ => rfl)

private abbrev setTime {l n : Nat} (time : Fin l → Nerve.OrdinalMap n 1) : Sum Bool (Fin l) → Nerve.OrdinalMap n 1
  | .inl b => Nerve.constantTime n b
  | .inr i => time i

/-- Insert any prescribed constant face or repeat any free coordinate. -/
def timeMap {k l : Nat} (axes : Fin k → Sum Bool (Fin l)) : Simplicial.Map (times.{u} l) (times.{u} k) where
  apply t := ⟨fun i => setTime t.down (axes i)⟩
  natural shape t := ULift.ext <| funext fun i => by
    change setTime (fun j => shape.comp (t.down j)) (axes i) = shape.comp (setTime t.down (axes i))
    cases axes i
    · exact rfl
    · rfl

theorem timeMap_comp {k l j : Nat} (axes : Fin k → Sum Bool (Fin l)) (new : Fin l → Sum Bool (Fin j)) :
    (timeMap new).thenMap (timeMap axes) = timeMap (fun i => match axes i with
      | .inl b => .inl b
      | .inr j => new j) := by
  apply Simplicial.Map.ext
  intro n t
  apply ULift.ext
  apply funext
  intro i
  change setTime (fun i => setTime t.down (new i)) (axes i) =
    setTime t.down (match axes i with | .inl b => .inl b | .inr j => new j)
  cases axes i <;> rfl

variable (L R : C.Obj)

/-- Draw an arbitrary finite product of disjoint timed local reductions
    in the actual stronger-horizontal hammock mapping subcomplex. -/
def draw (blocks : Blocks M V X (constantColumn M X L) (constantColumn M X R) k) :
    Simplicial.Map (simplicialProduct X (times k)) (horizontalSubcomplex M V L R).domain where
  apply xt := ⟨Word.reduce (word M V X xt.1 blocks xt.2.down),
    HorizontalReplacement.reduce_strong M V _ (word_strong M V X xt.1 blocks xt.2.down)⟩
  natural shape xt := Subtype.ext
    ((congrArg Word.reduce (eq_of_heq (word_natural M V X shape xt.1 blocks xt.2.down))).trans
      (restrict_word M shape (word M V X xt.1 blocks xt.2.down)).symm)

private def keepInput {k l : Nat} (axes : Fin k → Sum Bool (Fin l)) :
    Simplicial.Map (simplicialProduct X (times l)) (simplicialProduct X (times k)) where
  apply xt := (xt.1, (timeMap axes).apply xt.2)
  natural shape xt := Prod.ext rfl ((timeMap axes).natural shape xt.2)

/-- Every face is read by literally selecting the given endpoint of
    each fixed local transition; all other blocks keep their own time. -/
def face {k l : Nat} (blocks : Blocks M V X (constantColumn M X L) (constantColumn M X R) k)
    (axes : Fin k → Sum Bool (Fin l)) :
    Simplicial.Map (simplicialProduct X (times l)) (horizontalSubcomplex M V L R).domain :=
  (keepInput X axes).thenMap (draw M V X L R blocks)

theorem face_comp {k l j : Nat} (blocks : Blocks M V X (constantColumn M X L) (constantColumn M X R) k)
    (axes : Fin k → Sum Bool (Fin l)) (new : Fin l → Sum Bool (Fin j)) :
    (keepInput X new).thenMap (face M V X L R blocks axes) = face M V X L R blocks (fun i => match axes i with
      | .inl b => .inl b
      | .inr j => new j) := by
  apply Simplicial.Map.ext
  intro n xt
  apply congrArg (draw M V X L R blocks).apply
  exact Prod.ext rfl (congrArg (fun f : Simplicial.Map (times.{u} j) (times.{u} k) => f.apply xt.2) (timeMap_comp axes new))


/-- A common face of two block grids may use different representatives
    of the same reduced local word. Cuts and the order of blocks remain
    fixed, and each shared face can itself have free time coordinates. -/
inductive FaceAgreement (l : Nat) : ∀ {A B k}, Blocks M V X A B k → Blocks M V X A B k →
    (Fin k → Sum Bool (Fin l)) → (Fin k → Sum Bool (Fin l)) → Prop
  | nil (A : ColumnFamily M X) (first next : Fin 0 → Sum Bool (Fin l)) : FaceAgreement l (.nil A) (.nil A) first next
  | cons {A B D : ColumnFamily M X} {k : Nat}
      {a b : TimedBlock M V X A B} {as bs : Blocks M V X B D k}
      {first next : Fin (k+1) → Sum Bool (Fin l)}
      (head : ∀ {n : Nat} (x : X.grade n) (time : Fin l → Nerve.OrdinalMap n 1),
        Word.reduce (a.word x (setTime time (first 0))) = Word.reduce (b.word x (setTime time (next 0))))
      (tail : FaceAgreement l as bs (fun i => first i.succ) (fun i => next i.succ)) :
      FaceAgreement l (.cons a as) (.cons b bs) first next

private theorem reducesOfAgrees {l : Nat} {A B : ColumnFamily M X}
    {k : Nat} {a b : Blocks M V X A B k} {first next : Fin k → Sum Bool (Fin l)}
    (agrees : FaceAgreement M V X l a b first next) {n : Nat} (x : X.grade n) (time : Fin l → Nerve.OrdinalMap n 1) :
    Word.reduce (word M V X x a (fun i => setTime time (first i))) =
      Word.reduce (word M V X x b (fun i => setTime time (next i))) := by
  induction agrees with
  | nil _ _ _ => rfl
  | @cons A mid B _ a b as bs first next_head head _ below =>
    exact (Word.reduce_append _ _).symm.trans
      ((congrArg (fun w : Word.Reduced (M := Column.marking M n) (A.read x) (mid.read x) =>
          Word.reduce (w.val.append (Word.reduce (word M V X x as (fun i => setTime time (first i.succ)))).val))
        (head x time)).trans
        ((congrArg (fun w : Word.Reduced (M := Column.marking M n) (mid.read x) (B.read x) =>
            Word.reduce ((Word.reduce (b.word x (setTime time (next_head 0)))).val.append w.val)) below).trans
          (Word.reduce_append _ _)))

/-- Any two independently assembled grids agree strictly along every
    specified common face once their local face words have the same
    reductions. This permits literal deletions and fusions at the seam
    between successive local time pieces. -/
theorem face_glues {k l : Nat} {a b : Blocks M V X (constantColumn M X L) (constantColumn M X R) k}
    {first next : Fin k → Sum Bool (Fin l)} (agrees : FaceAgreement M V X l a b first next) :
    face M V X L R a first = face M V X L R b next :=
  Simplicial.Map.ext fun input => Subtype.ext (reducesOfAgrees M V X agrees input.1 input.2.down)

end
end SyntacticCwF.Hammock.IndependentReductionGrid
