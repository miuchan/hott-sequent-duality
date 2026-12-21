import SyntacticCwFHammockLowCompression
import SyntacticCwFHammockForwardArrays
import SyntacticCwFHammockFixedShapes
import SyntacticCwFHammockLowCompression
import SyntacticCwFHammockForwardArrays

namespace SyntacticCwF.Hammock.LowCompression.LongLayout

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

/-- The named vertices of the raw fixed shape `[-1; k+1; -1; l]`. -/
inductive Vertex (k l : Nat)
  | source
  | initial (i : Fin (k+1))
  | tip
  | suffix (i : Fin (l+1))

/-- The named edges retain every original adjacent arrow, the
    original final forward edge before the seam, and the seam itself. -/
inductive Leg (k l : Nat)
  | left
  | initial (i : Fin k)
  | last
  | backward
  | suffix (i : Fin l)

namespace Vertex

variable {k l : Nat}

def index : Vertex k l → Fin (k+l+4)
  | .source => 0
  | .initial i => ⟨i.val+1, by have := i.isLt; omega⟩
  | .tip => ⟨k+2, by omega⟩
  | .suffix j => ⟨k+3+j.val, by have := j.isLt; omega⟩

def decode (i : Fin (k+l+4)) : Vertex k l :=
  if first : i.val = 0 then
    .source
  else if inside : i.val ≤ k+1 then
    .initial ⟨i.val-1, by omega⟩
  else if terminal : i.val = k+2 then
    .tip
  else
    .suffix ⟨i.val-(k+3), by have := i.isLt; omega⟩

@[simp] theorem decode_index (tag : Vertex k l) : decode tag.index = tag := by
  cases tag with
  | source => rfl
  | initial i =>
    have below := i.isLt
    have inside : i.val + 1 ≤ k+1 := by omega
    simp [decode, index, inside]
  | tip =>
    have after : ¬ k+2 ≤ k+1 := by omega
    simp [decode, index, after]
  | suffix j =>
    have after : ¬ k+3+j.val ≤ k+1 := by omega
    have later : k+3+j.val ≠ k+2 := by omega
    simp [decode, index, after, later]

@[simp] theorem index_decode (i : Fin (k+l+4)) : (decode i).index = i := by
  unfold decode
  split
  · apply Fin.ext
    exact ‹i.val = 0›.symm
  · split
    · apply Fin.ext
      simp only [index]
      omega
    · split
      · apply Fin.ext
        exact ‹i.val = k+2›.symm
      · apply Fin.ext
        simp only [index]
        omega

theorem index_last : (Vertex.suffix (Fin.last l) : Vertex k l).index = Fin.last (k+l+3) := by
  apply Fin.ext
  simp [index, Fin.last]
  omega

end Vertex

namespace Leg

variable {k l : Nat}

def index : Leg k l → Fin (k+l+3)
  | .left => 0
  | .initial i => ⟨i.val+1, by have := i.isLt; omega⟩
  | .last => ⟨k+1, by omega⟩
  | .backward => ⟨k+2, by omega⟩
  | .suffix j => ⟨k+3+j.val, by have := j.isLt; omega⟩

def decode (i : Fin (k+l+3)) : Leg k l :=
  if first : i.val = 0 then
    .left
  else if inside : i.val ≤ k then
    .initial ⟨i.val-1, by omega⟩
  else if final : i.val = k+1 then
    .last
  else if seam : i.val = k+2 then
    .backward
  else
    .suffix ⟨i.val-(k+3), by have := i.isLt; omega⟩

@[simp] theorem decode_index (tag : Leg k l) : decode tag.index = tag := by
  cases tag with
  | left => rfl
  | initial i =>
    have below := i.isLt
    have inside : i.val + 1 ≤ k := by omega
    simp [decode, index, inside]
  | last =>
    have after : ¬ k+1 ≤ k := by omega
    simp [decode, index, after]
  | backward =>
    have after : ¬ k+2 ≤ k := by omega
    simp [decode, index, after]
  | suffix j =>
    have after : ¬ k+3+j.val ≤ k := by omega
    have later : k+3+j.val ≠ k+1 := by omega
    have seam : k+3+j.val ≠ k+2 := by omega
    simp [decode, index, after, later, seam]

@[simp] theorem index_decode (i : Fin (k+l+3)) : (decode i).index = i := by
  unfold decode
  split
  · apply Fin.ext
    exact ‹i.val = 0›.symm
  · split
    · apply Fin.ext
      simp only [index]
      omega
    · split
      · apply Fin.ext
        exact ‹i.val = k+1›.symm
      · split
        · apply Fin.ext
          exact ‹i.val = k+2›.symm
        · apply Fin.ext
          simp only [index]
          omega

def source : Leg k l → Vertex k l
  | .left => .source
  | .initial i => .initial i.castSucc
  | .last => .initial (Fin.last k)
  | .backward => .tip
  | .suffix i => .suffix i.castSucc

def target : Leg k l → Vertex k l
  | .left => .initial 0
  | .initial i => .initial i.succ
  | .last => .tip
  | .backward => .suffix 0
  | .suffix i => .suffix i.succ

def direction : Leg k l → Direction
  | .left | .backward => .backward
  | _ => .forward

theorem source_index (tag : Leg k l) : tag.source.index = tag.index.castSucc := by
  cases tag <;> apply Fin.ext <;> rfl

theorem target_index (tag : Leg k l) : tag.target.index = tag.index.succ := by
  cases tag <;> apply Fin.ext <;> simp [target, index, Vertex.index] <;> omega

end Leg

/-- The numbered sign array of the original positive-length Low row. -/
def signs (k l : Nat) (i : Fin (k+l+3)) : Direction := (Leg.decode i).direction

theorem signs_backward {k l : Nat} (i : Fin (k+l+3)) :
    signs k l i = .backward ↔ i.val = 0 ∨ i.val = k+2 := by
  have named := Leg.index_decode i
  cases selected : Leg.decode i with
  | left =>
    rw [selected] at named
    exact iff_of_true (by simp [signs, selected, Leg.direction]) (Or.inl (congrArg Fin.val named).symm)
  | backward =>
    rw [selected] at named
    exact iff_of_true (by simp [signs, selected, Leg.direction]) (Or.inr (congrArg Fin.val named).symm)
  | initial j =>
    rw [selected] at named
    have value := congrArg Fin.val named
    have bound := j.isLt
    have no : ¬ (i.val = 0 ∨ i.val = k+2) := by simp [Leg.index] at value; omega
    exact iff_of_false (by simp [signs, selected, Leg.direction]) no
  | last =>
    rw [selected] at named
    have value := congrArg Fin.val named
    have no : ¬ (i.val = 0 ∨ i.val = k+2) := by simp [Leg.index] at value; omega
    exact iff_of_false (by simp [signs, selected, Leg.direction]) no
  | suffix j =>
    rw [selected] at named
    have value := congrArg Fin.val named
    have no : ¬ (i.val = 0 ∨ i.val = k+2) := by simp [Leg.index] at value; omega
    exact iff_of_false (by simp [signs, selected, Leg.direction]) no


open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}} {M : Marking C} {k l : Nat} {X Y : C.Obj}

local infixr:70 " ≫ " => C.thenDo

@[simp] theorem signs_index (tag : Leg k l) : signs k l tag.index = tag.direction := by
  simp [signs]

abbrev Fixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :=
  FixedShapes.Diagram M (signs k l) X Y

private def reedge {A B A' B' : C.Obj} {d e : Direction} (direction : d = e)
    (source : A = A') (target : B = B') (edge : Edge M d A B) : Edge M e A' B' := by
  cases direction
  cases source
  cases target
  exact edge

private theorem reedge_heq {A B A' B' : C.Obj} {d e : Direction} (direction : d = e)
    (source : A = A') (target : B = B') (edge : Edge M d A B) : HEq (reedge direction source target edge) edge := by
  cases direction
  cases source
  cases target
  rfl

private def rehome {A B A' B' : C.Obj} (source : A = A') (target : B = B') (f : C.Hom A B) : C.Hom A' B' := by
  cases source
  cases target
  exact f

private theorem rehome_heq {A B A' B' : C.Obj} (source : A = A') (target : B = B') (f : C.Hom A B) :
    HEq (rehome source target f) f := by
  cases source
  cases target
  rfl

private theorem backward_value_heq {A B A' B' : C.Obj} {f : Edge M .backward A B}
    {g : Edge M .backward A' B'} (source : A = A') (target : B = B') (same : HEq f g) : HEq f.val g.val := by
  cases source
  cases target
  exact heq_of_eq (congrArg Subtype.val (eq_of_heq same))

/-- Named vertex lookup in an actual positive Low row. -/
def rowVertex (r : Row M k l X Y) : Vertex k l → C.Obj
  | .source => X
  | .initial i => r.initial.obj i
  | .tip => r.tip
  | .suffix i => r.suffix.obj i

/-- Named arrow lookup in an actual positive Low row. -/
def rowLeg (r : Row M k l X Y) : (tag : Leg k l) → Edge M tag.direction (rowVertex r tag.source) (rowVertex r tag.target)
  | .left => ⟨r.left, r.leftMarked⟩
  | .initial i => (ForwardArrays.ofNerve r.initial).edge i
  | .last => r.last
  | .backward => ⟨r.backward, r.backwardMarked⟩
  | .suffix i => (ForwardArrays.ofNerve r.suffix).edge i

private theorem rawLeg_heq (r : Row M k l X Y) {a b : Leg k l} (same : a = b) :
    HEq (rowLeg r a) (rowLeg r b) := by
  cases same
  rfl

private theorem drawVertex_source {i : Fin (k+l+3)} (r : Row M k l X Y) (tag : Leg k l) (same : tag.index = i) :
    rowVertex r tag.source = rowVertex r (Vertex.decode i.castSucc) := by
  rw [← same, ← tag.source_index, Vertex.decode_index]

private theorem drawVertex_target {i : Fin (k+l+3)} (r : Row M k l X Y) (tag : Leg k l) (same : tag.index = i) :
    rowVertex r tag.target = rowVertex r (Vertex.decode i.succ) := by
  rw [← same, ← tag.target_index, Vertex.decode_index]

/-- Number the actual row vertices and edges without composing or
    replacing any original arrow. -/
def draw (r : Row M k l X Y) : Fixed M k l X Y where
  vertex i := rowVertex r (Vertex.decode i)
  start := rfl
  finish := by
    rw [← Vertex.index_last (k := k) (l := l), Vertex.decode_index]
    exact r.finish
  edge i :=
    let tag := Leg.decode i
    reedge rfl (drawVertex_source r tag (Leg.index_decode i)) (drawVertex_target r tag (Leg.index_decode i)) (rowLeg r tag)

/-- Read the same named arrow back from the numbered shape. -/
def readLeg (r : Fixed M k l X Y) (tag : Leg k l) :
    Edge M tag.direction (r.vertex tag.source.index) (r.vertex tag.target.index) :=
  reedge (signs_index tag) (congrArg r.vertex tag.source_index.symm) (congrArg r.vertex tag.target_index.symm)
    (r.edge tag.index)

theorem draw_vertex (r : Row M k l X Y) (tag : Vertex k l) :
    (draw r).vertex tag.index = rowVertex r tag :=
  congrArg (rowVertex r) (Vertex.decode_index tag)

theorem draw_leg (r : Row M k l X Y) (tag : Leg k l) : HEq (readLeg (draw r) tag) (rowLeg r tag) := by
  have numbered : HEq ((draw r).edge tag.index) (rowLeg r (Leg.decode tag.index)) :=
    reedge_heq rfl (drawVertex_source r (Leg.decode tag.index) (Leg.index_decode tag.index))
      (drawVertex_target r (Leg.decode tag.index) (Leg.index_decode tag.index)) (rowLeg r (Leg.decode tag.index))
  exact (reedge_heq _ _ _ _).trans (numbered.trans (rawLeg_heq r (Leg.decode_index tag)))

private def readInitial (r : Fixed M k l X Y) : ForwardArrays.Array C k :=
  ⟨fun i => r.vertex (Vertex.initial i : Vertex k l).index, fun i => readLeg r (.initial i)⟩

private def readSuffix (r : Fixed M k l X Y) : ForwardArrays.Array C l :=
  ⟨fun i => r.vertex (Vertex.suffix i : Vertex k l).index, fun i => readLeg r (.suffix i)⟩

/-- Read the original initial and suffix strings from their adjacent
    arrows. Their longer composites are the ordinal reconstructions. -/
def read (r : Fixed M k l X Y) : Row M k l X Y where
  initial := (readInitial r).toNerve
  tip := r.vertex (Vertex.tip : Vertex k l).index
  last := readLeg r .last
  left := rehome rfl r.start (readLeg r .left).val
  leftMarked := by
    have marked := (readLeg r .left).property
    change M.weak (rehome rfl r.start (readLeg r .left).val)
    have keep {A B B' : C.Obj} (f : C.Hom A B) (same : B = B') (known : M.weak f) :
        M.weak (rehome rfl same f) := by cases same; exact known
    exact keep _ r.start marked
  suffix := (readSuffix r).toNerve
  finish := (congrArg r.vertex Vertex.index_last).trans r.finish
  backward := (readLeg r .backward).val
  backwardMarked := (readLeg r .backward).property

private theorem arrays_ext {len : Nat} {a b : ForwardArrays.Array C len}
    (vertices : a.vertex = b.vertex) (edges : ∀ i, HEq (a.edge i) (b.edge i)) : a = b := by
  cases a
  cases b
  cases vertices
  have same := funext fun i => eq_of_heq (edges i)
  cases same
  rfl

theorem read_draw_initial (r : Row M k l X Y) : (read (draw r)).initial = r.initial := by
  have arrays : readInitial (draw r) = ForwardArrays.ofNerve r.initial :=
    arrays_ext (funext fun i => draw_vertex r (.initial i)) (fun i => draw_leg r (.initial i))
  exact (congrArg ForwardArrays.Array.toNerve arrays).trans (ForwardArrays.toNerve_ofNerve r.initial)

theorem read_draw_suffix (r : Row M k l X Y) : (read (draw r)).suffix = r.suffix := by
  have arrays : readSuffix (draw r) = ForwardArrays.ofNerve r.suffix :=
    arrays_ext (funext fun i => draw_vertex r (.suffix i)) (fun i => draw_leg r (.suffix i))
  exact (congrArg ForwardArrays.Array.toNerve arrays).trans (ForwardArrays.toNerve_ofNerve r.suffix)

private theorem row_ext {a b : Row M k l X Y} (initial : a.initial = b.initial) (tip : a.tip = b.tip)
    (suffix : a.suffix = b.suffix) (last : HEq a.last b.last) (left : HEq a.left b.left)
    (backward : HEq a.backward b.backward) : a = b := by
  cases a
  cases b
  cases initial
  cases tip
  cases suffix
  cases last
  cases left
  cases backward
  rfl

theorem read_draw (r : Row M k l X Y) : read (draw r) = r := by
  refine row_ext (read_draw_initial r) (draw_vertex r .tip) (read_draw_suffix r) (draw_leg r .last) ?_ ?_
  · have first : HEq (read (draw r)).left (readLeg (draw r) .left).val :=
      rehome_heq rfl (draw r).start (readLeg (draw r) .left).val
    exact first.trans (backward_value_heq (draw_vertex r .source) (draw_vertex r (.initial 0)) (draw_leg r .left))
  · exact backward_value_heq (draw_vertex r .tip) (draw_vertex r (.suffix 0)) (draw_leg r .backward)

private theorem read_vertex (r : Fixed M k l X Y) (tag : Vertex k l) :
    rowVertex (read r) tag = r.vertex tag.index := by
  cases tag with
  | source => exact r.start.symm
  | initial => rfl
  | tip => rfl
  | suffix => rfl

private theorem backward_rehome_heq {A A' B : C.Obj} (f : Edge M .backward A B) (same : A = A')
    (marked : M.weak (rehome rfl same f.val)) :
    HEq (⟨rehome rfl same f.val, marked⟩ : Edge M .backward A' B) f := by
  cases same
  rfl

private theorem read_namedLeg (r : Fixed M k l X Y) (tag : Leg k l) :
    HEq (rowLeg (read r) tag) (readLeg r tag) := by
  cases tag with
  | left => exact backward_rehome_heq (readLeg r .left) r.start (read r).leftMarked
  | initial i => exact heq_of_eq ((readInitial r).toNerve_edge i)
  | last => rfl
  | backward => rfl
  | suffix i => exact heq_of_eq ((readSuffix r).toNerve_edge i)

theorem draw_read (r : Fixed M k l X Y) : draw (read r) = r := by
  refine FixedShapes.Diagram.ext (first := draw (read r)) (next := r) ?_ ?_
  · funext i
    exact (read_vertex r (Vertex.decode i)).trans (congrArg r.vertex (Vertex.index_decode i))
  · intro i
    have numbered : HEq ((draw (read r)).edge i) (rowLeg (read r) (Leg.decode i)) :=
      reedge_heq rfl (drawVertex_source (read r) (Leg.decode i) (Leg.index_decode i))
        (drawVertex_target (read r) (Leg.decode i) (Leg.index_decode i)) (rowLeg (read r) (Leg.decode i))
    refine numbered.trans ((read_namedLeg r (Leg.decode i)).trans ((reedge_heq _ _ _ _).trans ?_))
    exact (show ∀ (j : Fin (k+l+3)), j = i → HEq (r.edge j) (r.edge i) from
      fun j equal => by cases equal; rfl) (Leg.decode i).index (Leg.index_decode i)


/-- Change the written types of all four edges of one strict square
    by exact transport, without changing the square's orientation. -/
private theorem square_transport {A B A' B' T U T' U' : C.Obj} {d e : Direction}
    {l₁ : C.Hom A A'} {r₁ : C.Hom B B'} {l₂ : C.Hom T T'} {r₂ : C.Hom U U'}
    {a₁ : Edge M d A B} {b₁ : Edge M d A' B'} {a₂ : Edge M e T U} {b₂ : Edge M e T' U'}
    (as : A = T) (bs : B = U) (atEnd : A' = T') (bt : B' = U') (directions : d = e)
    (left : HEq l₁ l₂) (right : HEq r₁ r₂) (first : HEq a₁ a₂) (next : HEq b₁ b₂)
    (commutes : FixedShapes.Square M l₁ r₁ a₁ b₁) : FixedShapes.Square M l₂ r₂ a₂ b₂ := by
  cases as
  cases bs
  cases atEnd
  cases bt
  cases directions
  cases left
  cases right
  cases first
  cases next
  exact commutes

/-- The actual vertical arrow of a Low ladder at a named vertex. -/
def rowValue {a b : Row M k l X Y} (move : Row.Move a b) : (tag : Vertex k l) →
    C.Hom (rowVertex a tag) (rowVertex b tag)
  | .source => C.id X
  | .initial i => move.initial.component i
  | .tip => move.tip
  | .suffix i => move.suffix.component i

private theorem rowValue_marked {a b : Row M k l X Y} (move : Row.Move a b) :
    ∀ tag : Vertex k l, M.weak (rowValue move tag)
  | .source => M.identity X
  | .initial i => move.prefixMarked i
  | .tip => move.tipMarked
  | .suffix i => move.suffixMarked i

private theorem rowValue_heq {a b : Row M k l X Y} (move : Row.Move a b) {first next : Vertex k l}
    (same : first = next) : HEq (rowValue move first) (rowValue move next) := by cases same; rfl

private theorem rowSquare {a b : Row M k l X Y} (move : Row.Move a b) :
    ∀ tag : Leg k l, FixedShapes.Square M (rowValue move tag.source) (rowValue move tag.target) (rowLeg a tag) (rowLeg b tag)
  | .left => move.left.trans (C.then_id a.left).symm
  | .initial i => (move.initial.natural (a := i.castSucc) (b := i.succ) ⟨Nat.le_succ i.val⟩).symm
  | .last => move.last
  | .backward => move.backward
  | .suffix i => (move.suffix.natural (a := i.castSucc) (b := i.succ) ⟨Nat.le_succ i.val⟩).symm

private theorem decode_source (i : Fin (k+l+3)) : (Leg.decode i).source = Vertex.decode i.castSucc := by
  exact (Vertex.decode_index (Leg.decode i).source).symm.trans
    (congrArg Vertex.decode ((Leg.decode i).source_index.trans
      (congrArg Fin.castSucc (Leg.index_decode i))))

private theorem decode_target (i : Fin (k+l+3)) : (Leg.decode i).target = Vertex.decode i.succ := by
  exact (Vertex.decode_index (Leg.decode i).target).symm.trans
    (congrArg Vertex.decode ((Leg.decode i).target_index.trans
      (congrArg Fin.succ (Leg.index_decode i))))

private theorem draw_edge_decode (r : Row M k l X Y) (i : Fin (k+l+3)) :
    HEq (rowLeg r (Leg.decode i)) ((draw r).edge i) :=
  (reedge_heq rfl (drawVertex_source r (Leg.decode i) (Leg.index_decode i))
    (drawVertex_target r (Leg.decode i) (Leg.index_decode i)) (rowLeg r (Leg.decode i))).symm

/-- At its numbered position the original signed arrow is unchanged,
    with only the exact vertex and sign transports. -/
theorem draw_edge_at (r : Row M k l X Y) (tag : Leg k l) :
    HEq ((draw r).edge tag.index) (rowLeg r tag) :=
  (draw_edge_decode r tag.index).symm.trans (rawLeg_heq r (Leg.decode_index tag))

/-- Number each original vertical ladder component, preserving
    every named signed square and its two fixed endpoint identities. -/
def drawMove {a b : Row M k l X Y} (move : Row.Move a b) :
    FixedShapes.Move (draw a) (draw b) where
  value i := rowValue move (Vertex.decode i)
  marked i := rowValue_marked move (Vertex.decode i)
  start := rowValue_heq move (Vertex.decode_index (Vertex.source : Vertex k l))
  finish := by
    have name : Vertex.decode (Fin.last (k+l+3)) = (Vertex.suffix (Fin.last l) : Vertex k l) :=
      (congrArg Vertex.decode (Vertex.index_last (k := k) (l := l)).symm).trans (Vertex.decode_index _)
    exact (rowValue_heq move name).trans move.finish
  squares i := by
    let tag := Leg.decode i
    exact square_transport (congrArg (rowVertex a) (decode_source i))
      (congrArg (rowVertex a) (decode_target i)) (congrArg (rowVertex b) (decode_source i))
      (congrArg (rowVertex b) (decode_target i)) rfl
      (rowValue_heq move (decode_source i)) (rowValue_heq move (decode_target i))
      (draw_edge_decode a i) (draw_edge_decode b i) (rowSquare move tag)

/-- The numbered move has the original vertical component at each
    named vertex. -/
theorem drawMove_at {a b : Row M k l X Y} (move : Row.Move a b) (tag : Vertex k l) :
    HEq ((drawMove move).value tag.index) (rowValue move tag) :=
  rowValue_heq move (Vertex.decode_index tag)

private theorem namedSquare {a b : Fixed M k l X Y} (move : FixedShapes.Move a b) (tag : Leg k l) :
    FixedShapes.Square M (move.value tag.source.index) (move.value tag.target.index) (readLeg a tag) (readLeg b tag) := by
  exact square_transport (congrArg a.vertex tag.source_index.symm) (congrArg a.vertex tag.target_index.symm)
    (congrArg b.vertex tag.source_index.symm) (congrArg b.vertex tag.target_index.symm) (signs_index tag)
    (show HEq (move.value tag.index.castSucc) (move.value tag.source.index) from
      have eq := tag.source_index.symm
      have h : ∀ x y : Fin (k+l+4), x = y → HEq (move.value x) (move.value y) := by
        intro x y same
        cases same
        rfl
      h _ _ eq)
    (show HEq (move.value tag.index.succ) (move.value tag.target.index) from
      have eq := tag.target_index.symm
      have h : ∀ x y : Fin (k+l+4), x = y → HEq (move.value x) (move.value y) := by
        intro x y same
        cases same
        rfl
      h _ _ eq)
    (reedge_heq (signs_index tag) _ _ (a.edge tag.index)).symm
    (reedge_heq (signs_index tag) _ _ (b.edge tag.index)).symm (move.squares tag.index)

private theorem readLeft_square {A A' B B' X : C.Obj} (leftEnd : A = X) (rightEnd : A' = X)
    {left : C.Hom A A'} {right : C.Hom B B'} (identity : HEq left (C.id X))
    {f : C.Hom B A} {g : C.Hom B' A'} (square : right ≫ g = f ≫ left) :
    right ≫ rehome rfl rightEnd g = rehome rfl leftEnd f := by
  cases leftEnd
  cases rightEnd
  exact square.trans ((congrArg (C.thenDo f) (eq_of_heq identity)).trans (C.then_id f))

/-- Read each original ladder back as a pair of strict ordinal
    transformations and the original tip arrow. -/
def readMove {a b : Fixed M k l X Y} (move : FixedShapes.Move a b) : Row.Move (read a) (read b) where
  initial := ForwardArrays.AdjacentMap.toTransformation
    { component := fun i => move.value (Vertex.initial i : Vertex k l).index
      square := fun i => (namedSquare move (.initial i)).symm }
  prefixMarked i := move.marked (Vertex.initial i : Vertex k l).index
  tip := move.value (Vertex.tip : Vertex k l).index
  tipMarked := move.marked (Vertex.tip : Vertex k l).index
  suffix := ForwardArrays.AdjacentMap.toTransformation
    { component := fun i => move.value (Vertex.suffix i : Vertex k l).index
      square := fun i => (namedSquare move (.suffix i)).symm }
  suffixMarked i := move.marked (Vertex.suffix i : Vertex k l).index
  finish := by
    change HEq (move.value (Vertex.suffix (Fin.last l) : Vertex k l).index) (C.id Y)
    rw [Vertex.index_last]
    exact move.finish
  left := readLeft_square a.start b.start move.start (namedSquare move .left)
  last := namedSquare move .last
  backward := namedSquare move .backward

private theorem rowValue_id (r : Row M k l X Y) (tag : Vertex k l) :
    rowValue ((Row.category M k l X Y).id r) tag = C.id (rowVertex r tag) := by
  cases tag <;> rfl

private theorem rowValue_comp {a b c : Row M k l X Y} (f : Row.Move a b) (g : Row.Move b c) (tag : Vertex k l) :
    rowValue ((Row.category M k l X Y).thenDo f g) tag = rowValue f tag ≫ rowValue g tag := by
  cases tag
  · exact (C.id_then _).symm
  · rfl
  · rfl
  · rfl

/-- Literal change of finite layout on the original row category. -/
def toFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (Row.category M k l X Y) (FixedShapes.category M (signs k l) X Y) where
  obj := draw
  map := drawMove
  map_id r := FixedShapes.Move.ext fun i => rowValue_id r (Vertex.decode i)
  map_comp f g := FixedShapes.Move.ext fun i => rowValue_comp f g (Vertex.decode i)

def fromFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (FixedShapes.category M (signs k l) X Y) (Row.category M k l X Y) where
  obj := read
  map := readMove
  map_id _ := Row.Move.ext (fun _ => rfl) rfl (fun _ => rfl)
  map_comp _ _ := Row.Move.ext (fun _ => rfl) rfl (fun _ => rfl)

private theorem rowMove_heq {a b a' b' : Row M k l X Y} {f : Row.Move a b} {g : Row.Move a' b'}
    (source : a = a') (target : b = b')
    (initial : ∀ i, HEq (f.initial.component i) (g.initial.component i)) (tip : HEq f.tip g.tip)
    (suffix : ∀ i, HEq (f.suffix.component i) (g.suffix.component i)) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Row.Move.ext (fun i => eq_of_heq (initial i)) (eq_of_heq tip) (fun i => eq_of_heq (suffix i)))

theorem toFixed_fromFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    (toFixed M k l X Y).comp (fromFixed M k l X Y) = Nerve.identity (Row.category M k l X Y) := by
  refine Functor.ext_pointwise (first := (toFixed M k l X Y).comp (fromFixed M k l X Y))
    (next := Nerve.identity (Row.category M k l X Y)) read_draw ?_
  intro a b f
  apply rowMove_heq (read_draw a) (read_draw b)
  · intro i
    change HEq (rowValue f (Vertex.decode (Vertex.initial i : Vertex k l).index)) (f.initial.component i)
    rw [Vertex.decode_index]
    rfl
  · change HEq (rowValue f (Vertex.decode (Vertex.tip : Vertex k l).index)) f.tip
    rw [Vertex.decode_index]
    rfl
  · intro i
    change HEq (rowValue f (Vertex.decode (Vertex.suffix i : Vertex k l).index)) (f.suffix.component i)
    rw [Vertex.decode_index]
    rfl

theorem fromFixed_toFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    (fromFixed M k l X Y).comp (toFixed M k l X Y) = Nerve.identity (FixedShapes.category M (signs k l) X Y) := by
  refine Functor.ext_pointwise (first := (fromFixed M k l X Y).comp (toFixed M k l X Y))
    (next := Nerve.identity (FixedShapes.category M (signs k l) X Y)) draw_read ?_
  intro a b f
  apply FixedShapes.Move.heq (draw_read a) (draw_read b)
  intro i
  change HEq (rowValue (readMove f) (Vertex.decode i)) (f.value i)
  have original : HEq (f.value (Vertex.decode i).index) (f.value i) := by
    have h : ∀ j : Fin (k+l+4), j = i → HEq (f.value j) (f.value i) := by
      intro j same
      cases same
      rfl
    exact h _ (Vertex.index_decode i)
  have reads : HEq (rowValue (readMove f) (Vertex.decode i)) (f.value (Vertex.decode i).index) := by
    cases selected : Vertex.decode i with
    | source => exact f.start.symm
    | initial => rfl
    | tip => rfl
    | suffix => rfl
  exact reads.trans original

end SyntacticCwF.Hammock.LowCompression.LongLayout
