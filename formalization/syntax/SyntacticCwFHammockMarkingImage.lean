import SyntacticCwFHammockFaithfulMapping

namespace SyntacticCwF.Hammock.MarkingImage

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M N : Marking C)
  (keeps : ∀ {X Y} (arrow : C.Hom X Y), M.weak arrow → N.weak arrow)

section Raw

variable {n : Nat}

/-- The unchanged vertical arrows of this column carry the original
    marking. -/
def AtColumn (col : Column N n) : Prop :=
  ∀ {i j} (edge : (Nerve.ordinal n).Hom i j), M.weak (col.diagram.map edge)

/-- Only the backward horizontal components require original marks. -/
def AtEdge {a b : Column N n} : {d : Direction} → Edge (Column.marking N n) d a b → Prop
  | .forward, _ => True
  | .backward, edge => ∀ i, M.weak (edge.val.component i)

/-- The reduced whole word carries original markings on its internal
    vertical arrows and its backward columns. Its exterior columns
    are checked separately. -/
def AtWord : ∀ {a b : Column N n}, Word (Column.marking N n) a b → Prop
  | _, _, .nil _ => True
  | _, _, @Word.cons _ _ _ middle _ d edge tail =>
    AtColumn M N middle ∧ AtEdge M N (d := d) edge ∧ AtWord tail

private def narrowColumn (col : Column N n) (fits : AtColumn M N col) : Column M n :=
  ⟨col.diagram, fits⟩

private def narrowEdge {a b : Column N n} (fitsA : AtColumn M N a) (fitsB : AtColumn M N b) :
    {d : Direction} → (edge : Edge (Column.marking N n) d a b) → AtEdge M N edge →
      Edge (Column.marking M n) d (narrowColumn M N a fitsA) (narrowColumn M N b fitsB)
  | .forward, edge, _ => ⟨edge.component, edge.natural⟩
  | .backward, edge, fits => ⟨⟨edge.val.component, edge.val.natural⟩, fits⟩

/-- Read back the same unreduced columns and arrows with the
    original marks visible, using exactly the supplied evidence. -/
def narrow : ∀ {a b : Column N n} (word : Word (Column.marking N n) a b)
    (fitsA : AtColumn M N a) (fitsB : AtColumn M N b), AtWord M N word →
      Word (Column.marking M n) (narrowColumn M N a fitsA) (narrowColumn M N b fitsB)
  | _, _, .nil _, _, _, _ => .nil _
  | _, _, .cons dir edge tail, fitsA, fitsB, fits =>
    .cons dir (narrowEdge M N fitsA fits.1 edge fits.2.1) (narrow tail fits.1 fitsB fits.2.2)

private abbrev columns := Column.mapFunctor N (Nerve.identity C) keeps n
private abbrev widen {a b : Column M n} (word : Word (Column.marking M n) a b) :=
  word.map (Column.marking N n) (columns M N keeps) (fun _ marked => Column.map_marked N (Nerve.identity C) keeps marked)

private theorem column_reads (col : Column N n) (fits : AtColumn M N col) :
    (columns M N keeps).obj (narrowColumn M N col fits) = col :=
  Column.ext rfl

private theorem edge_heq {a b a' b' : Column N n} {d : Direction}
    (first : a = a') (next : b = b')
    {x : Edge (Column.marking N n) d a b} {y : Edge (Column.marking N n) d a' b'} :
    (match d with
      | .forward => ∀ i, HEq (x.component i) (y.component i)
      | .backward => ∀ i, HEq (x.val.component i) (y.val.component i)) → HEq x y := by
  cases first
  cases next
  cases d with
  | forward =>
    intro same
    exact heq_of_eq (Column.hom_ext fun i => eq_of_heq (same i))
  | backward =>
    intro same
    exact heq_of_eq (Subtype.ext (Column.hom_ext fun i => eq_of_heq (same i)))

private theorem narrowedEdge_reads {a b : Column N n} (fitsA : AtColumn M N a) (fitsB : AtColumn M N b)
    {d : Direction} (edge : Edge (Column.marking N n) d a b) (fits : AtEdge M N edge) :
    HEq (Edge.map (Column.marking M n) (Column.marking N n) (columns M N keeps)
      (fun _ good => Column.map_marked N (Nerve.identity C) keeps good) (narrowEdge M N fitsA fitsB edge fits)) edge := by
  apply edge_heq N (column_reads M N keeps a fitsA) (column_reads M N keeps b fitsB)
  cases d <;> intro i <;> rfl

private theorem cons_heq {a b c a' b' c' : Column N n} {d : Direction}
    (first : a = a') (middle : b = b') (last : c = c')
    {f : Edge (Column.marking N n) d a b} {g : Edge (Column.marking N n) d a' b'}
    {w : Word (Column.marking N n) b c} {v : Word (Column.marking N n) b' c'}
    (head : HEq f g) (tail : HEq w v) :
    HEq (Word.cons (M := Column.marking N n) d f w) (Word.cons d g v : Word (Column.marking N n) a' c') := by
  cases first
  cases middle
  cases last
  cases eq_of_heq head
  cases eq_of_heq tail
  rfl

private theorem nil_heq {a b : Column N n} (same : a = b) :
    HEq (Word.nil (M := Column.marking N n) a) (Word.nil (M := Column.marking N n) b) := by cases same; rfl

theorem widened_narrow_reads : ∀ {a b : Column N n} (word : Word (Column.marking N n) a b)
    (fitsA : AtColumn M N a) (fitsB : AtColumn M N b) (fits : AtWord M N word),
    HEq (widen M N keeps (narrow M N word fitsA fitsB fits)) word
  | _, _, .nil a, fitsA, _, _ => nil_heq N (column_reads M N keeps a fitsA)
  | _, _, @Word.cons _ _ u v w _d head tail, fitsA, fitsB, fits =>
    cons_heq N (column_reads M N keeps u fitsA) (column_reads M N keeps v fits.1)
      (column_reads M N keeps w fitsB) (narrowedEdge_reads M N keeps fitsA fits.1 head fits.2.1)
      (widened_narrow_reads tail fits.1 fitsB fits.2.2)

theorem widened_has_marks : ∀ {a b : Column M n} (word : Word (Column.marking M n) a b),
    AtWord M N (widen M N keeps word)
  | _, _, .nil _ => trivial
  | _, _, @Word.cons _ _ _ v _ d head tail => by
    refine ⟨fun f => v.marked f, ?_, widened_has_marks tail⟩
    cases d
    · trivial
    · exact head.property

private theorem hasMarksHEq {a b a' b' : Column N n}
    (first : a = a') (last : b = b')
    {w : Word (Column.marking N n) a b} {v : Word (Column.marking N n) a' b'}
    (reads : HEq w v) (fits : AtWord M N w) : AtWord M N v := by
  cases first
  cases last
  cases eq_of_heq reads
  exact fits

private theorem reducedHEq {C : SortCategory.{u,u}} {T : Marking C} {a b a' b' : C.Obj}
    (first : a = a') (last : b = b')
    {w : Word T a b} {v : Word T a' b'}
    (reads : HEq w v) (fits : w.IsReduced) : v.IsReduced := by
  cases first
  cases last
  cases eq_of_heq reads
  exact fits

end Raw

variable (X Y : C.Obj)

abbrev compare := mapMappingSpace N (Nerve.identity C) keeps X Y

private theorem idObjects : Function.Injective (Nerve.identity C).obj :=
  fun {_ _} reads => reads

private theorem idArrows : ∀ {A B : C.Obj}, Function.Injective (@(Nerve.identity C).map A B) :=
  fun {_ _ _ _} reads => reads

private theorem constantsFit (n : Nat) (A : C.Obj) : AtColumn M N (Column.constant N n A) :=
  fun _ => M.identity A

private def rawNarrow {n : Nat} (w : Grade N n X Y) (fits : AtWord M N w.val) :
    LengthFiltration.Raw M X Y n :=
  narrow M N w.val (constantsFit M N n X) (constantsFit M N n Y) fits

private theorem rawNarrow_reads {n : Nat} (w : Grade N n X Y) (fits : AtWord M N w.val) :
    HEq (widen M N keeps (rawNarrow M N X Y w fits)) w.val :=
  widened_narrow_reads M N keeps w.val (constantsFit M N n X) (constantsFit M N n Y) fits

/-- A wide-marked reduced hammock with original labels already has an
    original reduced readback. No new reduction is performed. -/
def read {n : Nat} (w : Grade N n X Y) (fits : AtWord M N w.val) : Grade M n X Y := by
  let a := rawNarrow M N X Y w fits
  have reduced : (widen M N keeps a).IsReduced :=
    reducedHEq (Column.map_constant N (Nerve.identity C) keeps n X).symm
      (Column.map_constant N (Nerve.identity C) keeps n Y).symm
      (rawNarrow_reads M N keeps X Y w fits).symm w.property
  exact ⟨a, fun next step => reduced _ (Word.Step.map (Column.marking N n) (columns M N keeps)
    (fun _ good => Column.map_marked N (Nerve.identity C) keeps good) step)⟩

theorem read_widen {n : Nat} (w : Grade N n X Y) (fits : AtWord M N w.val) :
    (compare M N keeps X Y).apply (read M N keeps X Y w fits) = w := by
  let a := read M N keeps X Y w fits
  apply Subtype.ext
  exact (degree_reads M N (Nerve.identity C) keeps (idObjects (C := C)) (@idArrows C) a).trans
    (eq_of_heq ((LengthFiltration.mappedWord_heq M N (Nerve.identity C) keeps X Y a.val).trans
      (rawNarrow_reads M N keeps X Y w fits)))

theorem widen_has_marks {n : Nat} (w : Grade M n X Y) :
    AtWord M N ((compare M N keeps X Y).apply w).val := by
  have enlarged := widened_has_marks M N keeps w.val
  have reads := degree_reads M N (Nerve.identity C) keeps (idObjects (C := C)) (@idArrows C) w
  exact hasMarksHEq M N (Column.map_constant N (Nerve.identity C) keeps n X)
    (Column.map_constant N (Nerve.identity C) keeps n Y)
    ((LengthFiltration.mappedWord_heq M N (Nerve.identity C) keeps X Y w.val).symm.trans
      (heq_of_eq reads.symm)) enlarged

/-- The exact image at each degree is the stated original-label
    condition on the actual wide reduced hammock. -/
theorem image_iff {n : Nat} (w : Grade N n X Y) :
    AtWord M N w.val ↔ ∃ raw, (compare M N keeps X Y).apply raw = w :=
  ⟨fun fits => ⟨read M N keeps X Y w fits, read_widen M N keeps X Y w fits⟩,
    fun ⟨raw, reads⟩ => reads ▸ widen_has_marks M N keeps X Y raw⟩

/-- The original-label condition defines a simplicial subobject of the
    bigger hammock, not just a set of its vertices. -/
def subcomplex : Subobject (mappingSpace N X Y) where
  holds w := AtWord M N w.val
  restrict shape w fits := by
    obtain ⟨raw, reads⟩ := (image_iff M N keeps X Y w).mp fits
    have same := ((compare M N keeps X Y).natural shape raw).trans
      (congrArg ((mappingSpace N X Y).restrict shape) reads)
    exact (image_iff M N keeps X Y _).mpr ⟨(mappingSpace M X Y).restrict shape raw, same⟩

def intoSubcomplex : Simplicial.Map (mappingSpace M X Y) (subcomplex M N keeps X Y).domain where
  apply raw := ⟨(compare M N keeps X Y).apply raw, widen_has_marks M N keeps X Y raw⟩
  natural shape raw := Subtype.ext ((compare M N keeps X Y).natural shape raw)

/-- The original reduced hammock is strictly isomorphic to its
    original-label simplicial subobject inside the wider one. -/
def imageInverse : Inverse (E := Simplicial.category) (intoSubcomplex M N keeps X Y) := by
  let injective (n : Nat) := degree_injective M N (Nerve.identity C) keeps (idObjects (C := C)) (@idArrows C) X Y n
  let out : Simplicial.Map (subcomplex M N keeps X Y).domain (mappingSpace M X Y) := {
    apply w := read M N keeps X Y w.val w.property
    natural {m n} shape w := (injective m
      (((compare M N keeps X Y).natural shape (read M N keeps X Y w.val w.property)).trans
        ((congrArg ((mappingSpace N X Y).restrict shape) (read_widen M N keeps X Y w.val w.property)).trans
          (read_widen M N keeps X Y ((subcomplex M N keeps X Y).domain.restrict shape w).val
            ((subcomplex M N keeps X Y).domain.restrict shape w).property).symm))).symm
  }
  exact ⟨out, Simplicial.Map.ext fun {n} w => injective n (read_widen M N keeps X Y _ _),
    Simplicial.Map.ext fun w => Subtype.ext (read_widen M N keeps X Y w.val w.property)⟩

end
end SyntacticCwF.Hammock.MarkingImage
