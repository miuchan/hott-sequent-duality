import SyntacticCwFHammockIdentityBoundaryRealization
import SyntacticCwFHammockLengthCharts

namespace SyntacticCwF.Hammock.FixedChartRealization

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open GuardedCarrierReflection (composeInverse mapInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFiniteUnion (Preserves restrictMap)
open FixedShapes (wordSigns Diagram Move)
open IdentitySubsets (chart Layout Padding face insertIntoFace faceInverse numbered numberedInverse positionLayout)
open LengthFiltration (Raw mappedWord mappedWord_heq mappedWord_natural)

universe u v w

noncomputable section

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D) (F : Functor C D)
  (keeps : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow)) (A B : C.Obj)

private theorem mappedId {P Q R : C.Obj} (left : P = R) (right : Q = R) {arrow : C.Hom P Q}
    (id : HEq arrow (C.id R)) : HEq (F.map arrow) (D.id (F.obj R)) := by
  cases left
  cases right
  exact heq_of_eq ((congrArg F.map (eq_of_heq id)).trans (F.map_id _))

private theorem mappedSquare {P Q P' Q' : C.Obj} {d : Direction} {left : C.Hom P P'} {right : C.Hom Q Q'}
    {first : Edge M d P Q} {next : Edge M d P' Q'} (square : FixedShapes.Square M left right first next) :
    FixedShapes.Square N (F.map left) (F.map right) (Edge.map M N F keeps first) (Edge.map M N F keeps next) := by
  cases d with
  | forward =>
    exact (F.map_comp left next).symm.trans ((congrArg F.map square).trans (F.map_comp first right))
  | backward =>
    exact (F.map_comp right next.val).symm.trans ((congrArg F.map square).trans (F.map_comp first.val left))

/-- Apply the original marked functor to each vertex and every vertical and
    signed horizontal arrow of a fixed-shape ladder. -/
def fixedMap {k : Nat} (sign : Fin k → Direction) :
    Functor (FixedShapes.category M sign A B) (FixedShapes.category N sign (F.obj A) (F.obj B)) where
  obj := FixedShapes.mapDiagram N F keeps
  map {first next} arrow :=
    ⟨fun i => F.map (arrow.value i), fun i => keeps (arrow.value i) (arrow.marked i),
      mappedId F first.start next.start arrow.start, mappedId F first.finish next.finish arrow.finish,
      fun i => mappedSquare M N F keeps (arrow.squares i)⟩
  map_id first := Move.ext fun i => F.map_id (first.vertex i)
  map_comp first next := Move.ext fun i => F.map_comp (first.value i) (next.value i)

private theorem rowMap {n : Nat} {U V : Column M n} {d : Direction} (edge : Edge (Column.marking M n) d U V)
    (r : Fin (n+1)) :
    Edge.map (Column.marking N n) N (FixedShapes.rowFunctor N r) (FixedShapes.rowFunctor_marked r)
      (Edge.map (Column.marking M n) (Column.marking N n) (Column.mapFunctor N F keeps n)
        (fun _ marked => Column.map_marked N F keeps marked) edge) =
    Edge.map M N F keeps
      (Edge.map (Column.marking M n) M (FixedShapes.rowFunctor M r) (FixedShapes.rowFunctor_marked r) edge) := by
  cases d <;> rfl

private theorem diagramHEq {K : Marking C} {k : Nat} {sign : Fin k → Direction} {P Q P' Q' : C.Obj}
    (left : P = P') (right : Q = Q') {first : Diagram K sign P Q} {next : Diagram K sign P' Q'}
    (vertices : first.vertex = next.vertex) (edges : ∀ i, HEq (first.edge i) (next.edge i)) : HEq first next := by
  cases left
  cases right
  exact heq_of_eq (Diagram.ext vertices edges)

private theorem toWordHEq {K : Marking C} {k : Nat} {sign : Fin k → Direction} {P Q P' Q' : C.Obj}
    (left : P = P') (right : Q = Q') {first : Diagram K sign P Q} {next : Diagram K sign P' Q'}
    (equal : HEq first next) : HEq (FixedShapes.toWord first) (FixedShapes.toWord next) := by
  cases left
  cases right
  cases eq_of_heq equal
  rfl

private theorem transposed_map {n k : Nat} {sign : Fin k → Direction}
    (point : Nerve.Simplex (FixedShapes.category M sign A B) n) :
    HEq (FixedShapes.transpose (Nerve.map (fixedMap M N F keeps A B sign) point))
      (FixedShapes.mapDiagram (Column.marking N n) (Column.mapFunctor N F keeps n)
        (fun _ marked => Column.map_marked N F keeps marked) (FixedShapes.transpose point)) := by
  refine diagramHEq (Column.map_constant N F keeps n A).symm (Column.map_constant N F keeps n B).symm rfl ?_
  intro i
  apply FixedShapes.columns_edge_heq rfl rfl
  intro r
  refine heq_of_eq ((FixedShapes.transpose_edge_row (Nerve.map (fixedMap M N F keeps A B sign) point) i r).trans ?_)
  exact ((rowMap M N F keeps ((FixedShapes.transpose point).edge i) r).trans
    (congrArg (Edge.map M N F keeps) (FixedShapes.transpose_edge_row point i r))).symm

private theorem mapped_nerveWord {n k : Nat} {sign : Fin k → Direction}
    (point : Nerve.Simplex (FixedShapes.category M sign A B) n) :
    mappedWord M N F keeps A B (FixedShapes.nerveWord point) =
      FixedShapes.nerveWord (Nerve.map (fixedMap M N F keeps A B sign) point) := by
  apply eq_of_heq
  exact (mappedWord_heq M N F keeps A B (FixedShapes.nerveWord point)).trans
    ((heq_of_eq (FixedShapes.toWord_map (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ marked => Column.map_marked N F keeps marked) (FixedShapes.transpose point))).trans
      (toWordHEq (Column.map_constant N F keeps n A).symm (Column.map_constant N F keeps n B).symm
        (transposed_map M N F keeps A B point)).symm)

private theorem rawSignMap {P Q : C.Obj} (word : Word M P Q) :
    wordSigns (word.map N F keeps) = wordSigns word := by
  induction word with
  | nil => rfl
  | cons direction arrow tail ih => exact congrArg (List.cons direction) ih

private theorem signsHEq {K : Marking C} {P Q P' Q' : C.Obj} (left : P = P') (right : Q = Q')
    {first : Word K P Q} {next : Word K P' Q'} (equal : HEq first next) : wordSigns first = wordSigns next := by
  cases left
  cases right
  exact congrArg wordSigns (eq_of_heq equal)

private theorem mapped_signs {n : Nat} (word : Raw M A B n) :
    wordSigns (mappedWord M N F keeps A B word) = wordSigns word :=
  (signsHEq (Column.map_constant N F keeps n A).symm (Column.map_constant N F keeps n B).symm
    (mappedWord_heq M N F keeps A B word)).trans
    (rawSignMap (Column.marking M n) (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ marked => Column.map_marked N F keeps marked) word)

/-- The map on original signed charts applies `Word.map` before any reduction. -/
def chartMap (signs : List Direction) : Simplicial.Map (chart M A B signs) (chart N (F.obj A) (F.obj B) signs) where
  apply word := ⟨mappedWord M N F keeps A B word.val, (mapped_signs M N F keeps A B word.val).trans word.property⟩
  natural shape word := Subtype.ext (mappedWord_natural M N F keeps A B shape word.val)

/-- The nerve of the actual fixed-shape functor compares to literal word mapping. -/
theorem numbered_natural {k : Nat} (sign : Fin k → Direction) :
    (Simplicial.nerveMap (fixedMap M N F keeps A B sign)).thenMap (numbered N (F.obj A) (F.obj B) sign) =
      (numbered M A B sign).thenMap (chartMap M N F keeps A B (List.ofFn sign)) :=
  Simplicial.Map.ext fun point => Subtype.ext (mapped_nerveWord M N F keeps A B point).symm

private theorem paddingHEq {K : Marking C} {P Q P' Q' : C.Obj} (left : P = P') (right : Q = Q')
    {layout : Layout} {small whole : Word K P Q} {next retagged : Word K P' Q'}
    (smallEq : HEq small next) (wholeEq : HEq whole retagged) (padding : Padding layout small whole) :
    Padding layout next retagged := by
  cases left
  cases right
  exact (eq_of_heq smallEq) ▸ (eq_of_heq wholeEq) ▸ padding

private theorem mapped_padding {n : Nat} {layout : Layout} {small whole : Raw M A B n} (padding : Padding layout small whole) :
    Padding layout (mappedWord M N F keeps A B small) (mappedWord M N F keeps A B whole) :=
  paddingHEq (Column.map_constant N F keeps n A) (Column.map_constant N F keeps n B)
    (mappedWord_heq M N F keeps A B small).symm (mappedWord_heq M N F keeps A B whole).symm
    (padding.map (Column.marking N n) (Column.mapFunctor N F keeps n) (fun _ marked => Column.map_marked N F keeps marked))

private theorem keepsFace (layout : Layout) :
    Preserves (chartMap M N F keeps A B layout.signs) (face M A B layout) (face N (F.obj A) (F.obj B) layout) := by
  intro n point inside
  obtain ⟨small, reads⟩ := IdentitySubsets.fits_iff.mp inside
  exact IdentitySubsets.fits_iff.mpr ⟨_, mapped_padding M N F keeps A B reads⟩

def faceMap (layout : Layout) :
    Simplicial.Map (face M A B layout).domain (face N (F.obj A) (F.obj B) layout).domain :=
  restrictMap (chartMap M N F keeps A B layout.signs) (keepsFace M N F keeps A B layout)

/-- Actual identity insertion commutes strictly with `Word.map`, so this square
    identifies the face map with the retained-sign comparison. -/
theorem padding_natural (layout : Layout) :
    (chartMap M N F keeps A B layout.retained).thenMap (insertIntoFace N (F.obj A) (F.obj B) layout) =
      (insertIntoFace M A B layout).thenMap (faceMap M N F keeps A B layout) := by
  apply Simplicial.Map.ext
  intro n point
  apply Subtype.ext
  apply Subtype.ext
  exact (IdentitySubsets.insertion_reads N (F.obj A) (F.obj B) layout
    ((chartMap M N F keeps A B layout.retained).apply point)).unique_whole
      (mapped_padding M N F keeps A B (IdentitySubsets.insertion_reads M A B layout point))

/-- Read a face via its strict inverse, map the retained word, then insert
    the same original identities. This is exactly the actual face map. -/
theorem faceMap_conjugate (layout : Layout) :
    faceMap M N F keeps A B layout = (faceInverse M A B layout).inv.thenMap
      ((chartMap M N F keeps A B layout.retained).thenMap (insertIntoFace N (F.obj A) (F.obj B) layout)) := by
  let inverse := faceInverse M A B layout
  exact (congrArg (fun g => g.thenMap (faceMap M N F keeps A B layout)) inverse.inv_forward).symm.trans
    (congrArg inverse.inv.thenMap (padding_natural M N F keeps A B layout).symm)

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

private def invertLower {U V W Z : Simplicial.{u}} {first : Simplicial.Map U V} {left : Simplicial.Map U W}
    {right : Simplicial.Map V Z} {last : Simplicial.Map W Z} (square : first.thenMap right = left.thenMap last)
    (before : Inverse (E := Simplicial.category) left) (after : Inverse (E := Simplicial.category) right)
    (inverted : Inverse (eval.functor.map first)) : Inverse (eval.functor.map last) :=
  GuardedCarrierReflection.InvertibleSquare.bottom ((eval.functor.map_comp _ _).symm.trans ((congrArg eval.functor.map square).trans (eval.functor.map_comp _ _)))
    (mapInverse eval.functor before) (mapInverse eval.functor after) inverted

/-- The fixed signed chart comparison is inverted when its actual numbered
    ladder comparison is inverted. -/
def chartInverseOfFixed
    (fixed : ∀ {k : Nat} (sign : Fin k → Direction), Inverse (eval.functor.map (Simplicial.nerveMap (fixedMap M N F keeps A B sign))))
    (signs : List Direction) : Inverse (eval.functor.map (chartMap M N F keeps A B signs)) := by
  let number : Fin signs.length → Direction := fun i => signs[i]
  have equation : List.ofFn number = signs := List.ofFn_getElem
  exact equation ▸ invertLower eval (numbered_natural M N F keeps A B number)
    (numberedInverse M A B number) (numberedInverse N (F.obj A) (F.obj B) number) (fixed number)

/-- The actual face comparison is conjugate by insertion to the original
    chart comparison for the retained, possibly nonalternating, signs. -/
def faceInverseOfRetained (layout : Layout)
    (retained : Inverse (eval.functor.map (chartMap M N F keeps A B layout.retained))) :
    Inverse (eval.functor.map (faceMap M N F keeps A B layout)) :=
  invertLower eval (padding_natural M N F keeps A B layout)
    (faceInverse M A B layout) (faceInverse N (F.obj A) (F.obj B) layout) retained

open LengthFiltration (AlternatingIndex alternatingCharts alternatingChartWords alternatingChartWordsInverse chartFamily cellsMap)
open IdentitySubsets (positionalFace positionalMap fits_positions positionLayout_signs)

private abbrev ChartIndex (k : Nat) := ULift.{u} (AlternatingIndex (k+1))

private def nameCell (M : Marking C) (A B : C.Obj) (k : Nat) :
    Simplicial.Map (LengthFiltration.alternatingChart M A B (k+1)).domain (chartFamily M A B k).cells :=
  ⟨fun word => ⟨PUnit.unit, word⟩, fun _ _ => rfl⟩

private def readCell (M : Marking C) (A B : C.Obj) (k : Nat) :
    Simplicial.Map (chartFamily M A B k).cells (LengthFiltration.alternatingChart M A B (k+1)).domain :=
  ⟨fun word => word.2, fun _ _ => rfl⟩

private def nameCellInverse (M : Marking C) (A B : C.Obj) (k : Nat) :
    Inverse (E := Simplicial.category) (nameCell M A B k) :=
  ⟨readCell M A B k, rfl, Simplicial.Map.ext fun ⟨index, _⟩ => by cases index; rfl⟩

private def assembleCells (M : Marking C) (A B : C.Obj) (k : Nat) :
    Simplicial.Map (alternatingCharts M A B (k+1)) (chartFamily M A B k).cells :=
  (alternatingChartWords M A B (k+1)).thenMap (nameCell M A B k)

private def assembleCellsInverse (M : Marking C) (A B : C.Obj) (k : Nat) :
    Inverse (E := Simplicial.category) (assembleCells M A B k) :=
  composeInverse (alternatingChartWordsInverse M A B (k+1)) (nameCellInverse M A B k)

private def fixedCellsMap (k : Nat) :
    Simplicial.Map (alternatingCharts M A B (k+1)) (alternatingCharts N (F.obj A) (F.obj B) (k+1)) :=
  Simplicial.sumMap (I := ChartIndex.{u} k) (fun sign => Simplicial.nerveMap (fixedMap M N F keeps A B sign.down.val))

theorem cells_assembly_natural (k : Nat) :
    (fixedCellsMap M N F keeps A B k).thenMap (assembleCells N (F.obj A) (F.obj B) k) =
      (assembleCells M A B k).thenMap (cellsMap M N F keeps A B k) :=
  Simplicial.Map.ext fun point => congrArg (Sigma.mk PUnit.unit)
    (Subtype.ext (Subtype.ext (mapped_nerveWord M N F keeps A B point.2).symm))

private def branchLayout {k : Nat} (positions : List (Fin (k+1))) (index : ChartIndex.{u} k) : Layout :=
  positionLayout positions (List.ofFn index.down.val)

/-- Split the actual simultaneous padded face by the original alternating
    signs; the retained signs in a branch need not alternate. -/
def signedFaces (M : Marking C) (A B : C.Obj) (k : Nat) (positions : List (Fin (k+1))) : Simplicial.{u} :=
  Simplicial.sum (fun i : ChartIndex.{u} k => (face M A B (branchLayout positions i)).domain)

private theorem branchSigns {k n : Nat} {positions : List (Fin (k+1))}
    (point : (signedFaces M A B k positions).grade n) : wordSigns point.2.val.val = List.ofFn point.1.down.val :=
  point.2.val.property.trans (positionLayout_signs positions _)

private theorem branchLength {k n : Nat} {positions : List (Fin (k+1))}
    (point : (signedFaces M A B k positions).grade n) : point.2.val.val.length = k+1 :=
  (FixedShapes.wordSigns_length _).symm.trans ((congrArg List.length (branchSigns M A B point)).trans List.length_ofFn)

private theorem branchAlternates {k n : Nat} {positions : List (Fin (k+1))}
    (point : (signedFaces M A B k positions).grade n) : point.2.val.val.Alternating :=
  (LengthFiltration.alternatingSigns_read _).mp ((branchSigns M A B point).symm ▸ point.1.down.property)

private def branchCell {k n : Nat} {positions : List (Fin (k+1))}
    (point : (signedFaces M A B k positions).grade n) : (chartFamily M A B k).cells.grade n :=
  ⟨PUnit.unit, ⟨⟨point.2.val.val, branchLength M A B point⟩, branchAlternates M A B point⟩⟩

private theorem branchFits {k n : Nat} {positions : List (Fin (k+1))} (point : (signedFaces M A B k positions).grade n) :
    (positionalFace M A B k positions).holds (branchCell M A B point) := by
  apply (fits_positions positions point.2.val.val (branchLength M A B point)).mp
  exact (congrArg (fun signs => IdentitySubsets.Fits (positionLayout positions signs) point.2.val.val)
    (branchSigns M A B point)).mpr point.2.property

/-- Assemble fixed signed faces into the exact positional face of the entire chart. -/
def assembleFaces (M : Marking C) (A B : C.Obj) (k : Nat) (positions : List (Fin (k+1))) :
    Simplicial.Map (signedFaces M A B k positions) (positionalFace M A B k positions).domain :=
  ⟨fun point => ⟨branchCell M A B point, branchFits M A B point⟩, fun _ _ => rfl⟩

private def degreeInverse {U V : Simplicial.{u}} (f : Simplicial.Map U V)
    (monic : ∀ n, Function.Injective (f.apply (n := n))) (onto : ∀ n, Function.Surjective (f.apply (n := n))) :
    Inverse (E := Simplicial.category) f := by
  let pick {n} (x : V.grade n) := Classical.choose (onto n x)
  have reads {n} (x : V.grade n) : f.apply (pick x) = x := Classical.choose_spec (onto n x)
  let back : Simplicial.Map V U :=
    ⟨pick, fun a x => monic _ ((reads _).trans ((f.natural a (pick x)).trans (congrArg _ (reads x))).symm)⟩
  exact ⟨back, Simplicial.Map.ext fun x => monic _ (reads (f.apply x)), Simplicial.Map.ext reads⟩

private theorem indexEq {k : Nat} {first next : ChartIndex.{u} k}
    (names : List.ofFn first.down.val = List.ofFn next.down.val) : first = next := by
  apply congrArg ULift.up
  apply Subtype.ext
  funext i
  have same := congrArg (fun signs : List Direction => signs[i.val]?) names
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt, dite_eq_left i.isLt] at same
  exact Option.some.inj same

/-- Recover the original sign label and the raw ladder from the exact
    positional face. This is a strict simplicial inverse in every degree. -/
def assembleFacesInverse (M : Marking C) (A B : C.Obj) (k : Nat) (positions : List (Fin (k+1))) :
    Inverse (E := Simplicial.category) (assembleFaces M A B k positions) := by
  apply degreeInverse
  · intro n first next same
    have words := congrArg (fun value : (positionalFace M A B k positions).domain.grade n => value.val.2.val.val) same
    have indices : first.1 = next.1 := indexEq ((branchSigns M A B first).symm.trans
      ((congrArg wordSigns words).trans (branchSigns M A B next)))
    rcases first with ⟨i, first⟩
    rcases next with ⟨j, next⟩
    cases indices
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext words))
  · intro n point
    let alternate := point.val.2
    let iso := alternatingChartWordsInverse M A B (k+1)
    let named := iso.inv.apply (n := n) alternate
    have reads : (alternatingChartWords M A B (k+1)).apply named = alternate :=
      congrArg (fun g : Simplicial.Map (LengthFiltration.alternatingChart M A B (k+1)).domain _ => g.apply alternate) iso.inv_forward
    let word := alternate.val.val
    have signRead : wordSigns word = List.ofFn named.1.down.val :=
      (congrArg (fun value => wordSigns value.val.val) reads).symm.trans (FixedShapes.nerveWord_signs named.2)
    let signed : (chart M A B (branchLayout positions named.1).signs).grade n :=
      ⟨word, signRead.trans (positionLayout_signs positions _).symm⟩
    have fits : IdentitySubsets.Fits (branchLayout positions named.1) word :=
      (congrArg (fun signs => IdentitySubsets.Fits (positionLayout positions signs) word) signRead).mp
        ((fits_positions positions word alternate.val.property).mpr point.property)
    refine ⟨⟨named.1, ⟨signed, fits⟩⟩, ?_⟩
    apply Subtype.ext
    have unit : (PUnit.unit : PUnit.{u+1}) = point.val.1 := Subsingleton.elim _ _
    exact Sigma.ext unit (heq_of_eq (Subtype.ext (Subtype.ext rfl)))

private def signedFaceMap (k : Nat) (positions : List (Fin (k+1))) :
    Simplicial.Map (signedFaces M A B k positions) (signedFaces N (F.obj A) (F.obj B) k positions) :=
  Simplicial.sumMap (I := ChartIndex.{u} k) (fun i => faceMap M N F keeps A B (branchLayout positions i))

theorem face_assembly_natural (k : Nat) (positions : List (Fin (k+1))) :
    (signedFaceMap M N F keeps A B k positions).thenMap (assembleFaces N (F.obj A) (F.obj B) k positions) =
      (assembleFaces M A B k positions).thenMap (positionalMap N F keeps A B k positions) := rfl

/-- Hypotheses on the actual original fixed-sign ladder categories, including
    the shapes obtained by deleting arbitrary positions. -/
abbrev FixedInverses :=
  ∀ {k : Nat} (sign : Fin k → Direction), Inverse (eval.functor.map (Simplicial.nerveMap (fixedMap M N F keeps A B sign)))

/-- The original alternating generating cells are inverted by checking the
    actual fixed-shape nerve maps. -/
def cellsInverseOfFixed (fixed : FixedInverses M N F keeps A B eval) (k : Nat) :
    Inverse (eval.functor.map (cellsMap M N F keeps A B k)) :=
  invertLower eval (cells_assembly_natural M N F keeps A B k)
    (assembleCellsInverse M A B k) (assembleCellsInverse N (F.obj A) (F.obj B) k)
    (eval.sums (fun i : ChartIndex.{u} k => Simplicial.nerveMap (fixedMap M N F keeps A B i.down.val)) (fun i => fixed i.down.val))

/-- Each actual positional-face comparison is inverted by the fixed-shape
    comparisons on its retained signs, with the exact signed components. -/
def positionalInverseOfFixed (fixed : FixedInverses M N F keeps A B eval) (k : Nat) (positions : List (Fin (k+1))) :
    Inverse (eval.functor.map (positionalMap N F keeps A B k positions)) :=
  invertLower eval (face_assembly_natural M N F keeps A B k positions)
    (assembleFacesInverse M A B k positions) (assembleFacesInverse N (F.obj A) (F.obj B) k positions)
    (eval.sums (fun i : ChartIndex.{u} k => faceMap M N F keeps A B (branchLayout positions i))
      (fun i => faceInverseOfRetained M N F keeps A B eval (branchLayout positions i)
        (chartInverseOfFixed M N F keeps A B eval fixed (branchLayout positions i).retained)))

private theorem zeroWordLength (M : Marking C) (A B : C.Obj) {n : Nat} (word : (chart M A B []).grade n) :
    word.val.length = 0 := (FixedShapes.wordSigns_length _).symm.trans (congrArg List.length word.property)

private theorem zeroWordReduced {K : Marking C} {P Q : C.Obj} (word : Word K P Q) (length : word.length = 0) : word.IsReduced := by
  cases word with
  | nil => exact Word.nil_reduced _
  | cons _ _ tail => exact (Nat.succ_ne_zero tail.length length).elim

private def zeroChart (M : Marking C) (A B : C.Obj) : Simplicial.Map (chart M A B []) (LengthFiltration.bounded M A B 0) where
  apply word := ⟨Word.reduce word.val, (zeroWordLength M A B word) ▸ Word.length_reduce_le word.val⟩
  natural a word := Subtype.ext (restrict_word M a word.val).symm

/-- The zero-stage word is already reduced. The empty-sign chart recovers
    exactly the literal zero stage without a separate reflection premise. -/
def zeroChartInverse (M : Marking C) (A B : C.Obj) : Inverse (E := Simplicial.category) (zeroChart M A B) := by
  apply degreeInverse
  · intro n first next same
    have read (word : (chart M A B []).grade n) : ((zeroChart M A B).apply word).val.val = word.val :=
      congrArg Subtype.val (Word.reduce_reduced ⟨word.val, zeroWordReduced word.val (zeroWordLength M A B word)⟩)
    exact Subtype.ext ((read first).symm.trans ((congrArg (fun value => value.val.val) same).trans (read next)))
  · intro n word
    have zero : word.val.val.length = 0 := Nat.le_antisymm word.property (Nat.zero_le _)
    have signs : wordSigns word.val.val = [] := List.length_eq_zero_iff.mp ((FixedShapes.wordSigns_length _).trans zero)
    exact ⟨⟨word.val.val, signs⟩, Subtype.ext (Word.reduce_reduced word.val)⟩

theorem zeroChart_natural :
    (chartMap M N F keeps A B []).thenMap (zeroChart N (F.obj A) (F.obj B)) =
      (zeroChart M A B).thenMap (LengthFiltration.boundedMap M N F keeps A B 0) :=
  Simplicial.Map.ext fun word => Subtype.ext (LengthFiltration.mapped_reduce M N F keeps A B word.val).symm

/-- Checking all original fixed-shape nerves includes the empty chart, so
    it suffices for the full realized reduced-hammock comparison. -/
def realizedInverseOfFixed (fixed : FixedInverses M N F keeps A B eval) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps A B)) :=
  IdentitySubsets.realizedInverseOfPaddedCharts N F keeps A B eval
    (invertLower eval (zeroChart_natural M N F keeps A B) (zeroChartInverse M A B) (zeroChartInverse N (F.obj A) (F.obj B))
      (chartInverseOfFixed M N F keeps A B eval fixed []))
    (cellsInverseOfFixed M N F keeps A B eval fixed)
    (fun k positions _ => positionalInverseOfFixed M N F keeps A B eval fixed k positions)

end
end SyntacticCwF.Hammock.FixedChartRealization
