import SyntacticCwFHammockCompressionCriticalPair

namespace SyntacticCwF.Hammock.CompressionPolygonOuterEdges

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open MovingSixColumns (marks node Position part)
open TripleCompressionPolygon (stages Stage reaches)
open CompressionPolygonSideReads (data keepsPhase col timed_slot before after idle1 idle2 across onward)
open CompressionPolygonFaces (side)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J)
  (covers : HypercoverSystem (D := C) V.weak) {A B D E : Functor J C}
private abbrev Selected := @(marks (J := J) V).weak
variable (a : Cocycle (Selected V) A B) (b : Cocycle (Selected V) B D) (c : Cocycle (Selected V) D E)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (keepsRow : ∀ (i : stages.{u}.Obj) (s : Position) {X Y}, (f : J.Hom X Y) → K.weak f →
    M.weak ((node V s ((data V covers a b c).obj i)).map f))
  (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

abbrev unstitchFirst : Nerve.Simplex stages.{u} 1 := side (a := .collapsed12) (b := .split) rfl
abbrev unstitchSecond : Nerve.Simplex stages.{u} 1 := side (a := .collapsed23) (b := .split) rfl

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)

private abbrev finishFirst := Nerve.restrict unstitchFirst time
private abbrev atFirst := col V covers a b c M K keep keepsRow input (finishFirst time)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem componentRead {I : Sort _} {T : I → Sort _} (f : (i : I) → T i) {i j : I} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

theorem constant_slot {i j : Stage} (h : reaches i j = true) (s : Position) (ref : Functor J C)
    (lower : ((part V (data V covers a b c) s).obj ⟨i⟩) = ref)
    (upper : ((part V (data V covers a b c) s).obj ⟨j⟩) = ref)
    (identity : ∀ p, HEq ((DiagramEvaluationTwoPhases.transition (part V (data V covers a b c) s) (side h)).component p)
      (C.id (ref.obj p))) :
    MovingDiagramEvaluation.diagram (part V (data V covers a b c) s) input.diagram (Nerve.restrict (side h) time) =
      Nerve.map ref input.diagram := by
  refine (timed_slot V covers a b c h s input.diagram time).trans ?_
  exact Nerve.transformationHomotopy_fixed (Nerve.identity J) ref
    (DiagramEvaluationTwoPhases.transition (part V (data V covers a b c) s) (side h)) lower upper identity input.diagram time

private def six {X P R Q S U Y : Column M n} (f : Edge (Column.marking M n) .backward X P) (g : Column.Hom P R)
    (h : Edge (Column.marking M n) .backward R Q) (i : Column.Hom Q S)
    (j : Edge (Column.marking M n) .backward S U) (k : Column.Hom U Y) : Word (Column.marking M n) X Y :=
  Word.cons (M := Column.marking M n) (X := X) (Y := P) (Z := Y) .backward f
    (Word.cons (M := Column.marking M n) (X := P) (Y := R) (Z := Y) .forward g
      (Word.cons (M := Column.marking M n) (X := R) (Y := Q) (Z := Y) .backward h
        (Word.cons (M := Column.marking M n) (X := Q) (Y := S) (Z := Y) .forward i
          (Word.cons (M := Column.marking M n) (X := S) (Y := U) (Z := Y) .backward j
            (Word.cons (M := Column.marking M n) (X := U) (Y := Y) (Z := Y) .forward k (Word.nil (M := Column.marking M n) Y))))))

private theorem six_eq {X P P' R R' Q Q' S S' U U' Y : Column M n}
    (f : Edge (Column.marking M n) .backward X P) (g : Column.Hom P R) (h : Edge (Column.marking M n) .backward R Q)
    (i : Column.Hom Q S) (j : Edge (Column.marking M n) .backward S U) (k : Column.Hom U Y)
    (f' : Edge (Column.marking M n) .backward X P') (g' : Column.Hom P' R') (h' : Edge (Column.marking M n) .backward R' Q')
    (i' : Column.Hom Q' S') (j' : Edge (Column.marking M n) .backward S' U') (k' : Column.Hom U' Y)
    (p : P = P') (r : R = R') (q : Q = Q') (s : S = S') (u : U = U')
    (fRead : HEq f.val f'.val) (gRead : HEq g g') (hRead : HEq h.val h'.val)
    (iRead : HEq i i') (jRead : HEq j.val j'.val) (kRead : HEq k k') : six M f g h i j k = six M f' g' h' i' j' k' := by
  cases p
  cases r
  cases q
  cases s
  cases u
  have first : f = f' := Subtype.ext (eq_of_heq fRead)
  have third : h = h' := Subtype.ext (eq_of_heq hRead)
  have fifth : j = j' := Subtype.ext (eq_of_heq jRead)
  cases first
  cases third
  cases fifth
  cases gRead
  cases iRead
  cases kRead
  rfl

private abbrev keepsD {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (D.map f) := keepsRow ⟨.split⟩ .secondSeam f h
private abbrev keepsC {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (c.apex.map f) := keepsRow ⟨.split⟩ .third f h

include keepsRow beforeMarked in
private theorem firstMarks : MovingBinaryCompression.Keeps V M K covers a b where
  firstApex := keepsRow ⟨.split⟩ .first
  nextApex := keepsRow ⟨.split⟩ .second
  joint := keepsRow ⟨.collapsed12⟩ .first
  middle := keepsRow ⟨.split⟩ .firstSeam
  leftEnd := beforeMarked
  rightEnd := keepsD V M K covers a b c keepsRow

private abbrev binaryMarks := firstMarks V M K covers a b c keepsRow beforeMarked

/-- The outer left edge of the polygon in its independent form:
    compress the original first pair, leaving the entire third
    moving roof untouched. -/
def firstThenLast : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  (MovingBinaryCompression.word V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time).append
    (MovingBinaryCompression.stationary V M K keep input c (keepsD V M K covers a b c keepsRow)
      (keepsC V M K covers a b c keepsRow) afterMarked)

private theorem first_column : atFirst V M K covers a b c keep keepsRow input time .first =
    MovingBinaryCompression.firstColumn V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .collapsed12) (j := .split) rfl .first input.diagram time)
private theorem first_seam : atFirst V M K covers a b c keep keepsRow input time .firstSeam =
    MovingBinaryCompression.middleColumn V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .collapsed12) (j := .split) rfl .firstSeam input.diagram time)
private theorem second_column : atFirst V M K covers a b c keep keepsRow input time .second =
    MovingBinaryCompression.tip V M K covers a b (binaryMarks V M K covers a b c keepsRow beforeMarked) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed12) (j := .split) rfl .second b.apex rfl rfl (fun _ => HEq.rfl))
private theorem second_seam : atFirst V M K covers a b c keep keepsRow input time .secondSeam =
    Column.mapColumn M D (keepsD V M K covers a b c keepsRow) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed12) (j := .split) rfl .secondSeam D rfl rfl (fun _ => HEq.rfl))
private theorem third_column : atFirst V M K covers a b c keep keepsRow input time .third =
    Column.mapColumn M c.apex (keepsC V M K covers a b c keepsRow) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed12) (j := .split) rfl .third c.apex rfl rfl (fun _ => HEq.rfl))

private theorem first_left : HEq (before V covers a b c M K keep keepsRow input beforeMarked (finishFirst time)).val
    (MovingBinaryCompression.left V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time) := by
  apply Column.hom_heq (first_column V M K covers a b c keep keepsRow beforeMarked input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).before.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.left_zero V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.left_one V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atOne).symm

private theorem first_center : HEq (across V covers a b c M K keep keepsRow input (finishFirst time))
    (MovingBinaryCompression.center V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time) := by
  apply Column.hom_heq (first_column V M K covers a b c keep keepsRow beforeMarked input time)
    (first_seam V M K covers a b c keep keepsRow beforeMarked input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).across.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.center_zero V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.center_one V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atOne).symm

private theorem first_back : HEq (idle1 V covers a b c M K keep keepsRow input (finishFirst time)).val
    (MovingBinaryCompression.back V M K covers a b keep (binaryMarks V M K covers a b c keepsRow beforeMarked) input time) := by
  apply Column.hom_heq (second_column V M K covers a b c keep keepsRow beforeMarked input time)
    (first_seam V M K covers a b c keep keepsRow beforeMarked input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).next.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.back_zero V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.back_one V M K covers a b keep
      (binaryMarks V M K covers a b c keepsRow beforeMarked) input time i atOne).symm

private theorem first_exit : HEq (onward V covers a b c M K keep keepsRow input (finishFirst time))
    (MovingBinaryCompression.exit V M K covers a b (binaryMarks V M K covers a b c keepsRow beforeMarked) input) := by
  apply Column.hom_heq (second_column V M K covers a b c keep keepsRow beforeMarked input time)
    (second_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).onward.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

private def stationaryLeft : Column.Hom (Column.mapColumn M c.apex (keepsC V M K covers a b c keepsRow) input)
    (Column.mapColumn M D (keepsD V M K covers a b c keepsRow) input) :=
  ⟨fun i => c.left.component (input.diagram.obj i), fun f => c.left.natural (input.diagram.map f)⟩
private def stationaryRight : Column.Hom (Column.mapColumn M c.apex (keepsC V M K covers a b c keepsRow) input)
    (Column.mapColumn M E afterMarked input) :=
  ⟨fun i => c.right.component (input.diagram.obj i), fun f => c.right.natural (input.diagram.map f)⟩

private theorem third_left : HEq (idle2 V covers a b c M K keep keepsRow input (finishFirst time)).val
    (stationaryLeft V M K covers a b c keepsRow input) := by
  apply Column.hom_heq (third_column V M K covers a b c keep keepsRow input time)
    (second_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).last.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

private theorem third_right : HEq (after V covers a b c M K keep keepsRow input afterMarked (finishFirst time))
    (stationaryRight V M K covers a b c keepsRow afterMarked input) := by
  apply Column.hom_heq (third_column V M K covers a b c keep keepsRow input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchFirst.obj j)).after.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

/-- The outer left polygon edge is precisely the independently
    compressed first pair followed by the stationary third roof,
    as an unreduced word of actual moving columns. -/
theorem first_word :
    MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (finishFirst time) =
    firstThenLast V M K covers a b c keep keepsRow beforeMarked afterMarked input time :=
  six_eq M _ _ _ _ _ _ _ _ _ _ _ _
    (first_column V M K covers a b c keep keepsRow beforeMarked input time)
    (first_seam V M K covers a b c keep keepsRow beforeMarked input time)
    (second_column V M K covers a b c keep keepsRow beforeMarked input time)
    (second_seam V M K covers a b c keep keepsRow input time) (third_column V M K covers a b c keep keepsRow input time)
    (first_left V M K covers a b c keep keepsRow beforeMarked input time)
    (first_center V M K covers a b c keep keepsRow beforeMarked input time)
    (first_back V M K covers a b c keep keepsRow beforeMarked input time)
    (first_exit V M K covers a b c keep keepsRow beforeMarked input time)
    (third_left V M K covers a b c keep keepsRow input time) (third_right V M K covers a b c keep keepsRow afterMarked input time)


private abbrev finishSecond := Nerve.restrict unstitchSecond time
private abbrev atSecond := col V covers a b c M K keep keepsRow input (finishSecond time)
private abbrev keepsB {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (B.map f) := keepsRow ⟨.split⟩ .firstSeam f h
private abbrev keepsApex {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (a.apex.map f) := keepsRow ⟨.split⟩ .first f h

include keepsRow afterMarked in
private theorem secondMarks : MovingBinaryCompression.Keeps V M K covers b c where
  firstApex := keepsRow ⟨.split⟩ .second
  nextApex := keepsRow ⟨.split⟩ .third
  joint := keepsRow ⟨.collapsed23⟩ .second
  middle := keepsRow ⟨.split⟩ .secondSeam
  leftEnd := keepsB V M K covers a b c keepsRow
  rightEnd := afterMarked

private abbrev secondBinaryMarks := secondMarks V M K covers a b c keepsRow afterMarked

/-- Independently compress the second and third roofs, leaving the
    entire first moving roof unchanged. -/
def firstThenSecond : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  (MovingBinaryCompression.stationary V M K keep input a beforeMarked (keepsApex V M K covers a b c keepsRow)
    (keepsB V M K covers a b c keepsRow)).append
      (MovingBinaryCompression.word V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time)

private theorem second_first_column : atSecond V M K covers a b c keep keepsRow input time .first =
    Column.mapColumn M a.apex (keepsApex V M K covers a b c keepsRow) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed23) (j := .split) rfl .first a.apex rfl rfl (fun _ => HEq.rfl))
private theorem second_first_seam : atSecond V M K covers a b c keep keepsRow input time .firstSeam =
    Column.mapColumn M B (keepsB V M K covers a b c keepsRow) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed23) (j := .split) rfl .firstSeam B rfl rfl (fun _ => HEq.rfl))
private theorem second_second_column : atSecond V M K covers a b c keep keepsRow input time .second =
    MovingBinaryCompression.firstColumn V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .collapsed23) (j := .split) rfl .second input.diagram time)
private theorem second_second_seam : atSecond V M K covers a b c keep keepsRow input time .secondSeam =
    MovingBinaryCompression.middleColumn V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time :=
  Column.ext (timed_slot V covers a b c (i := .collapsed23) (j := .split) rfl .secondSeam input.diagram time)
private theorem second_third_column : atSecond V M K covers a b c keep keepsRow input time .third =
    MovingBinaryCompression.tip V M K covers b c (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input :=
  Column.ext (constant_slot V K covers a b c input time (i := .collapsed23) (j := .split) rfl .third c.apex rfl rfl (fun _ => HEq.rfl))

private def firstFixedLeft : Column.Hom (Column.mapColumn M a.apex (keepsApex V M K covers a b c keepsRow) input)
    (Column.mapColumn M A beforeMarked input) :=
  ⟨fun i => a.left.component (input.diagram.obj i), fun f => a.left.natural (input.diagram.map f)⟩
private def firstFixedRight : Column.Hom (Column.mapColumn M a.apex (keepsApex V M K covers a b c keepsRow) input)
    (Column.mapColumn M B (keepsB V M K covers a b c keepsRow) input) :=
  ⟨fun i => a.right.component (input.diagram.obj i), fun f => a.right.natural (input.diagram.map f)⟩

private theorem fixed_left_read : HEq (before V covers a b c M K keep keepsRow input beforeMarked (finishSecond time)).val
    (firstFixedLeft V M K covers a b c keepsRow beforeMarked input) := by
  apply Column.hom_heq (second_first_column V M K covers a b c keep keepsRow input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).before.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

private theorem fixed_right_read : HEq (across V covers a b c M K keep keepsRow input (finishSecond time))
    (firstFixedRight V M K covers a b c keepsRow input) := by
  apply Column.hom_heq (second_first_column V M K covers a b c keep keepsRow input time)
    (second_first_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).across.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

private theorem second_left : HEq (idle1 V covers a b c M K keep keepsRow input (finishSecond time)).val
    (MovingBinaryCompression.left V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time) := by
  apply Column.hom_heq (second_second_column V M K covers a b c keep keepsRow afterMarked input time)
    (second_first_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).next.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.left_zero V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.left_one V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atOne).symm

private theorem second_center : HEq (onward V covers a b c M K keep keepsRow input (finishSecond time))
    (MovingBinaryCompression.center V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time) := by
  apply Column.hom_heq (second_second_column V M K covers a b c keep keepsRow afterMarked input time)
    (second_second_seam V M K covers a b c keep keepsRow afterMarked input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).onward.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.center_zero V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.center_one V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atOne).symm

private theorem second_back : HEq (idle2 V covers a b c M K keep keepsRow input (finishSecond time)).val
    (MovingBinaryCompression.back V M K covers b c keep (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time) := by
  apply Column.hom_heq (second_third_column V M K covers a b c keep keepsRow afterMarked input time)
    (second_second_seam V M K covers a b c keep keepsRow afterMarked input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).last.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (MovingBinaryCompression.back_zero V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atZero).symm
  · exact (read 1 atOne).trans (MovingBinaryCompression.back_one V M K covers b c keep
      (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input time i atOne).symm

private theorem second_exit : HEq (after V covers a b c M K keep keepsRow input afterMarked (finishSecond time))
    (MovingBinaryCompression.exit V M K covers b c (secondBinaryMarks V M K covers a b c keepsRow afterMarked) input) := by
  apply Column.hom_heq (second_third_column V M K covers a b c keep keepsRow afterMarked input time) rfl
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (unstitchSecond.obj j)).after.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact read 0 atZero
  · exact read 1 atOne

/-- The outer right polygon edge is the unchanged first moving roof
    followed by the independent second binary compression. The
    equality is one of raw moving words. -/
theorem second_word :
    MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (finishSecond time) =
    firstThenSecond V M K covers a b c keep keepsRow beforeMarked afterMarked input time :=
  six_eq M _ _ _ _ _ _ _ _ _ _ _ _
    (second_first_column V M K covers a b c keep keepsRow input time)
    (second_first_seam V M K covers a b c keep keepsRow input time)
    (second_second_column V M K covers a b c keep keepsRow afterMarked input time)
    (second_second_seam V M K covers a b c keep keepsRow afterMarked input time)
    (second_third_column V M K covers a b c keep keepsRow afterMarked input time)
    (fixed_left_read V M K covers a b c keep keepsRow beforeMarked input time)
    (fixed_right_read V M K covers a b c keep keepsRow input time)
    (second_left V M K covers a b c keep keepsRow afterMarked input time)
    (second_center V M K covers a b c keep keepsRow afterMarked input time)
    (second_back V M K covers a b c keep keepsRow afterMarked input time)
    (second_exit V M K covers a b c keep keepsRow afterMarked input time)

end
end SyntacticCwF.Hammock.CompressionPolygonOuterEdges
