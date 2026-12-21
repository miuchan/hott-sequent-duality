import SyntacticCwFHammockCompressionPolygonOuterEdges
import SyntacticCwFHammockMovingRoofTripod

namespace SyntacticCwF.Hammock.CompressionPolygonRotation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose)
open MovingSixColumns (marks node Position)
open TripleCompressionPolygon (stages)
open CompressionPolygonSideReads (data keepsPhase col rotateSide timed_slot before after idle1 idle2 across onward joined_read)
open CompressionPolygonOuterEdges (constant_slot)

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

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)
private abbrev turn := Nerve.restrict rotateSide time
private abbrev atRotation := col V covers a b c M K keep keepsRow input (turn time)
private abbrev sys := DiagramHypercovers.system (J := J) V.weak covers
private abbrev joint := pair (sys V covers) b c

private theorem first_seam : atRotation V M K covers a b c keep keepsRow input time .firstSeam =
    atRotation V M K covers a b c keep keepsRow input time .second :=
  Column.ext ((constant_slot V K covers a b c input time (i := .fullLeft) (j := .fullRight) rfl .firstSeam
    (joint V covers b c).apex rfl rfl (fun _ => HEq.rfl)).trans
    (constant_slot V K covers a b c input time (i := .fullLeft) (j := .fullRight) rfl .second
      (joint V covers b c).apex rfl rfl (fun _ => HEq.rfl)).symm)
private theorem second_seam : atRotation V M K covers a b c keep keepsRow input time .secondSeam =
    atRotation V M K covers a b c keep keepsRow input time .third :=
  Column.ext ((constant_slot V K covers a b c input time (i := .fullLeft) (j := .fullRight) rfl .secondSeam c.apex rfl rfl
    (fun _ => HEq.rfl)).trans
    (constant_slot V K covers a b c input time (i := .fullLeft) (j := .fullRight) rfl .third c.apex rfl rfl
      (fun _ => HEq.rfl)).symm)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem componentRead {I : Sort _} {T : I → Sort _} (f : (i : I) → T i) {i j : I} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

private theorem first_identity : HEq (idle1 V covers a b c M K keep keepsRow input (turn time)).val
    (Column.identity (atRotation V M K covers a b c keep keepsRow input time .second)) := by
  apply Column.hom_heq rfl (first_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :
      HEq (((data V covers a b c).obj (rotateSide.obj (time.value i))).next.component (input.diagram.obj i))
        (((data V covers a b c).obj (rotateSide.obj j)).next.component (input.diagram.obj i)) :=
    componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).next.component (input.diagram.obj i)) same
  have fixed (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => C.id (((data V covers a b c).obj (rotateSide.obj j)).second.obj (input.diagram.obj i))) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (fixed 0 atZero).symm
  · exact (read 1 atOne).trans (fixed 1 atOne).symm

private theorem second_identity : HEq (idle2 V covers a b c M K keep keepsRow input (turn time)).val
    (Column.identity (atRotation V M K covers a b c keep keepsRow input time .third)) := by
  apply Column.hom_heq rfl (second_seam V M K covers a b c keep keepsRow input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).last.component (input.diagram.obj i)) same
  have fixed (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun j => C.id (((data V covers a b c).obj (rotateSide.obj j)).third.obj (input.diagram.obj i))) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans (fixed 0 atZero).symm
  · exact (read 1 atOne).trans (fixed 1 atOne).symm

def join {P Q R S : Column M n} (f : Column.Hom P Q) (g : Column.Hom R S) (same : Q = R) : Column.Hom P S :=
  Column.thenDo f (same.symm ▸ g)

/-- Return along the original three projections after erasing the
    two literal backward identity columns at the rotation side. -/
def exit := join M
  (join M (across V covers a b c M K keep keepsRow input (turn time))
    (onward V covers a b c M K keep keepsRow input (turn time)) (first_seam V M K covers a b c keep keepsRow input time))
  (after V covers a b c M K keep keepsRow input afterMarked (turn time))
  (second_seam V M K covers a b c keep keepsRow input time)

/-- The rotation side with its two idle seams removed. -/
def word : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  .cons .backward (before V covers a b c M K keep keepsRow input beforeMarked (turn time))
    (.cons .forward (exit V M K covers a b c keep keepsRow afterMarked input time)
      (Word.nil (M := Column.marking M n) (Column.mapColumn M E afterMarked input)))

theorem erase_steps {X P B Q D E Y : Column M n}
    (cap : Edge (Column.marking M n) .backward X P) (first : Column.Hom P B)
    (middle : Edge (Column.marking M n) .backward B Q) (next : Column.Hom Q D)
    (last : Edge (Column.marking M n) .backward D E) (ret : Column.Hom E Y)
    (sameB : B = Q) (sameD : D = E)
    (idB : HEq middle.val (Column.identity Q)) (idD : HEq last.val (Column.identity E)) :
    Word.Steps (.cons .backward cap (.cons .forward first (.cons .backward middle
      (.cons .forward next (.cons .backward last (.cons .forward ret (Word.nil (M := Column.marking M n) Y)))))))
      (.cons .backward cap (.cons .forward (join M (join M first next sameB) ret sameD) (Word.nil (M := Column.marking M n) Y))) := by
  let tail := Word.cons (M := Column.marking M n) .backward last (.cons .forward ret (Word.nil (M := Column.marking M n) Y))
  let head := Word.cons (M := Column.marking M n) .backward cap (Word.nil (M := Column.marking M n) P)
  exact ((IdentitySeamReduction.steps (Column.marking M n) first middle next sameB idB).append_right tail |>.append_left head).trans
    ((IdentitySeamReduction.steps (Column.marking M n) (join M first next sameB) last ret sameD idD).append_left head)

/-- The rotation side literally reduces by deleting both idle seams
    and composing the three forward legs, on every mixed simplex. -/
theorem reduces : Word.reduce
    (MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (turn time)) =
    Word.reduce (word V M K covers a b c keep keepsRow beforeMarked afterMarked input time) :=
  Word.reduce_eq_of_steps (erase_steps M (before V covers a b c M K keep keepsRow input beforeMarked (turn time))
    (across V covers a b c M K keep keepsRow input (turn time)) (idle1 V covers a b c M K keep keepsRow input (turn time))
    (onward V covers a b c M K keep keepsRow input (turn time)) (idle2 V covers a b c M K keep keepsRow input (turn time))
    (after V covers a b c M K keep keepsRow input afterMarked (turn time)) (first_seam V M K covers a b c keep keepsRow input time)
    (second_seam V M K covers a b c keep keepsRow input time) (first_identity V M K covers a b c keep keepsRow input time)
    (second_identity V M K covers a b c keep keepsRow input time))


private abbrev lowerFamily := MovingRoofTripod.left V covers a b c
private abbrev upperFamily := MovingRoofTripod.right V covers a b c
private abbrev associator := (MovingRoofTripod.comparison V covers a b c).move

private theorem raw_left_return :
    (DiagramHypercovers.category J).thenDo
      ((DiagramHypercovers.category J).thenDo ((data V covers a b c).obj (rotateSide.obj 0)).across (joint V covers b c).right) c.right
    = (compose (sys V covers) (compose (sys V covers) a b) c).right := by
  exact congrArg (fun f => (DiagramHypercovers.category J).thenDo f c.right)
    (TripleCompressionPolygon.fullLeft_forward (marks (J := J) V) (sys V covers) a b c)

private theorem raw_right_return :
    (DiagramHypercovers.category J).thenDo
      ((DiagramHypercovers.category J).thenDo ((data V covers a b c).obj (rotateSide.obj 1)).across (joint V covers b c).right) c.right
    = (compose (sys V covers) a (compose (sys V covers) b c)).right :=
  (DiagramHypercovers.category J).assoc _ _ _

private theorem exit_zero (i : Fin (n+1)) (side : time.value i = 0) :
    HEq ((exit V M K covers a b c keep keepsRow afterMarked input time).component i)
      ((lowerFamily V covers a b c).exit.component (input.diagram.obj i)) := by
  let p := (data V covers a b c).obj (rotateSide.obj 0)
  let readNode := fun (s : Position) => congrArg (fun j => (node V s ((data V covers a b c).obj (rotateSide.obj j))).obj
    (input.diagram.obj i)) side
  let f := across V covers a b c M K keep keepsRow input (turn time)
  let g := onward V covers a b c M K keep keepsRow input (turn time)
  let h := after V covers a b c M K keep keepsRow input afterMarked (turn time)
  have first := joined_read M f g (first_seam V M K covers a b c keep keepsRow input time) i
    (readNode .first) (readNode .firstSeam) (readNode .secondSeam) (p.across.component (input.diagram.obj i))
    (p.onward.component (input.diagram.obj i))
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).across.component (input.diagram.obj i)) side)
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).onward.component (input.diagram.obj i)) side)
  exact (joined_read M (join M f g (first_seam V M K covers a b c keep keepsRow input time)) h
    (second_seam V M K covers a b c keep keepsRow input time) i (readNode .first) (readNode .secondSeam) rfl
    _ (p.after.component (input.diagram.obj i)) first
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).after.component (input.diagram.obj i)) side)).trans
    (heq_of_eq (congrArg (fun f => f.component (input.diagram.obj i)) (raw_left_return V covers a b c)))

private theorem exit_one (i : Fin (n+1)) (side : time.value i = 1) :
    HEq ((exit V M K covers a b c keep keepsRow afterMarked input time).component i)
      ((upperFamily V covers a b c).exit.component (input.diagram.obj i)) := by
  let p := (data V covers a b c).obj (rotateSide.obj 1)
  let readNode := fun (s : Position) => congrArg (fun j => (node V s ((data V covers a b c).obj (rotateSide.obj j))).obj
    (input.diagram.obj i)) side
  let f := across V covers a b c M K keep keepsRow input (turn time)
  let g := onward V covers a b c M K keep keepsRow input (turn time)
  let h := after V covers a b c M K keep keepsRow input afterMarked (turn time)
  have first := joined_read M f g (first_seam V M K covers a b c keep keepsRow input time) i
    (readNode .first) (readNode .firstSeam) (readNode .secondSeam) (p.across.component (input.diagram.obj i))
    (p.onward.component (input.diagram.obj i))
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).across.component (input.diagram.obj i)) side)
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).onward.component (input.diagram.obj i)) side)
  exact (joined_read M (join M f g (first_seam V M K covers a b c keep keepsRow input time)) h
    (second_seam V M K covers a b c keep keepsRow input time) i (readNode .first) (readNode .secondSeam) rfl
    _ (p.after.component (input.diagram.obj i)) first
    (componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).after.component (input.diagram.obj i)) side)).trans
    (heq_of_eq (congrArg (fun f => f.component (input.diagram.obj i)) (raw_right_return V covers a b c)))


private abbrev firstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((lowerFamily V covers a b c).apex.map f) := keepsRow ⟨.fullLeft⟩ .first f h
private abbrev nextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((upperFamily V covers a b c).apex.map f) := keepsRow ⟨.fullRight⟩ .first f h
include keep in
private theorem turnMark (i : J.Obj) : M.weak ((associator V covers a b c).component i) :=
  keep _ ((keepsPhase V covers a b c (rotateSide.map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1))).first i)

private abbrev timed := TimedColumns.column K M (lowerFamily V covers a b c).apex (upperFamily V covers a b c).apex
  (associator V covers a b c) (firstKeep V M K covers a b c keepsRow) (nextKeep V M K covers a b c keepsRow)
  (turnMark V M covers a b c keep) time input
private abbrev toUpper := TimedColumns.toLast K M (lowerFamily V covers a b c).apex (upperFamily V covers a b c).apex
  (associator V covers a b c) (firstKeep V M K covers a b c keepsRow) (nextKeep V M K covers a b c keepsRow)
  (turnMark V M covers a b c keep) time input

private theorem apex_eq : atRotation V M K covers a b c keep keepsRow input time .first = timed V M K covers a b c keep keepsRow input time :=
  Column.ext (timed_slot V covers a b c (i := .fullLeft) (j := .fullRight) rfl .first input.diagram time)

private theorem appendPoint {X X' Y Z : C.Obj} (same : X = X') {f : C.Hom X Y} {g : C.Hom X' Y}
    (maps : HEq f g) (tail : C.Hom Y Z) : HEq (C.thenDo f tail) (C.thenDo g tail) := by
  cases same
  cases maps
  rfl

private theorem followed_zero {T : Column M n} (f : Column.Hom (Column.mapColumn M (upperFamily V covers a b c).apex
    (nextKeep V M K covers a b c keepsRow) input) T) (i : Fin (n+1)) (side : time.value i = 0) :
    HEq ((Column.thenDo (toUpper V M K covers a b c keep keepsRow input time) f).component i)
      (C.thenDo ((associator V covers a b c).component (input.diagram.obj i)) (f.component i)) := by
  have source : (timed V M K covers a b c keep keepsRow input time).diagram.obj i =
      (lowerFamily V covers a b c).apex.obj (input.diagram.obj i) :=
    congrArg (fun k : Fin 2 => if (if k.val = 0 then false else true) then (upperFamily V covers a b c).apex.obj (input.diagram.obj i)
      else (lowerFamily V covers a b c).apex.obj (input.diagram.obj i)) side
  exact appendPoint (f := (toUpper V M K covers a b c keep keepsRow input time).component i)
    (g := (associator V covers a b c).component (input.diagram.obj i)) source
    (TimedColumns.toLast_zero K M (lowerFamily V covers a b c).apex (upperFamily V covers a b c).apex
      (associator V covers a b c) (firstKeep V M K covers a b c keepsRow) (nextKeep V M K covers a b c keepsRow)
      (turnMark V M covers a b c keep) time input i side) (f.component i)

private theorem followed_one {T : Column M n} (f : Column.Hom (Column.mapColumn M (upperFamily V covers a b c).apex
    (nextKeep V M K covers a b c keepsRow) input) T) (i : Fin (n+1)) (side : time.value i = 1) :
    HEq ((Column.thenDo (toUpper V M K covers a b c keep keepsRow input time) f).component i) (f.component i) := by
  have source : (timed V M K covers a b c keep keepsRow input time).diagram.obj i =
      (upperFamily V covers a b c).apex.obj (input.diagram.obj i) :=
    congrArg (fun k : Fin 2 => if (if k.val = 0 then false else true) then (upperFamily V covers a b c).apex.obj (input.diagram.obj i)
      else (lowerFamily V covers a b c).apex.obj (input.diagram.obj i)) side
  have reads := appendPoint (f := (toUpper V M K covers a b c keep keepsRow input time).component i)
    (g := C.id ((upperFamily V covers a b c).apex.obj (input.diagram.obj i))) source
    (TimedColumns.toLast_one K M (lowerFamily V covers a b c).apex (upperFamily V covers a b c).apex
      (associator V covers a b c) (firstKeep V M K covers a b c keepsRow) (nextKeep V M K covers a b c keepsRow)
      (turnMark V M covers a b c keep) time input i side) (f.component i)
  exact reads.trans (heq_of_eq (C.id_then _))

private def upperCover : Column.Hom (Column.mapColumn M (upperFamily V covers a b c).apex
    (nextKeep V M K covers a b c keepsRow) input) (Column.mapColumn M A beforeMarked input) :=
  ⟨fun i => (upperFamily V covers a b c).cover.component (input.diagram.obj i),
    fun f => (upperFamily V covers a b c).cover.natural (input.diagram.map f)⟩

private def upperReturn : Column.Hom (Column.mapColumn M (upperFamily V covers a b c).apex
    (nextKeep V M K covers a b c keepsRow) input) (Column.mapColumn M E afterMarked input) :=
  ⟨fun i => (upperFamily V covers a b c).exit.component (input.diagram.obj i),
    fun f => (upperFamily V covers a b c).exit.natural (input.diagram.map f)⟩

private theorem cover_agrees : HEq (before V covers a b c M K keep keepsRow input beforeMarked (turn time)).val
    (Column.thenDo (toUpper V M K covers a b c keep keepsRow input time)
      (upperCover V M K covers a b c keepsRow beforeMarked input)) := by
  apply Column.hom_heq (apex_eq V M K covers a b c keep keepsRow input time) rfl
  intro i
  have row (j : Fin 2) (h : time.value i = j) :=
    componentRead (fun j => ((data V covers a b c).obj (rotateSide.obj j)).before.component (input.diagram.obj i)) h
  rcases two (time.value i) with zero | one
  · exact (row 0 zero).trans
      ((followed_zero V M K covers a b c keep keepsRow input time
        (upperCover V M K covers a b c keepsRow beforeMarked input) i zero).trans
        (heq_of_eq ((MovingRoofTripod.comparison V covers a b c).cover (input.diagram.obj i)))).symm
  · exact (row 1 one).trans
      (followed_one V M K covers a b c keep keepsRow input time (upperCover V M K covers a b c keepsRow beforeMarked input) i one).symm

private theorem exit_agrees : HEq (exit V M K covers a b c keep keepsRow afterMarked input time)
    (Column.thenDo (toUpper V M K covers a b c keep keepsRow input time)
      (upperReturn V M K covers a b c keepsRow afterMarked input)) := by
  apply Column.hom_heq (apex_eq V M K covers a b c keep keepsRow input time) rfl
  intro i
  rcases two (time.value i) with zero | one
  · exact (exit_zero V M K covers a b c keep keepsRow afterMarked input time i zero).trans
      ((followed_zero V M K covers a b c keep keepsRow input time
        (upperReturn V M K covers a b c keepsRow afterMarked input) i zero).trans
        (heq_of_eq ((MovingRoofTripod.comparison V covers a b c).exit (input.diagram.obj i)))).symm
  · exact (exit_one V M K covers a b c keep keepsRow afterMarked input time i one).trans
      (followed_one V M K covers a b c keep keepsRow input time (upperReturn V M K covers a b c keepsRow afterMarked input) i one).symm

private theorem roof_word_eq {X P P' Y : Column M n}
    (f : Edge (Column.marking M n) .backward X P) (g : Column.Hom P Y)
    (f' : Edge (Column.marking M n) .backward X P') (g' : Column.Hom P' Y)
    (same : P = P') (left : HEq f.val f'.val) (right : HEq g g') :
    Word.cons (M := Column.marking M n) .backward f (.cons .forward g (Word.nil (M := Column.marking M n) Y)) =
      Word.cons (M := Column.marking M n) .backward f' (.cons .forward g' (Word.nil (M := Column.marking M n) Y)) := by
  cases same
  have leftEq : f = f' := Subtype.ext (eq_of_heq left)
  cases leftEq
  cases right
  rfl

variable (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)

/-- Removing the rotation padding produces the exact original
    two-column timed roof associator, as an entire raw word. -/
theorem word_agrees : word V M K covers a b c keep keepsRow beforeMarked afterMarked input time =
    MovingRoofComparisons.timedWord V A E K M keep cancel beforeMarked afterMarked
      (lowerFamily V covers a b c) (upperFamily V covers a b c) (MovingRoofTripod.comparison V covers a b c) input time :=
  roof_word_eq M _ _ _ _ (apex_eq V M K covers a b c keep keepsRow input time)
    (cover_agrees V M K covers a b c keep keepsRow beforeMarked input time)
    (exit_agrees V M K covers a b c keep keepsRow afterMarked input time)

/-- The original six-column rotation side and the already verified
    roof associator have the same reduced hammock throughout. -/
theorem reduced_agrees : Word.reduce
    (MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (turn time)) =
    Word.reduce (MovingRoofComparisons.timedWord V A E K M keep cancel beforeMarked afterMarked
      (lowerFamily V covers a b c) (upperFamily V covers a b c) (MovingRoofTripod.comparison V covers a b c) input time) :=
  (reduces V M K covers a b c keep keepsRow beforeMarked afterMarked input time).trans
    (congrArg Word.reduce (word_agrees V M K covers a b c keep keepsRow beforeMarked afterMarked input time cancel))

end
end SyntacticCwF.Hammock.CompressionPolygonRotation
