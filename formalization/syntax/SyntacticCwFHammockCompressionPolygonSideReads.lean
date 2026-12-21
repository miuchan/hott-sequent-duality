import SyntacticCwFHammockCompressionPolygonFaces
import SyntacticCwFHammockDiagramEvaluationTwoPhases
import SyntacticCwFHammockIdentitySeamReduction

namespace SyntacticCwF.Hammock.CompressionPolygonSideReads

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose pair)
open MovingSixColumns (marks part Position)
open TripleCompressionPolygon (Stage reaches stages polygon)
open CompressionPolygonFaces (side)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V : Marking C) (covers : HypercoverSystem (D := C) V.weak)
  {A B D E : Functor J C}
private abbrev Selected := @(marks (J := J) V).weak
variable (a : Cocycle (Selected V) A B) (b : Cocycle (Selected V) B D) (c : Cocycle (Selected V) D E)

abbrev data := polygon (marks (J := J) V) (DiagramHypercovers.system V.weak covers) a b c
abbrev leftSide : Nerve.Simplex stages.{u} 1 := side (a := .fullLeft) (b := .collapsed12) rfl
abbrev rightSide : Nerve.Simplex stages.{u} 1 := side (a := .fullRight) (b := .collapsed23) rfl
abbrev rotateSide : Nerve.Simplex stages.{u} 1 := side (a := .fullLeft) (b := .fullRight) rfl

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

/-- The two columns at the first padded seam are literally the same
    varying diagram over the whole left comparison edge. -/
theorem left_seam_diagram : leftSide.comp (part V (data V covers a b c) .firstSeam) =
    leftSide.comp (part V (data V covers a b c) .second) := by
  have vertex (i : Fin 2) : (leftSide.comp (part V (data V covers a b c) .firstSeam)).obj i =
      (leftSide.comp (part V (data V covers a b c) .second)).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise vertex
  intro i j f
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> first
  | rfl
  | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.down)

/-- The second padded seam stays the same varying diagram over the
    whole right comparison edge. -/
theorem right_seam_diagram : rightSide.comp (part V (data V covers a b c) .secondSeam) =
    rightSide.comp (part V (data V covers a b c) .third) := by
  have vertex (i : Fin 2) : (rightSide.comp (part V (data V covers a b c) .secondSeam)).obj i =
      (rightSide.comp (part V (data V covers a b c) .third)).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise vertex
  intro i j f
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> first
  | rfl
  | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.down)

/-- Each varying column on each side of the polygon is the original
    timed-column comparison, including all mixed-phase row arrows. -/
theorem timed_slot {i j : Stage} (h : reaches i j = true) (s : Position)
    {n : Nat} (input : Nerve.Simplex J n) (time : Nerve.OrdinalMap n 1) :
    MovingDiagramEvaluation.diagram (part V (data V covers a b c) s) input (Nerve.restrict (side h) time) =
      Nerve.homotopy (DiagramEvaluationTwoPhases.transition (part V (data V covers a b c) s) (side h)) input time :=
  DiagramEvaluationTwoPhases.reads (part V (data V covers a b c) s) (side h) input time

section Horizontal
variable (M : Marking C) (K : Marking J)
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (keepsRow : ∀ (i : stages.{u}.Obj) (s : Position) {X Y}, (f : J.Hom X Y) → K.weak f →
    M.weak ((MovingSixColumns.node V s ((data V covers a b c).obj i)).map f))

abbrev keepsPhase {i j : stages.{u}.Obj} (f : stages.{u}.Hom i j) := TripleCompressionPolygon.polygon_marked (marks (J := J) V)
  (DiagramHypercovers.system V.weak covers) a b c f

abbrev col {n : Nat} (input : Column K n) (phase : Nerve.Simplex stages.{u} n) (s : Position) :=
  MovingSixColumns.column V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow input phase s

private abbrev seamLeft {n : Nat} (input : Column K n) (phase : Nerve.Simplex stages.{u} n) :=
  MovingSixColumns.move V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow input phase
    .second .firstSeam (MovingSixColumns.next V (data V covers a b c))
private abbrev seamRight {n : Nat} (input : Column K n) (phase : Nerve.Simplex stages.{u} n) :=
  MovingSixColumns.move V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow input phase
    .third .secondSeam (MovingSixColumns.last V (data V covers a b c))

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)

private theorem left_columns_eq :
    col V covers a b c M K keep keepsRow input (Nerve.restrict leftSide time) .firstSeam =
      col V covers a b c M K keep keepsRow input (Nerve.restrict leftSide time) .second :=
  Column.ext ((timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .firstSeam input.diagram time).trans
    ((congrArg (fun F : Functor (Nerve.ordinal 1) (DiagramHypercovers.category (C := C) J) =>
      Nerve.homotopy (F.map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1)).toTransformation input.diagram time)
      (left_seam_diagram V covers a b c)).trans
      (timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .second input.diagram time).symm))

private theorem right_seam_diagram_at (i : Fin 2) :
    ((data V covers a b c).obj (rightSide.obj i)).secondSeam =
      ((data V covers a b c).obj (rightSide.obj i)).third :=
  congrArg (fun F => F.obj i) (right_seam_diagram V covers a b c)

private theorem right_columns_eq :
    col V covers a b c M K keep keepsRow input (Nerve.restrict rightSide time) .secondSeam =
      col V covers a b c M K keep keepsRow input (Nerve.restrict rightSide time) .third :=
  Column.ext ((timed_slot V covers a b c (i := .fullRight) (j := .collapsed23) rfl .secondSeam input.diagram time).trans
    ((congrArg (fun F : Functor (Nerve.ordinal 1) (DiagramHypercovers.category (C := C) J) =>
      Nerve.homotopy (F.map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1)).toTransformation input.diagram time)
      (right_seam_diagram V covers a b c)).trans
      (timed_slot V covers a b c (i := .fullRight) (j := .collapsed23) rfl .third input.diagram time).symm))

/-- The first backward padding slot is the identity column through
    the entire left edge, including when the time changes across an
    original vertical arrow. -/
theorem left_seam_identity : HEq
    (seamLeft V covers a b c M K keep keepsRow input (Nerve.restrict leftSide time))
    (Column.identity (col V covers a b c M K keep keepsRow input (Nerve.restrict leftSide time) .second)) := by
  apply Column.hom_heq rfl (left_columns_eq V covers a b c M K keep keepsRow input time)
  intro i
  rcases two (time.value i) with at0 | at1
  · change HEq (((data V covers a b c).obj (leftSide.obj (time.value i))).next.component (input.diagram.obj i))
      (C.id (((data V covers a b c).obj (leftSide.obj (time.value i))).second.obj (input.diagram.obj i)))
    rw [at0]
    rfl
  · change HEq (((data V covers a b c).obj (leftSide.obj (time.value i))).next.component (input.diagram.obj i))
      (C.id (((data V covers a b c).obj (leftSide.obj (time.value i))).second.obj (input.diagram.obj i)))
    rw [at1]
    rfl

/-- The second backward padding slot stays an actual identity column
    through the whole right edge. -/
theorem right_seam_identity : HEq
    (seamRight V covers a b c M K keep keepsRow input (Nerve.restrict rightSide time))
    (Column.identity (col V covers a b c M K keep keepsRow input (Nerve.restrict rightSide time) .third)) := by
  apply Column.hom_heq rfl (right_columns_eq V covers a b c M K keep keepsRow input time)
  intro i
  rcases two (time.value i) with at0 | at1
  · change HEq (((data V covers a b c).obj (rightSide.obj (time.value i))).last.component (input.diagram.obj i))
      (C.id (((data V covers a b c).obj (rightSide.obj (time.value i))).third.obj (input.diagram.obj i)))
    rw [at0]
    rfl
  · change HEq (((data V covers a b c).obj (rightSide.obj (time.value i))).last.component (input.diagram.obj i))
      (C.id (((data V covers a b c).obj (rightSide.obj (time.value i))).third.obj (input.diagram.obj i)))
    rw [at1]
    rfl


variable (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

private abbrev pathLeft := Nerve.restrict leftSide time
private abbrev pathRight := Nerve.restrict rightSide time

abbrev before (p : Nerve.Simplex stages.{u} n) :
    Edge (Column.marking M n) .backward (Column.mapColumn M A beforeMarked input)
      (col V covers a b c M K keep keepsRow input p .first) :=
  ⟨MovingSixColumns.entering V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow beforeMarked input p,
    fun i => keep _ (((data V covers a b c).obj (p.obj i)).beforeMarked (input.diagram.obj i))⟩

abbrev after (p : Nerve.Simplex stages.{u} n) :
    Column.Hom (col V covers a b c M K keep keepsRow input p .third) (Column.mapColumn M E afterMarked input) :=
  MovingSixColumns.leaving V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow afterMarked input p

abbrev across (p : Nerve.Simplex stages.{u} n) :=
  MovingSixColumns.move V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow input p
    .first .firstSeam (MovingSixColumns.across V (data V covers a b c))
abbrev onward (p : Nerve.Simplex stages.{u} n) :=
  MovingSixColumns.move V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow input p
    .second .secondSeam (MovingSixColumns.onward V (data V covers a b c))

abbrev idle1 (p : Nerve.Simplex stages.{u} n) : Edge (Column.marking M n) .backward
    (col V covers a b c M K keep keepsRow input p .firstSeam) (col V covers a b c M K keep keepsRow input p .second) :=
  ⟨seamLeft V covers a b c M K keep keepsRow input p,
    fun i => keep _ (((data V covers a b c).obj (p.obj i)).nextMarked (input.diagram.obj i))⟩
abbrev idle2 (p : Nerve.Simplex stages.{u} n) : Edge (Column.marking M n) .backward
    (col V covers a b c M K keep keepsRow input p .secondSeam) (col V covers a b c M K keep keepsRow input p .third) :=
  ⟨seamRight V covers a b c M K keep keepsRow input p,
    fun i => keep _ (((data V covers a b c).obj (p.obj i)).lastMarked (input.diagram.obj i))⟩

private def initial (p : Nerve.Simplex stages.{u} n) : Word (Column.marking M n)
    (Column.mapColumn M A beforeMarked input) (col V covers a b c M K keep keepsRow input p .first) :=
  .cons .backward (before V covers a b c M K keep keepsRow input beforeMarked p) (Word.nil (M := Column.marking M n) _)
private def terminal (p : Nerve.Simplex stages.{u} n) : Word (Column.marking M n)
    (col V covers a b c M K keep keepsRow input p .secondSeam) (Column.mapColumn M E afterMarked input) :=
  .cons .backward (idle2 V covers a b c M K keep keepsRow input p)
    (.cons .forward (after V covers a b c M K keep keepsRow input afterMarked p) (Word.nil (M := Column.marking M n) _))

/-- The actual four-column left comparison after removing the
    first idle seam, with the original projection triangle retained. -/
def leftCompressed : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  let p := pathLeft time
  (initial V covers a b c M K keep keepsRow input beforeMarked p).append
    ((IdentitySeamReduction.merged (Column.marking M n) (across V covers a b c M K keep keepsRow input p)
      (onward V covers a b c M K keep keepsRow input p) (left_columns_eq V covers a b c M K keep keepsRow input time)).append
        (terminal V covers a b c M K keep keepsRow input afterMarked p))

/-- The left side actually reduces to the four-column comparison in
    each mixed row, by an identity deletion and a forward fusion. -/
theorem left_reduces : Word.reduce
    (MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (pathLeft time)) =
      Word.reduce (leftCompressed V covers a b c M K keep keepsRow input time beforeMarked afterMarked) :=
  IdentitySeamReduction.framed (Column.marking M n)
    (initial V covers a b c M K keep keepsRow input beforeMarked (pathLeft time))
    (terminal V covers a b c M K keep keepsRow input afterMarked (pathLeft time))
    (across V covers a b c M K keep keepsRow input (pathLeft time))
    (idle1 V covers a b c M K keep keepsRow input (pathLeft time))
    (onward V covers a b c M K keep keepsRow input (pathLeft time))
    (left_columns_eq V covers a b c M K keep keepsRow input time)
    (left_seam_identity V covers a b c M K keep keepsRow input time)

private def rightInitial (p : Nerve.Simplex stages.{u} n) : Word (Column.marking M n)
    (Column.mapColumn M A beforeMarked input) (col V covers a b c M K keep keepsRow input p .second) :=
  .cons .backward (before V covers a b c M K keep keepsRow input beforeMarked p)
    (.cons .forward (across V covers a b c M K keep keepsRow input p)
      (.cons .backward (idle1 V covers a b c M K keep keepsRow input p) (Word.nil (M := Column.marking M n) _)))

/-- The actual four-column right comparison after removing the
    second idle seam. -/
def rightCompressed : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  let p := pathRight time
  (rightInitial V covers a b c M K keep keepsRow input beforeMarked p).append
    (IdentitySeamReduction.merged (Column.marking M n) (onward V covers a b c M K keep keepsRow input p)
      (after V covers a b c M K keep keepsRow input afterMarked p) (right_columns_eq V covers a b c M K keep keepsRow input time))

theorem right_reduces : Word.reduce
    (MovingSixColumns.word V M K (data V covers a b c) keep (keepsPhase V covers a b c) keepsRow
      beforeMarked afterMarked input (pathRight time)) =
      Word.reduce (rightCompressed V covers a b c M K keep keepsRow input time beforeMarked afterMarked) :=
  Word.reduce_eq_of_steps ((IdentitySeamReduction.steps (Column.marking M n)
    (onward V covers a b c M K keep keepsRow input (pathRight time))
    (idle2 V covers a b c M K keep keepsRow input (pathRight time))
    (after V covers a b c M K keep keepsRow input afterMarked (pathRight time))
    (right_columns_eq V covers a b c M K keep keepsRow input time)
    (right_seam_identity V covers a b c M K keep keepsRow input time)).append_left
      (rightInitial V covers a b c M K keep keepsRow input beforeMarked (pathRight time)))


private theorem dependentComponent {P : Sort _} {G : P → Sort _} (value : (p : P) → G p) {p q : P}
    (same : p = q) : HEq (value p) (value q) := by cases same; rfl

private def joinedArrow {P B Q D : Column M n} (first : Column.Hom P B) (next : Column.Hom Q D)
    (same : B = Q) : Column.Hom P D := Column.thenDo first (same.symm ▸ next)

theorem joined_read {P B Q D : Column M n} (first : Column.Hom P B) (next : Column.Hom Q D)
    (same : B = Q) (i : Fin (n+1)) {P' B' D' : C.Obj}
    (atFirst : P.diagram.obj i = P') (atJoin : B.diagram.obj i = B') (atLast : D.diagram.obj i = D')
    (f : C.Hom P' B') (g : C.Hom B' D') (readsFirst : HEq (first.component i) f) (readsNext : HEq (next.component i) g) :
    HEq ((joinedArrow M first next same).component i) (C.thenDo f g) := by
  cases same
  cases atFirst
  cases atJoin
  cases atLast
  cases readsFirst
  cases readsNext
  rfl

private abbrev system := DiagramHypercovers.system (J := J) V.weak covers

/-- The joined horizontal arrow of the four-column left comparison. -/
def leftCenter := joinedArrow M (across V covers a b c M K keep keepsRow input (pathLeft time))
  (onward V covers a b c M K keep keepsRow input (pathLeft time))
  (left_columns_eq V covers a b c M K keep keepsRow input time)

/-- At each lower-time row, the four-column comparison reads the
    original outer pullback projection. This applies inside mixed
    simplices with upper-time rows elsewhere. -/
theorem left_center_zero (i : Fin (n+1)) (atZero : time.value i = 0) :
    HEq ((leftCenter V covers a b c M K keep keepsRow input time).component i)
      ((pair (system V covers) (compose (system V covers) a b) c).right.component (input.diagram.obj i)) := by
  let p := (data V covers a b c).obj (leftSide.obj 0)
  have cmp := congrArg (fun f => f.component (input.diagram.obj i))
    (TripleCompressionPolygon.fullLeft_forward (marks (J := J) V) (system V covers) a b c)
  refine (joined_read M (across V covers a b c M K keep keepsRow input (pathLeft time))
      (onward V covers a b c M K keep keepsRow input (pathLeft time)) (left_columns_eq V covers a b c M K keep keepsRow input time)
      i (P' := p.first.obj (input.diagram.obj i)) (B' := p.firstSeam.obj (input.diagram.obj i))
      (D' := p.secondSeam.obj (input.diagram.obj i)) ?_ ?_ ?_
      (p.across.component (input.diagram.obj i)) (p.onward.component (input.diagram.obj i)) ?_ ?_).trans (heq_of_eq cmp)
  all_goals first
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).first.obj (input.diagram.obj i)) atZero
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).firstSeam.obj (input.diagram.obj i)) atZero
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).secondSeam.obj (input.diagram.obj i)) atZero
    | exact dependentComponent (fun j => ((data V covers a b c).obj (leftSide.obj j)).across.component (input.diagram.obj i)) atZero
    | exact dependentComponent (fun j => ((data V covers a b c).obj (leftSide.obj j)).onward.component (input.diagram.obj i)) atZero

/-- At each upper-time row the same arrow reads the original return
    of the already-composed first two roofs. -/
theorem left_center_one (i : Fin (n+1)) (atOne : time.value i = 1) :
    HEq ((leftCenter V covers a b c M K keep keepsRow input time).component i)
      ((compose (system V covers) a b).right.component (input.diagram.obj i)) := by
  let p := (data V covers a b c).obj (leftSide.obj 1)
  have cmp := congrArg (fun f => f.component (input.diagram.obj i))
    (TripleCompressionPolygon.collapsed12_forward (marks (J := J) V) (system V covers) a b c)
  refine (joined_read M (across V covers a b c M K keep keepsRow input (pathLeft time))
      (onward V covers a b c M K keep keepsRow input (pathLeft time)) (left_columns_eq V covers a b c M K keep keepsRow input time)
      i (P' := p.first.obj (input.diagram.obj i)) (B' := p.firstSeam.obj (input.diagram.obj i))
      (D' := p.secondSeam.obj (input.diagram.obj i)) ?_ ?_ ?_
      (p.across.component (input.diagram.obj i)) (p.onward.component (input.diagram.obj i)) ?_ ?_).trans (heq_of_eq cmp)
  all_goals first
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).first.obj (input.diagram.obj i)) atOne
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).firstSeam.obj (input.diagram.obj i)) atOne
    | exact congrArg (fun j => ((data V covers a b c).obj (leftSide.obj j)).secondSeam.obj (input.diagram.obj i)) atOne
    | exact dependentComponent (fun j => ((data V covers a b c).obj (leftSide.obj j)).across.component (input.diagram.obj i)) atOne
    | exact dependentComponent (fun j => ((data V covers a b c).obj (leftSide.obj j)).onward.component (input.diagram.obj i)) atOne


/-- Joining the two forwards at the padded second seam keeps the
    chosen composed second roof's return. -/
def rightReturn := joinedArrow M (onward V covers a b c M K keep keepsRow input (pathRight time))
  (after V covers a b c M K keep keepsRow input afterMarked (pathRight time))
  (right_columns_eq V covers a b c M K keep keepsRow input time)

/-- The joined return on the whole right side matches the original
    composed second roof's return at every row, regardless of time. -/
theorem right_return (i : Fin (n+1)) :
    HEq ((rightReturn V covers a b c M K keep keepsRow input time afterMarked).component i)
      ((compose (system V covers) b c).right.component (input.diagram.obj i)) := by
  have read (j : Fin 2) (same : time.value i = j) :
      HEq ((rightReturn V covers a b c M K keep keepsRow input time afterMarked).component i)
        (C.thenDo (((data V covers a b c).obj (rightSide.obj j)).onward.component (input.diagram.obj i))
          (cast (congrArg (fun Q => C.Hom (Q.obj (input.diagram.obj i)) (E.obj (input.diagram.obj i)))
            (right_seam_diagram_at V covers a b c j).symm)
            (((data V covers a b c).obj (rightSide.obj j)).after.component (input.diagram.obj i)))) := by
    let p := (data V covers a b c).obj (rightSide.obj j)
    refine joined_read M (onward V covers a b c M K keep keepsRow input (pathRight time))
      (after V covers a b c M K keep keepsRow input afterMarked (pathRight time))
      (right_columns_eq V covers a b c M K keep keepsRow input time) i
      (P' := p.second.obj (input.diagram.obj i)) (B' := p.secondSeam.obj (input.diagram.obj i))
      (D' := E.obj (input.diagram.obj i)) ?_ ?_ rfl
      (p.onward.component (input.diagram.obj i))
      (cast (congrArg (fun Q => C.Hom (Q.obj (input.diagram.obj i)) (E.obj (input.diagram.obj i)))
        (right_seam_diagram_at V covers a b c j).symm) (p.after.component (input.diagram.obj i))) ?_ ?_
    · exact congrArg (fun k => ((data V covers a b c).obj (rightSide.obj k)).second.obj (input.diagram.obj i)) same
    · exact congrArg (fun k => ((data V covers a b c).obj (rightSide.obj k)).secondSeam.obj (input.diagram.obj i)) same
    · exact dependentComponent (fun k => ((data V covers a b c).obj (rightSide.obj k)).onward.component (input.diagram.obj i)) same
    · exact (dependentComponent (fun k => ((data V covers a b c).obj (rightSide.obj k)).after.component (input.diagram.obj i)) same).trans
        (cast_heq _ _).symm
  rcases two (time.value i) with at0 | at1
  · exact read 0 at0
  · exact read 1 at1


private abbrev firstTwo := compose (system V covers) a b
private abbrev leftOuter := pair (system V covers) (firstTwo V covers a b) c
private abbrev leftChange := (leftOuter V covers a b c).left.toTransformation
private abbrev leftMiddleChange := c.left.toTransformation
private abbrev leftLower := (leftOuter V covers a b c).right.toTransformation
private abbrev leftUpper := (firstTwo V covers a b).right.toTransformation
private theorem leftSquare (j : J.Obj) :
    C.thenDo ((leftChange V covers a b c).component j) ((leftUpper V covers a b).component j) =
      C.thenDo ((leftLower V covers a b c).component j) ((leftMiddleChange V c).component j) :=
  congrArg (fun move => move.component j) (leftOuter V covers a b c).square

private abbrev leftFirstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((leftOuter V covers a b c).apex.map f) := keepsRow ⟨.fullLeft⟩ .first f h
private abbrev leftNextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((firstTwo V covers a b).apex.map f) := keepsRow ⟨.collapsed12⟩ .first f h
private abbrev leftCrossKeep (j : J.Obj) : M.weak ((leftChange V covers a b c).component j) :=
  keep _ (((system V covers).baseChange (firstTwo V covers a b).right c.left c.cover).property j)
private abbrev leftMiddleFirstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (c.apex.map f) :=
  keepsRow ⟨.fullLeft⟩ .secondSeam f h
private abbrev leftMiddleNextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (D.map f) :=
  keepsRow ⟨.collapsed12⟩ .secondSeam f h
private abbrev leftMiddleCrossKeep (j : J.Obj) : M.weak ((leftMiddleChange V c).component j) := keep _ (c.cover j)

/-- The independent timed-column formula for the moving center arrow
    of the binary compression of the already-composed first roof
    with the third roof. -/
def leftStandardCenter := TimedColumns.between K M (leftOuter V covers a b c).apex (firstTwo V covers a b).apex
  (leftChange V covers a b c) (leftFirstKeep V covers a b c M K keepsRow) (leftNextKeep V covers a b c M K keepsRow)
  (leftCrossKeep V covers a b c M keep) time c.apex D (leftMiddleChange V c)
  (leftMiddleFirstKeep V covers a b c M K keepsRow) (leftMiddleNextKeep V covers a b c M K keepsRow)
  (leftMiddleCrossKeep V c M keep) (leftLower V covers a b c) (leftUpper V covers a b) (leftSquare V covers a b c) input

/-- The center arrow of the left restricted polygon, after literal
    deletion/fusion, is the binary timed-column arrow on whole
    moving columns, not just on its two pure time faces. -/
theorem left_center_binary : HEq (leftCenter V covers a b c M K keep keepsRow input time)
    (leftStandardCenter V covers a b c M K keep keepsRow input time) := by
  apply Column.hom_heq
    (Column.ext (timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .first input.diagram time))
    (Column.ext (timed_slot V covers a b c (i := .fullLeft) (j := .collapsed12) rfl .secondSeam input.diagram time))
  intro i
  rcases two (time.value i) with atZero | atOne
  · exact (left_center_zero V covers a b c M K keep keepsRow input time i atZero).trans
      (TimedColumns.between_zero K M (leftOuter V covers a b c).apex (firstTwo V covers a b).apex
        (leftChange V covers a b c) (leftFirstKeep V covers a b c M K keepsRow) (leftNextKeep V covers a b c M K keepsRow)
        (leftCrossKeep V covers a b c M keep) time c.apex D (leftMiddleChange V c)
        (leftMiddleFirstKeep V covers a b c M K keepsRow) (leftMiddleNextKeep V covers a b c M K keepsRow)
        (leftMiddleCrossKeep V c M keep) (leftLower V covers a b c) (leftUpper V covers a b) (leftSquare V covers a b c) input i atZero).symm
  · exact (left_center_one V covers a b c M K keep keepsRow input time i atOne).trans
      (TimedColumns.between_one K M (leftOuter V covers a b c).apex (firstTwo V covers a b).apex
        (leftChange V covers a b c) (leftFirstKeep V covers a b c M K keepsRow) (leftNextKeep V covers a b c M K keepsRow)
        (leftCrossKeep V covers a b c M keep) time c.apex D (leftMiddleChange V c)
        (leftMiddleFirstKeep V covers a b c M K keepsRow) (leftMiddleNextKeep V covers a b c M K keepsRow)
        (leftMiddleCrossKeep V c M keep) (leftLower V covers a b c) (leftUpper V covers a b) (leftSquare V covers a b c) input i atOne).symm


private abbrev lastTwo := compose (system V covers) b c
private abbrev rightOuter := pair (system V covers) a (lastTwo V covers b c)
private abbrev rightChange := (rightOuter V covers a b c).left.toTransformation
private abbrev rightMiddleChange := (lastTwo V covers b c).left.toTransformation
private abbrev rightLower := (rightOuter V covers a b c).right.toTransformation
private abbrev rightUpper := a.right.toTransformation
private theorem rightSquare (j : J.Obj) :
    C.thenDo ((rightChange V covers a b c).component j) ((rightUpper V a).component j) =
      C.thenDo ((rightLower V covers a b c).component j) ((rightMiddleChange V covers b c).component j) :=
  congrArg (fun move => move.component j) (rightOuter V covers a b c).square

private abbrev rightFirstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((rightOuter V covers a b c).apex.map f) := keepsRow ⟨.fullRight⟩ .first f h
private abbrev rightNextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak (a.apex.map f) := keepsRow ⟨.collapsed23⟩ .first f h
private abbrev rightCrossKeep (j : J.Obj) : M.weak ((rightChange V covers a b c).component j) :=
  keep _ (((system V covers).baseChange a.right (lastTwo V covers b c).left (lastTwo V covers b c).cover).property j)
private abbrev rightMiddleFirstKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) :
    M.weak ((lastTwo V covers b c).apex.map f) := keepsRow ⟨.fullRight⟩ .firstSeam f h
private abbrev rightMiddleNextKeep {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (B.map f) :=
  keepsRow ⟨.collapsed23⟩ .firstSeam f h
private abbrev rightMiddleCrossKeep (j : J.Obj) : M.weak ((rightMiddleChange V covers b c).component j) :=
  keep _ ((lastTwo V covers b c).cover j)

/-- The independent binary compression center for the original first
    roof and the already-composed second roof. -/
def rightStandardCenter := TimedColumns.between K M (rightOuter V covers a b c).apex a.apex
  (rightChange V covers a b c) (rightFirstKeep V covers a b c M K keepsRow) (rightNextKeep V covers a b c M K keepsRow)
  (rightCrossKeep V covers a b c M keep) time (lastTwo V covers b c).apex B (rightMiddleChange V covers b c)
  (rightMiddleFirstKeep V covers a b c M K keepsRow) (rightMiddleNextKeep V covers a b c M K keepsRow)
  (rightMiddleCrossKeep V covers b c M keep) (rightLower V covers a b c) (rightUpper V a) (rightSquare V covers a b c) input

/-- The center arrow of the right restricted polygon agrees on whole
    moving columns with the direct binary timed-column formula. -/
theorem right_center_binary : HEq (across V covers a b c M K keep keepsRow input (pathRight time))
    (rightStandardCenter V covers a b c M K keep keepsRow input time) := by
  apply Column.hom_heq
    (Column.ext (timed_slot V covers a b c (i := .fullRight) (j := .collapsed23) rfl .first input.diagram time))
    (Column.ext (timed_slot V covers a b c (i := .fullRight) (j := .collapsed23) rfl .firstSeam input.diagram time))
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    dependentComponent (fun k => ((data V covers a b c).obj (rightSide.obj k)).across.component (input.diagram.obj i)) same
  rcases two (time.value i) with atZero | atOne
  · exact (read 0 atZero).trans
      (TimedColumns.between_zero K M (rightOuter V covers a b c).apex a.apex
        (rightChange V covers a b c) (rightFirstKeep V covers a b c M K keepsRow) (rightNextKeep V covers a b c M K keepsRow)
        (rightCrossKeep V covers a b c M keep) time (lastTwo V covers b c).apex B (rightMiddleChange V covers b c)
        (rightMiddleFirstKeep V covers a b c M K keepsRow) (rightMiddleNextKeep V covers a b c M K keepsRow)
        (rightMiddleCrossKeep V covers b c M keep) (rightLower V covers a b c) (rightUpper V a) (rightSquare V covers a b c) input i atZero).symm
  · exact (read 1 atOne).trans
      (TimedColumns.between_one K M (rightOuter V covers a b c).apex a.apex
        (rightChange V covers a b c) (rightFirstKeep V covers a b c M K keepsRow) (rightNextKeep V covers a b c M K keepsRow)
        (rightCrossKeep V covers a b c M keep) time (lastTwo V covers b c).apex B (rightMiddleChange V covers b c)
        (rightMiddleFirstKeep V covers a b c M K keepsRow) (rightMiddleNextKeep V covers a b c M K keepsRow)
        (rightMiddleCrossKeep V covers b c M keep) (rightLower V covers a b c) (rightUpper V a) (rightSquare V covers a b c) input i atOne).symm

end Horizontal
end
end SyntacticCwF.Hammock.CompressionPolygonSideReads
