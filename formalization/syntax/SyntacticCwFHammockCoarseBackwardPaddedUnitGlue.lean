import SyntacticCwFHammockCoarseBackwardPaddedUnit
import SyntacticCwFHammockCompressionPolygonRotation

namespace SyntacticCwF.Hammock.CoarseBackwardPaddedUnitGlue

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open MovingRoofs (Replacement)
open MovingSixColumns (Position part)
open CoarseBackwardRightUnitTriangle (exterior frames originalFamily originalPulledFamily originalInsertion)
open CoarseBackwardPaddedUnit (scopeFace first)
open CompressionPolygonRotation (join erase_steps)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V W : Marking C) (data : Replacement V M)
  (covers : HypercoverSystem (D := C) V.weak)
  (keep : ∀ {A B} (f : C.Hom A B), V.weak f → W.weak f)
  (cancel : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), W.weak g → W.weak (C.thenDo f g) → W.weak f)

private abbrev J := UnrestrictedArrowSquares.category M
private abbrev A := UnrestrictedArrowSquares.target M
private abbrev E := UnrestrictedArrowSquares.source M
private abbrev K := exterior M W
private abbrev Dia := DiagramHypercovers.category (C := C) (J M)
private abbrev AReady := AmbientSixColumns.category V W (K M W) (A M) (E M)
private abbrev widen := AmbientSixColumns.forgetStrong V W (K M W) (A M) (E M) keep
private abbrev keepsPhase := @AmbientSixColumns.preservesPhase C (J M) V W (K M W) (A M) (E M) keep
private abbrev keepsRows := AmbientSixColumns.preservesRows V W (K M W) (A M) (E M) keep

private abbrev η := originalInsertion M V data covers
private abbrev F := originalFamily M V data
private abbrev G := originalPulledFamily M V data covers

private abbrev side := scopeFace M V W data covers keep cancel (omitVertex (2 : Fin 3))
  (FramedRoofTriangles.side (first M V W data covers keep cancel)) (FramedRoofTriangles.triangle_first _ _)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem componentRead {I : Sort _} {T : I → Sort _} (f : (i : I) → T i) {i j : I} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

private abbrev selected (s : Position) := part W (widen M V W keep) s

private theorem edge_slot_eq (s t : Position)
    (rows : ∀ i, ((side M V W data covers keep cancel).comp (selected M V W keep s)).obj i =
      ((side M V W data covers keep cancel).comp (selected M V W keep t)).obj i)
    (lower : HEq (((side M V W data covers keep cancel).comp (selected M V W keep s)).map
      (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1))
      (((side M V W data covers keep cancel).comp (selected M V W keep t)).map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1))) :
    (side M V W data covers keep cancel).comp (selected M V W keep s) =
      (side M V W data covers keep cancel).comp (selected M V W keep t) := by
  let F := (side M V W data covers keep cancel).comp (selected M V W keep s)
  let G := (side M V W data covers keep cancel).comp (selected M V W keep t)
  apply Functor.ext_pointwise rows
  intro i j f
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · exact (heq_of_eq (F.map_id 0)).trans ((componentRead (Dia M).id (rows 0)).trans (heq_of_eq (G.map_id 0)).symm)
  · exact lower
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.down)
  · exact (heq_of_eq (F.map_id 1)).trans ((componentRead (Dia M).id (rows 1)).trans (heq_of_eq (G.map_id 1)).symm)

private theorem first_seam_diagram : (side M V W data covers keep cancel).comp (selected M V W keep .firstSeam) =
    (side M V W data covers keep cancel).comp (selected M V W keep .second) := by
  apply edge_slot_eq M V W data covers keep cancel
  · intro i
    rcases two i with rfl | rfl <;> rfl
  · rfl
private theorem second_seam_diagram : (side M V W data covers keep cancel).comp (selected M V W keep .secondSeam) =
    (side M V W data covers keep cancel).comp (selected M V W keep .third) := by
  apply edge_slot_eq M V W data covers keep cancel
  · intro i
    rcases two i with rfl | rfl <;> rfl
  · rfl

variable {n : Nat} (input : Column (K M W) n) (time : Nerve.OrdinalMap n 1)
private abbrev phase := Nerve.restrict (side M V W data covers keep cancel) time
private abbrev atCol (s : Position) := MovingSixColumns.column W W (K M W) (widen M V W keep)
  (fun _ h => h) (keepsPhase M V W keep) (keepsRows M V W keep) input (phase M V W data covers keep cancel time) s

private theorem slotEq (s t : Position) (same : (side M V W data covers keep cancel).comp (selected M V W keep s) =
      (side M V W data covers keep cancel).comp (selected M V W keep t)) :
    atCol M V W data covers keep cancel input time s = atCol M V W data covers keep cancel input time t :=
  Column.ext ((DiagramEvaluationTwoPhases.reads (selected M V W keep s) (side M V W data covers keep cancel) input.diagram time).trans
    ((congrArg (fun F : Functor (Nerve.ordinal 1) (Dia M) =>
      Nerve.homotopy (F.map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1)).toTransformation input.diagram time) same).trans
      (DiagramEvaluationTwoPhases.reads (selected M V W keep t) (side M V W data covers keep cancel) input.diagram time).symm))

private abbrev seamOne := slotEq M V W data covers keep cancel input time .firstSeam .second
  (first_seam_diagram M V W data covers keep cancel)
private abbrev seamTwo := slotEq M V W data covers keep cancel input time .secondSeam .third
  (second_seam_diagram M V W data covers keep cancel)

private abbrev markA {i j : (J M).Obj} (f : (J M).Hom i j) (h : (K M W).weak f) : W.weak ((A M).map f) := h.1
private abbrev markE {i j : (J M).Obj} (f : (J M).Hom i j) (h : (K M W).weak f) : W.weak ((E M).map f) := h.2

private abbrev cap := MovingSixColumns.entering W W (K M W) (widen M V W keep) (fun _ h => h) (keepsPhase M V W keep)
  (keepsRows M V W keep) (markA M W) input (phase M V W data covers keep cancel time)
private abbrev ret := MovingSixColumns.leaving W W (K M W) (widen M V W keep) (fun _ h => h) (keepsPhase M V W keep)
  (keepsRows M V W keep) (markE M W) input (phase M V W data covers keep cancel time)
private abbrev move (s t : Position) := @MovingSixColumns.move C (J M) (AReady M V W) W W (A M) (E M)
  (K M W) (widen M V W keep) (fun _ h => h) (keepsPhase M V W keep) (keepsRows M V W keep) n input
  (phase M V W data covers keep cancel time) s t
private abbrev across := move M V W data covers keep cancel input time .first .firstSeam (MovingSixColumns.across W (widen M V W keep))
private abbrev onward := move M V W data covers keep cancel input time .second .secondSeam (MovingSixColumns.onward W (widen M V W keep))
private abbrev idleOne := move M V W data covers keep cancel input time .second .firstSeam (MovingSixColumns.next W (widen M V W keep))
private abbrev idleTwo := move M V W data covers keep cancel input time .third .secondSeam (MovingSixColumns.last W (widen M V W keep))

private theorem first_idle : HEq (idleOne M V W data covers keep cancel input time)
    (Column.identity (atCol M V W data covers keep cancel input time .second)) := by
  apply Column.hom_heq rfl (seamOne M V W data covers keep cancel input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun k => (((widen M V W keep).obj ((side M V W data covers keep cancel).obj k)).next).component (input.diagram.obj i)) same
  have idRead (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun k => C.id (((widen M V W keep).obj ((side M V W data covers keep cancel).obj k)).second.obj (input.diagram.obj i))) same
  rcases two (time.value i) with zero | one
  · exact (read 0 zero).trans (idRead 0 zero).symm
  · exact (read 1 one).trans (idRead 1 one).symm

private theorem second_idle : HEq (idleTwo M V W data covers keep cancel input time)
    (Column.identity (atCol M V W data covers keep cancel input time .third)) := by
  apply Column.hom_heq rfl (seamTwo M V W data covers keep cancel input time)
  intro i
  have read (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun k => (((widen M V W keep).obj ((side M V W data covers keep cancel).obj k)).last).component (input.diagram.obj i)) same
  have idRead (j : Fin 2) (same : time.value i = j) :=
    componentRead (fun k => C.id (((widen M V W keep).obj ((side M V W data covers keep cancel).obj k)).third.obj (input.diagram.obj i))) same
  rcases two (time.value i) with zero | one
  · exact (read 0 zero).trans (idRead 0 zero).symm
  · exact (read 1 one).trans (idRead 1 one).symm

private abbrev capEdge : Edge (Column.marking W n) .backward (Column.mapColumn W (A M) (markA M W) input)
    (atCol M V W data covers keep cancel input time .first) :=
  ⟨cap M V W data covers keep cancel input time,
    fun i => ((widen M V W keep).obj ((phase M V W data covers keep cancel time).obj i)).beforeMarked (input.diagram.obj i)⟩
private abbrev edgeOne : Edge (Column.marking W n) .backward (atCol M V W data covers keep cancel input time .firstSeam)
    (atCol M V W data covers keep cancel input time .second) :=
  ⟨idleOne M V W data covers keep cancel input time,
    fun i => ((widen M V W keep).obj ((phase M V W data covers keep cancel time).obj i)).nextMarked (input.diagram.obj i)⟩
private abbrev edgeTwo : Edge (Column.marking W n) .backward (atCol M V W data covers keep cancel input time .secondSeam)
    (atCol M V W data covers keep cancel input time .third) :=
  ⟨idleTwo M V W data covers keep cancel input time,
    fun i => ((widen M V W keep).obj ((phase M V W data covers keep cancel time).obj i)).lastMarked (input.diagram.obj i)⟩

private abbrev joined := join W (across M V W data covers keep cancel input time) (onward M V W data covers keep cancel input time)
  (seamOne M V W data covers keep cancel input time)
private abbrev exit := join W (joined M V W data covers keep cancel input time) (ret M V W data covers keep cancel input time)
  (seamTwo M V W data covers keep cancel input time)

/-- The exact two-column word obtained from the original padded unit
    side, by erasing both stationary backward seams. -/
def collapsed : Word (Column.marking W n) (Column.mapColumn W (A M) (markA M W) input) (Column.mapColumn W (E M) (markE M W) input) :=
  .cons .backward (capEdge M V W data covers keep cancel input time)
    (.cons .forward (exit M V W data covers keep cancel input time)
      (Word.nil (M := Column.marking W n) (Column.mapColumn W (E M) (markE M W) input)))

/-- The true padded unit side reduces literally at every degree and
    time to the collapsed two-column roof. -/
theorem word_reduces : Word.reduce (AmbientSixColumns.word V W (K M W) (A M) (E M) keep (markA M W) (markE M W)
    input (phase M V W data covers keep cancel time)) = Word.reduce (collapsed M V W data covers keep cancel input time) :=
  Word.reduce_eq_of_steps (erase_steps W (capEdge M V W data covers keep cancel input time)
    (across M V W data covers keep cancel input time) (edgeOne M V W data covers keep cancel input time)
    (onward M V W data covers keep cancel input time) (edgeTwo M V W data covers keep cancel input time)
    (ret M V W data covers keep cancel input time) (seamOne M V W data covers keep cancel input time)
    (seamTwo M V W data covers keep cancel input time) (first_idle M V W data covers keep cancel input time)
    (second_idle M V W data covers keep cancel input time))


private abbrev roofSide := FramedRoofTriangles.side (FramedRoofNerve.fromRefinement V (A M) (E M) (η M V data covers))
private abbrev roofPhase := Nerve.restrict (roofSide M V data covers) time

private theorem chosen_apex_diagram :
    (side M V W data covers keep cancel).comp (selected M V W keep .first) =
    (roofSide M V data covers).comp (FramedRoofNerve.apex V (A M) (E M)) := by
  let P := (side M V W data covers keep cancel).comp (selected M V W keep .first)
  let Q := (roofSide M V data covers).comp (FramedRoofNerve.apex V (A M) (E M))
  have same (i : Fin 2) : P.obj i = Q.obj i := by rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise same
  intro i j f
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · exact (heq_of_eq (P.map_id 0)).trans ((componentRead (Dia M).id (same 0)).trans (heq_of_eq (Q.map_id 0)).symm)
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.down)
  · exact (heq_of_eq (P.map_id 1)).trans ((componentRead (Dia M).id (same 1)).trans (heq_of_eq (Q.map_id 1)).symm)

private theorem same_apex : atCol M V W data covers keep cancel input time .first =
    FramedRoofNerve.column V W (K M W) (A M) (E M) keep cancel (markA M W) input (roofPhase M V data covers time) :=
  Column.ext ((DiagramEvaluationTwoPhases.reads (selected M V W keep .first) (side M V W data covers keep cancel) input.diagram time).trans
    ((congrArg (fun F : Functor (Nerve.ordinal 1) (Dia M) =>
      Nerve.homotopy (F.map (⟨by decide⟩ : (Nerve.ordinal 1).Hom 0 1)).toTransformation input.diagram time)
      (chosen_apex_diagram M V W data covers keep cancel)).trans
      (DiagramEvaluationTwoPhases.reads (FramedRoofNerve.apex V (A M) (E M)) (roofSide M V data covers) input.diagram time).symm))

private theorem same_cover : HEq (cap M V W data covers keep cancel input time)
    (FramedRoofNerve.cover V W (K M W) (A M) (E M) keep cancel (markA M W) input (roofPhase M V data covers time)) := by
  apply Column.hom_heq (same_apex M V W data covers keep cancel input time) rfl
  intro i
  have p (j : Fin 2) (t : time.value i = j) := componentRead
    (fun k => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj k)).before.component (input.diagram.obj i)) t
  have q (j : Fin 2) (t : time.value i = j) := componentRead
    (fun k => ((roofSide M V data covers).obj k).left.component (input.diagram.obj i)) t
  rcases two (time.value i) with zero | one
  · exact (p 0 zero).trans (q 0 zero).symm
  · exact (p 1 one).trans (q 1 one).symm

private theorem local_exit_zero (i : Fin (n+1)) (timeRead : time.value i = 0) :
    HEq ((exit M V W data covers keep cancel input time).component i) ((F M V data).exit.component (input.diagram.obj i)) := by
  let p := (widen M V W keep).obj ((side M V W data covers keep cancel).obj 0)
  let old := input.diagram.obj i
  have readNode (s : Position) := congrArg
    (fun j => (MovingSixColumns.node W s ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j))).obj old) timeRead
  have first := CompressionPolygonSideReads.joined_read W (across M V W data covers keep cancel input time)
    (onward M V W data covers keep cancel input time) (seamOne M V W data covers keep cancel input time) i
    (readNode .first) (readNode .firstSeam) (readNode .secondSeam) (p.across.component old) (p.onward.component old)
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).across.component old) timeRead)
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).onward.component old) timeRead)
  exact (CompressionPolygonSideReads.joined_read W (joined M V W data covers keep cancel input time)
    (ret M V W data covers keep cancel input time) (seamTwo M V W data covers keep cancel input time) i
    (readNode .first) (readNode .secondSeam) rfl _ (p.after.component old) first
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).after.component old) timeRead)).trans
    (heq_of_eq ((C.then_id _).trans (C.then_id _)))

private theorem local_exit_one (i : Fin (n+1)) (timeRead : time.value i = 1) :
    HEq ((exit M V W data covers keep cancel input time).component i) ((G M V data covers).exit.component (input.diagram.obj i)) := by
  let p := (widen M V W keep).obj ((side M V W data covers keep cancel).obj 1)
  let old := input.diagram.obj i
  have readNode (s : Position) := congrArg
    (fun j => (MovingSixColumns.node W s ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j))).obj old) timeRead
  have first := CompressionPolygonSideReads.joined_read W (across M V W data covers keep cancel input time)
    (onward M V W data covers keep cancel input time) (seamOne M V W data covers keep cancel input time) i
    (readNode .first) (readNode .firstSeam) (readNode .secondSeam) (p.across.component old) (p.onward.component old)
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).across.component old) timeRead)
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).onward.component old) timeRead)
  exact (CompressionPolygonSideReads.joined_read W (joined M V W data covers keep cancel input time)
    (ret M V W data covers keep cancel input time) (seamTwo M V W data covers keep cancel input time) i
    (readNode .first) (readNode .secondSeam) rfl _ (p.after.component old) first
    (componentRead (fun j => ((widen M V W keep).obj ((side M V W data covers keep cancel).obj j)).after.component old) timeRead)).trans
    (heq_of_eq (C.then_id _))

private theorem same_exit : HEq (exit M V W data covers keep cancel input time)
    (FramedRoofNerve.exit V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W) input (roofPhase M V data covers time)) := by
  apply Column.hom_heq (same_apex M V W data covers keep cancel input time) rfl
  intro i
  have q (j : Fin 2) (t : time.value i = j) := componentRead
    (fun k => ((roofSide M V data covers).obj k).right.component (input.diagram.obj i)) t
  rcases two (time.value i) with zero | one
  · exact (local_exit_zero M V W data covers keep cancel input time i zero).trans (q 0 zero).symm
  · exact (local_exit_one M V W data covers keep cancel input time i one).trans (q 1 one).symm

private theorem roof_word_eq {X P P' Y : Column W n}
    (f : Edge (Column.marking W n) .backward X P) (g : Column.Hom P Y)
    (f' : Edge (Column.marking W n) .backward X P') (g' : Column.Hom P' Y)
    (same : P = P') (left : HEq f.val f'.val) (right : HEq g g') :
    Word.cons (M := Column.marking W n) .backward f (.cons .forward g (Word.nil (M := Column.marking W n) Y)) =
      Word.cons (M := Column.marking W n) .backward f' (.cons .forward g' (Word.nil (M := Column.marking W n) Y)) := by
  cases same
  have leftEq : f = f' := Subtype.ext (eq_of_heq left)
  cases leftEq
  cases right
  rfl

/-- After deleting the two idle seams, the original padded unit side
    is the ordinary original unit refinement as a whole raw word. -/
theorem collapsed_agrees : collapsed M V W data covers keep cancel input time =
    FramedRoofNerve.word V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W) input (roofPhase M V data covers time) :=
  roof_word_eq W _ _ _ _ (same_apex M V W data covers keep cancel input time)
    (same_cover M V W data covers keep cancel input time) (same_exit M V W data covers keep cancel input time)

/-- The actual padded unit edge agrees, after literal reduction, with
    the already verified moving roof edge used by normalization. -/
theorem reduced_agrees : Word.reduce (AmbientSixColumns.word V W (K M W) (A M) (E M) keep (markA M W) (markE M W)
    input (phase M V W data covers keep cancel time)) =
    Word.reduce (FramedRoofNerve.word V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W) input (roofPhase M V data covers time)) :=
  (word_reduces M V W data covers keep cancel input time).trans
    (congrArg Word.reduce (collapsed_agrees M V W data covers keep cancel input time))


variable (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f) (X Y : C.Obj)

private abbrev roofDraw := FramedRoofNerve.framed V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W) X Y

/-- After the two literal idle-seam deletions and forward fusions,
    the padded unit boundary is exactly the original unit sweep as
    a simplicial map of all moving frames. -/
theorem unit_side_agrees : CoarseBackwardPaddedUnit.unitSide M V W data covers keep cancel X Y =
    FramedRoofNerveEdge.timedEdge V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W)
      (F M V data) (G M V data covers) (η M V data covers) X Y := by
  have first : CoarseBackwardPaddedUnit.unitSide M V W data covers keep cancel X Y =
      FramedRoofTriangles.render (roofDraw M V W keep cancel X Y) (roofSide M V data covers) := by
    apply Simplicial.Map.ext
    intro n x
    exact Subtype.ext (CompressionCriticalPair.frame_congr V W (K M W) (markA M W) (markE M W) X Y x.1
      (reduced_agrees M V W data covers keep cancel x.1.core x.2.down))
  exact first.trans (FramedRoofNerveEdge.framed_agrees V W (K M W) (A M) (E M) keep cancel (markA M W) (markE M W)
    (F M V data) (G M V data covers) (η M V data covers) X Y)

/-- The original padded identity-deletion triangle glues literally
    to the two-cell connecting the original unit refinement to
    the old normalization corridor. -/
theorem normalization_glues : (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
    (CoarseBackwardPaddedUnit.fill M V W data covers keep cancel X Y) =
    (FramedRoofTriangles.faceInput (X := frames M V W X Y) (omitVertex (2 : Fin 3))).thenMap
      (CoarseBackwardRightUnitTriangle.squareLower M V W data covers keeps keep cancel X Y) :=
  (CoarseBackwardPaddedUnit.unit_boundary M V W data covers keep cancel X Y).trans
    ((unit_side_agrees M V W data covers keep cancel X Y).trans
      (CoarseBackwardRightUnitTriangle.square_lower_original M V W data covers keeps keep cancel X Y).symm)

end
end SyntacticCwF.Hammock.CoarseBackwardPaddedUnitGlue
