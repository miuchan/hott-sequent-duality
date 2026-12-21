import SyntacticCwFHammockCoarseFusionColumns

namespace SyntacticCwF.Hammock.CoarseFusionCompression

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory (Zigzag)
open MovingRoofs (Replacement)
open MovingRoofComparisons (apexMarked coverColumn exitColumn)
open CoarseFusionComparison (incoming outgoing exteriorMarks compositeFamily)
open CoarseFusionColumns (middle firstFamily nextFamily middleMarked)
open CoarseBackwardFusion (pullbackToFirst pullbackToNext pullbackSquare)
open HorizontalReplacement (strongBackwards)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (coarse strong ambient : Marking C)
  (keep : ∀ {A B} (f : C.Hom A B), strong.weak f → ambient.weak f)
  (cancelRight : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak g →
    ambient.weak (C.thenDo f g) → ambient.weak f)
  (cancelLeft : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak f →
    ambient.weak (C.thenDo f g) → ambient.weak g)
  (data : Replacement strong coarse) (covers : HypercoverSystem (D := C) strong.weak)

private abbrev Pairs := CoarseBackwardFusion.category coarse
private abbrev K := exteriorMarks coarse ambient
private abbrev first := firstFamily coarse strong data
private abbrev next := nextFamily coarse strong data
private abbrev joint := compositeFamily coarse strong data covers

section Timed
variable {n : Nat} (input : Column (K coarse ambient) n) (time : Nerve.OrdinalMap n 1)

private abbrev firstKeep {a b : (Pairs coarse).Obj} (f : (Pairs coarse).Hom a b)
    (marked : (K coarse ambient).weak f) := apexMarked strong (incoming coarse) (middle coarse) (K coarse ambient) ambient
  keep cancelRight (fun _ h => h.1) (first coarse strong data) f marked
private abbrev nextKeep {a b : (Pairs coarse).Obj} (f : (Pairs coarse).Hom a b)
    (marked : (K coarse ambient).weak f) := apexMarked strong (middle coarse) (outgoing coarse) (K coarse ambient) ambient
  keep cancelRight (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (next coarse strong data) f marked
private abbrev jointKeep {a b : (Pairs coarse).Obj} (f : (Pairs coarse).Hom a b)
    (marked : (K coarse ambient).weak f) := apexMarked strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient
  keep cancelRight (fun _ h => h.1) (joint coarse strong data covers) f marked

private abbrev projectionLeftMark (p : (Pairs coarse).Obj) :=
  keep _ (CoarseBackwardFusion.pullbackToFirst_strong coarse strong data covers p)
private abbrev nextCoverMark (p : (Pairs coarse).Obj) := keep _ ((next coarse strong data).strong p)

private abbrev initial := Column.mapColumn (M := K coarse ambient) ambient (incoming coarse) (fun _ h => h.1) input
private abbrev terminal := Column.mapColumn (M := K coarse ambient) ambient (outgoing coarse) (fun _ h => h.2) input
private abbrev tip := Column.mapColumn ambient (next coarse strong data).apex
  (nextKeep coarse strong ambient keep cancelRight cancelLeft data) input

private abbrev movedFirst := TimedColumns.column (K coarse ambient) ambient (joint coarse strong data covers).apex
  (first coarse strong data).apex (pullbackToFirst coarse strong data covers)
  (jointKeep coarse strong ambient keep cancelRight data covers) (firstKeep coarse strong ambient keep cancelRight data)
  (projectionLeftMark coarse strong ambient keep data covers) time input
private abbrev movedMiddle := TimedColumns.column (K coarse ambient) ambient (next coarse strong data).apex
  (middle coarse) (next coarse strong data).cover
  (nextKeep coarse strong ambient keep cancelRight cancelLeft data)
  (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (nextCoverMark coarse strong ambient keep data) time input

private abbrev fromJoint := TimedColumns.toLast (K coarse ambient) ambient (joint coarse strong data covers).apex
  (first coarse strong data).apex (pullbackToFirst coarse strong data covers)
  (jointKeep coarse strong ambient keep cancelRight data covers) (firstKeep coarse strong ambient keep cancelRight data)
  (projectionLeftMark coarse strong ambient keep data covers) time input

private abbrev cap := coverColumn strong (incoming coarse) (middle coarse) (K coarse ambient) ambient keep cancelRight
  (fun _ h => h.1) input (first coarse strong data)
private abbrev leftEdge := Column.thenDo (fromJoint coarse strong ambient keep cancelRight data covers input time)
  (cap coarse strong ambient keep cancelRight data input)
private abbrev center := TimedColumns.between (K coarse ambient) ambient (joint coarse strong data covers).apex
  (first coarse strong data).apex (pullbackToFirst coarse strong data covers)
  (jointKeep coarse strong ambient keep cancelRight data covers) (firstKeep coarse strong ambient keep cancelRight data)
  (projectionLeftMark coarse strong ambient keep data covers) time (next coarse strong data).apex (middle coarse)
  (next coarse strong data).cover (nextKeep coarse strong ambient keep cancelRight cancelLeft data)
  (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (nextCoverMark coarse strong ambient keep data)
  (pullbackToNext coarse strong data covers) (first coarse strong data).exit (pullbackSquare coarse strong data covers) input

private abbrev backwardEdge := TimedColumns.fromFirst (K coarse ambient) ambient (next coarse strong data).apex
  (middle coarse) (next coarse strong data).cover (nextKeep coarse strong ambient keep cancelRight cancelLeft data)
  (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (nextCoverMark coarse strong ambient keep data) time input
private abbrev rightEdge := exitColumn strong (middle coarse) (outgoing coarse) (K coarse ambient) ambient keep cancelRight
  (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (fun _ h => h.2) input (next coarse strong data)

private theorem leftStrong (i : Fin (n+1)) : strong.weak ((leftEdge coarse strong ambient keep cancelRight data covers input time).component i) :=
  TimedColumns.toLast_component_cases (K coarse ambient) ambient (joint coarse strong data covers).apex
    (first coarse strong data).apex (pullbackToFirst coarse strong data covers)
    (jointKeep coarse strong ambient keep cancelRight data covers) (firstKeep coarse strong ambient keep cancelRight data)
    (projectionLeftMark coarse strong ambient keep data covers) time input i
    (fun {_} f => strong.weak (C.thenDo f ((first coarse strong data).cover.component (input.diagram.obj i))))
    ((joint coarse strong data covers).strong _) ((C.id_then _).symm ▸ (first coarse strong data).strong _)

private theorem backwardStrong (i : Fin (n+1)) : strong.weak ((backwardEdge coarse strong ambient keep cancelRight cancelLeft data input time).component i) :=
  TimedColumns.fromFirst_component_cases (K coarse ambient) ambient (next coarse strong data).apex
    (middle coarse) (next coarse strong data).cover (nextKeep coarse strong ambient keep cancelRight cancelLeft data)
    (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (nextCoverMark coarse strong ambient keep data) time input i
    (fun {_} f => strong.weak f) (strong.identity _) ((next coarse strong data).strong _)

private def four {n : Nat} {A P B Q D : Column ambient n} (l : Column.Hom P A)
    (lm : (Column.marking ambient n).weak l) (f : Column.Hom P B) (b : Column.Hom Q B)
    (bm : (Column.marking ambient n).weak b) (r : Column.Hom Q D) : Word (Column.marking ambient n) A D :=
  Word.cons (M := Column.marking ambient n) (X := A) (Y := P) (Z := D) .backward ⟨l, lm⟩
    (Word.cons (M := Column.marking ambient n) (X := P) (Y := B) (Z := D) .forward f
      (Word.cons (M := Column.marking ambient n) (X := B) (Y := Q) (Z := D) .backward ⟨b, bm⟩
        (Word.cons (M := Column.marking ambient n) (X := Q) (Y := D) (Z := D) .forward r (Word.nil (M := Column.marking ambient n) D))))

private theorem fourEq {n : Nat} {A P P' B B' Q D : Column ambient n} (l : Column.Hom P A)
    (lm : (Column.marking ambient n).weak l) (f : Column.Hom P B) (b : Column.Hom Q B)
    (bm : (Column.marking ambient n).weak b) (r : Column.Hom Q D) (l' : Column.Hom P' A)
    (lm' : (Column.marking ambient n).weak l') (f' : Column.Hom P' B') (b' : Column.Hom Q B')
    (bm' : (Column.marking ambient n).weak b') (p : P = P') (mid : B = B') (left : HEq l l')
    (center : HEq f f') (back : HEq b b') : four ambient l lm f b bm r = four ambient l' lm' f' b' bm' r := by
  cases p
  cases mid
  cases left
  cases center
  cases back
  rfl

/-- The full moving four-column pullback compression. The first and
    middle columns move through the original pullback and denominator;
    the actual exterior columns and second apex stay fixed. -/
def timed : Word (Column.marking ambient n) (initial coarse ambient input) (terminal coarse ambient input) :=
  four ambient (leftEdge coarse strong ambient keep cancelRight data covers input time)
    (fun i => keep _ (leftStrong coarse strong ambient keep cancelRight data covers input time i))
    (center coarse strong ambient keep cancelRight cancelLeft data covers input time)
    (backwardEdge coarse strong ambient keep cancelRight cancelLeft data input time)
    (fun i => keep _ (backwardStrong coarse strong ambient keep cancelRight cancelLeft data input time i))
    (rightEdge coarse strong ambient keep cancelRight cancelLeft data input)

theorem timed_strong : strongBackwards ambient (V := strong.weak)
    (timed coarse strong ambient keep cancelRight cancelLeft data covers input time) :=
  ⟨leftStrong coarse strong ambient keep cancelRight data covers input time, ⟨backwardStrong coarse strong ambient keep cancelRight cancelLeft data input time, trivial⟩⟩

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column ambient n} (word : Word (Column.marking ambient n) A B) :=
  word.map (Column.marking ambient m) (Column.restrictFunctor ambient shape) (fun _ mark => Column.restrict_marked shape mark)

theorem timed_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    restriction ambient shape (timed coarse strong ambient keep cancelRight cancelLeft data covers input time) =
      timed coarse strong ambient keep cancelRight cancelLeft data covers (input.restrict shape) (shape.comp time) := rfl

private abbrev firstZero : movedFirst coarse strong ambient keep cancelRight data covers input (Nerve.constantTime n false) =
    Column.mapColumn ambient (joint coarse strong data covers).apex (jointKeep coarse strong ambient keep cancelRight data covers) input :=
  Column.ext (Nerve.homotopy_zero (pullbackToFirst coarse strong data covers) input.diagram)
private abbrev firstOne : movedFirst coarse strong ambient keep cancelRight data covers input (Nerve.constantTime n true) =
    Column.mapColumn ambient (first coarse strong data).apex (firstKeep coarse strong ambient keep cancelRight data) input :=
  Column.ext (Nerve.homotopy_one (pullbackToFirst coarse strong data covers) input.diagram)
private abbrev middleZero : movedMiddle coarse strong ambient keep cancelRight cancelLeft data input (Nerve.constantTime n false) =
    tip coarse strong ambient keep cancelRight cancelLeft data input :=
  Column.ext (Nerve.homotopy_zero (next coarse strong data).cover input.diagram)
private abbrev middleOne : movedMiddle coarse strong ambient keep cancelRight cancelLeft data input (Nerve.constantTime n true) =
    Column.mapColumn ambient (middle coarse) (middleMarked coarse strong ambient keep cancelRight cancelLeft data) input :=
  Column.ext (Nerve.homotopy_one (next coarse strong data).cover input.diagram)

private abbrev jointCap := coverColumn strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient keep cancelRight
  (fun _ h => h.1) input (joint coarse strong data covers)
private abbrev jointAcross : Column.Hom
    (Column.mapColumn ambient (joint coarse strong data covers).apex (jointKeep coarse strong ambient keep cancelRight data covers) input)
    (tip coarse strong ambient keep cancelRight cancelLeft data input) :=
  ⟨fun i => (pullbackToNext coarse strong data covers).component (input.diagram.obj i),
    fun arrow => (pullbackToNext coarse strong data covers).natural (input.diagram.map arrow)⟩
private abbrev firstAcross := exitColumn strong (incoming coarse) (middle coarse) (K coarse ambient) ambient keep cancelRight
  (fun _ h => h.1) (middleMarked coarse strong ambient keep cancelRight cancelLeft data) input (first coarse strong data)
private abbrev nextCap := coverColumn strong (middle coarse) (outgoing coarse) (K coarse ambient) ambient keep cancelRight
  (middleMarked coarse strong ambient keep cancelRight cancelLeft data) input (next coarse strong data)

private theorem reads_zero : timed coarse strong ambient keep cancelRight cancelLeft data covers input (Nerve.constantTime n false) =
    four ambient (jointCap coarse strong ambient keep cancelRight data covers input)
      (fun i => keep _ ((joint coarse strong data covers).strong (input.diagram.obj i)))
      (jointAcross coarse strong ambient keep cancelRight cancelLeft data covers input)
      (Column.identity (tip coarse strong ambient keep cancelRight cancelLeft data input)) ((Column.marking ambient n).identity _)
      (rightEdge coarse strong ambient keep cancelRight cancelLeft data input) := by
  refine fourEq ambient _ _ _ _ _ _ _ _ _ _ _ (firstZero coarse strong ambient keep cancelRight data covers input)
    (middleZero coarse strong ambient keep cancelRight cancelLeft data input) ?_ ?_ ?_
  · exact Column.hom_heq (firstZero coarse strong ambient keep cancelRight data covers input) rfl (fun _ => HEq.rfl)
  · exact Column.hom_heq (firstZero coarse strong ambient keep cancelRight data covers input)
      (middleZero coarse strong ambient keep cancelRight cancelLeft data input) (fun _ => HEq.rfl)
  · exact Column.hom_heq rfl (middleZero coarse strong ambient keep cancelRight cancelLeft data input) (fun _ => HEq.rfl)

theorem timed_one : timed coarse strong ambient keep cancelRight cancelLeft data covers input (Nerve.constantTime n true) =
    CoarseFusionColumns.concatenated coarse strong ambient keep cancelRight cancelLeft data input := by
  refine fourEq ambient _ _ _ _ _ _ _ _ _ _ _ (firstOne coarse strong ambient keep cancelRight data covers input)
    (middleOne coarse strong ambient keep cancelRight cancelLeft data input) ?_ ?_ ?_
  · exact Column.hom_heq (firstOne coarse strong ambient keep cancelRight data covers input) rfl (fun _ => heq_of_eq (C.id_then _))
  · exact Column.hom_heq (firstOne coarse strong ambient keep cancelRight data covers input)
      (middleOne coarse strong ambient keep cancelRight cancelLeft data input) (fun _ => HEq.rfl)
  · exact Column.hom_heq rfl (middleOne coarse strong ambient keep cancelRight cancelLeft data input) (fun _ => HEq.rfl)


private theorem zero_reduces {T : Column ambient n} (suffix : Word (Column.marking ambient n) (terminal coarse ambient input) T) :
    Word.Steps ((timed coarse strong ambient keep cancelRight cancelLeft data covers input (Nerve.constantTime n false)).append suffix)
      ((MovingRoofComparisons.word strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient
        keep cancelRight (fun _ h => h.1) (fun _ h => h.2) input (joint coarse strong data covers)).append suffix) := by
  rw [reads_zero]
  exact .more (.inside _ (.inside _ (.drop .backward _))) (.single (.inside _ (.fuse _ _ suffix)))


/-- The compression's first face is the reduced chosen pullback roof,
    before inserting either side of this block into a larger frame. -/
theorem timed_zero : Word.reduce (timed coarse strong ambient keep cancelRight cancelLeft data covers input
    (Nerve.constantTime n false)) =
    Word.reduce (MovingRoofComparisons.word strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient
      keep cancelRight (fun _ h => h.1) (fun _ h => h.2) input (joint coarse strong data covers)) := by
  have reduces := Word.reduce_eq_of_steps (zero_reduces coarse strong ambient keep cancelRight cancelLeft data covers input
    (Word.nil (M := Column.marking ambient n) (terminal coarse ambient input)))
  exact (congrArg Word.reduce (Word.append_nil _)).symm.trans (reduces.trans (congrArg Word.reduce (Word.append_nil _)))

end Timed

variable (X Y : C.Obj)
private abbrev frame := @MovingRoofComparisons.framedWord (Pairs coarse) C strong (incoming coarse) (outgoing coarse)
  (K coarse ambient) ambient (fun _ h => h.1) (fun _ h => h.2) X Y

/-- Pullback contraction of two consecutive chosen strong reversals,
    in the actual framings over arbitrary original vertical ordinals. -/
def compression : Simplicial.Homotopy
    (CoarseFusionComparison.rendered coarse strong ambient keep cancelRight X Y (joint coarse strong data covers))
    (CoarseFusionColumns.concatenationMap coarse strong ambient keep cancelRight cancelLeft data X Y) where
  value c time := ⟨Word.reduce (frame coarse strong ambient X Y c
      (timed coarse strong ambient keep cancelRight cancelLeft data covers c.core time)),
    HorizontalReplacement.reduce_strong ambient strong _
      (MovingRoofComparisons.framedStrong strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient
        (fun _ h => h.1) (fun _ h => h.2) X Y c
        (timed_strong coarse strong ambient keep cancelRight cancelLeft data covers c.core time))⟩
  zero c := Subtype.ext (Word.reduce_eq_of_steps
    ((zero_reduces coarse strong ambient keep cancelRight cancelLeft data covers c.core c.following).append_left c.preceding))
  one c := Subtype.ext (congrArg (fun w => Word.reduce (frame coarse strong ambient X Y c w))
    (timed_one coarse strong ambient keep cancelRight cancelLeft data covers c.core))
  natural shape c time := Subtype.ext <| by
    let w := timed coarse strong ambient keep cancelRight cancelLeft data covers c.core time
    have draw := MovingRoofComparisons.framed_restrict strong (incoming coarse) (outgoing coarse) (K coarse ambient)
      ambient (fun _ h => h.1) (fun _ h => h.2) X Y shape c w
    exact (congrArg Word.reduce draw).symm.trans (restrict_word ambient shape (frame coarse strong ambient X Y c w)).symm

include covers in
/-- Literal backward fusion of a pair of coarse arrows agrees with
    horizontal expansion through the chosen strong replacements. -/
theorem expandedFusion
    (keepsCoarse : ∀ {A B} (f : C.Hom A B), strong.weak f → coarse.weak f) :
    Zigzag (CoarseFusionComparison.rendered coarse strong ambient keep cancelRight X Y
      (CoarseFusionComparison.directFamily coarse strong data))
      (CoarseFusionColumns.concatenationMap coarse strong ambient keep cancelRight cancelLeft data X Y) :=
  .trans (CoarseFusionComparison.fusionComparison coarse strong ambient keepsCoarse keep cancelRight data covers X Y)
    (.forward (compression coarse strong ambient keep cancelRight cancelLeft data covers X Y))

end
end SyntacticCwF.Hammock.CoarseFusionCompression
