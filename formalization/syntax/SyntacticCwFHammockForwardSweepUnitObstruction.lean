import SyntacticCwFHammockBackwardQuotientSweep

namespace SyntacticCwF.Hammock.ForwardSweepUnitObstruction

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open WholeForwardSweep

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V W : Marking C)
  (wide : ∀ {a b} (f : C.Hom a b), W.weak f)
  (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (ForwardFactorSweep.squares V W).weak q →
      V.weak (F.selected.map q)) (X : C.Obj)

private abbrev E := Column.constant V 0 X
private abbrev empty : (rawMappingSpace V X X).grade 0 := Word.nil (M := Column.marking V 0) (E V X)
private abbrev identityWord : (rawMappingSpace V X X).grade 0 :=
  .cons .forward (Edge.identity (Column.marking V 0) .forward (E V X)) (empty V X)

private abbrev arrow : (UnrestrictedArrowSquares.category W).Obj :=
  ⟨X, X, C.id X, wide (C.id X)⟩

private abbrev normalExpanded :=
  (expanded V W wide F keeps X X).thenMap (horizontal V X X).include_

/-- A chosen identity factor with a distinct actual apex expands to
    a reduced two-letter roof. The empty word still reduces empty. -/
theorem identity_length
    (distinct : F.selected.obj (arrow W wide X) ≠ X) :
    ((normalExpanded V W wide F keeps X).apply (identityWord V X)).val.length = 2 := by
  let w := expand V W wide F keeps (identityWord V X)
  have reduced : w.IsReduced := by
    unfold w
    simp only [expand, ForwardFactorSweep.roof, Word.append]
    refine (Word.isReduced_iff _).mpr ⟨?_, ?_⟩
    · refine ⟨?_, trivial, trivial⟩
      intro mismatch
      cases mismatch
    · intro unit
      rcases unit with first | second | none
      · exact distinct ((congrArg (fun c : Column V 0 => c.diagram.obj 0) first.1).symm)
      · exact distinct (congrArg (fun c : Column V 0 => c.diagram.obj 0) second.1)
      · exact none
  have result := Word.reduce_reduced (⟨w, reduced⟩ : Grade V 0 X X)
  exact congrArg (fun word : Grade V 0 X X => word.val.length) result

/-- Functorial marked factors alone do not make the expansion
    respect the forward identity deletion strictly. -/
theorem no_strict_descent
    (distinct : F.selected.obj (arrow W wide X) ≠ X) :
    ¬ ∃ map : Simplicial.Map (mappingSpace V X X) (mappingSpace V X X),
      (normalization V X X).thenMap map = normalExpanded V W wide F keeps X := by
  intro existsMap
  have respects : RespectsReduction V X X (normalExpanded V W wide F keeps X) := (normalization_universal V X X (normalExpanded V W wide F keeps X)).mpr existsMap
  have equal := respects (n := 0) (first := identityWord V X) (next := empty V X) (.drop .forward _)
  have lengths := congrArg (fun word : Grade V 0 X X => word.val.length) equal
  have emptyLength : ((normalExpanded V W wide F keeps X).apply (empty V X)).val.length = 0 :=
    congrArg (fun word : Grade V 0 X X => word.val.length)
      (Word.reduce_reduced (Word.Reduced.identity (M := Column.marking V 0) (E V X)))
  exact (by decide : (2 : Nat) ≠ 0)
    ((identity_length V W wide F keeps X distinct).symm.trans (lengths.trans emptyLength))

/-- A concrete small case in which every arrow is originally marked. -/
def two : SortCategory.{0,0} where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then f := (Subsingleton.elim () f)
  then_id f := (Subsingleton.elim () f)
  assoc _ _ _ := rfl

def marked : Marking two := ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

private def constant : RoofLocalization.Functor (UnrestrictedArrowSquares.category marked) two where
  obj _ := false
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def transform {P Q : RoofLocalization.Functor (UnrestrictedArrowSquares.category marked) two} :
    Transformation P Q where
  component _ := ()
  natural _ := rfl

/-- The identity through the other isomorphic object meets every
    functorial square and original marking premise of the sweep. -/
def chosen : MovingRoofs.Replacement marked marked where
  selected := constant
  cover := transform
  exit := transform
  graph := transform
  coverMarked _ := trivial
  exitMarked _ := trivial
  graph_cover a := Subsingleton.elim () a.value
  graph_exit _ := rfl

/-- Even with all arrows originally marked, the canonical sweep
    endpoint for this lawful choice cannot be a strict map on fully
    reduced words. -/
theorem concrete_no_strict_descent :
    ¬ ∃ map : Simplicial.Map (mappingSpace marked true true) (mappingSpace marked true true),
      (normalization marked true true).thenMap map =
        normalExpanded marked marked (fun _ => trivial) chosen (fun _ _ => trivial) true :=
  no_strict_descent marked marked (fun _ => trivial) chosen (fun _ _ => trivial) true (by change false ≠ true; decide)

end
end SyntacticCwF.Hammock.ForwardSweepUnitObstruction
