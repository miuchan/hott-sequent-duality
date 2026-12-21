import SyntacticCwFHammockCoarseFusionComparison

namespace SyntacticCwF.Hammock.CoarseFusionColumns

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open CoarseBackwardFusion (Pair Square firstArrow nextArrow firstRoof nextRoof)
open CoarseFusionComparison (incoming outgoing exteriorMarks)
open MovingRoofs (Replacement)
open HorizontalReplacement (strongBackwards)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (coarse strong ambient : Marking C)
  (keep : ∀ {A B} (f : C.Hom A B), strong.weak f → ambient.weak f)
  (cancelRight : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak g →
    ambient.weak (C.thenDo f g) → ambient.weak f)
  (cancelLeft : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak f →
    ambient.weak (C.thenDo f g) → ambient.weak g)
  (data : Replacement strong coarse)

private abbrev Pairs := CoarseBackwardFusion.category coarse
private abbrev K := exteriorMarks coarse ambient

def middle : Functor (Pairs coarse) C where
  obj p := p.middle
  map f := f.middle
  map_id _ := rfl
  map_comp _ _ := rfl

private def firstApex : Functor (Pairs coarse) C := (firstArrow coarse).comp data.selected
private def nextApex : Functor (Pairs coarse) C := (nextArrow coarse).comp data.selected

def firstFamily : MovingRoofComparisons.Family strong (incoming coarse) (middle coarse) where
  apex := firstApex coarse strong data
  cover := ⟨fun p => data.cover.component ((firstArrow coarse).obj p), fun f => data.cover.natural ((firstArrow coarse).map f)⟩
  exit := ⟨fun p => data.exit.component ((firstArrow coarse).obj p), fun f => data.exit.natural ((firstArrow coarse).map f)⟩
  strong p := data.coverMarked ((firstArrow coarse).obj p)

def nextFamily : MovingRoofComparisons.Family strong (middle coarse) (outgoing coarse) where
  apex := nextApex coarse strong data
  cover := ⟨fun p => data.cover.component ((nextArrow coarse).obj p), fun f => data.cover.natural ((nextArrow coarse).map f)⟩
  exit := ⟨fun p => data.exit.component ((nextArrow coarse).obj p), fun f => data.exit.natural ((nextArrow coarse).map f)⟩
  strong p := data.coverMarked ((nextArrow coarse).obj p)

include strong keep cancelRight cancelLeft data in
/-- Saturation of the two exterior changes already forces saturation of
    the middle column: the actual selected returns are strong, and both
    cancellation directions apply to the first reversal's strict squares. -/
theorem middleMarked {a b : (Pairs coarse).Obj} (f : (Pairs coarse).Hom a b) (h : (K coarse ambient).weak f) :
    ambient.weak ((middle coarse).map f) := by
  let roof := firstFamily coarse strong data
  have left : ambient.weak (C.thenDo (roof.apex.map f) (roof.cover.component b)) :=
    (roof.cover.natural f).symm ▸ ambient.compose (keep _ (roof.strong a)) h.1
  have apex := cancelRight (roof.apex.map f) (roof.cover.component b) (keep _ (roof.strong b)) left
  have both : ambient.weak (C.thenDo (roof.exit.component a) ((middle coarse).map f)) :=
    roof.exit.natural f ▸ ambient.compose apex (keep _ (data.exitMarked ((firstArrow coarse).obj b)))
  exact cancelLeft (roof.exit.component a) ((middle coarse).map f)
    (keep _ (data.exitMarked ((firstArrow coarse).obj a))) both

variable {n : Nat} (input : Column (K coarse ambient) n)

private abbrev firstWord := MovingRoofComparisons.word strong (incoming coarse) (middle coarse) (K coarse ambient) ambient
  keep cancelRight (fun _ h => h.1) (middleMarked coarse strong ambient keep cancelRight cancelLeft data) input
  (firstFamily coarse strong data)

private abbrev nextWord := MovingRoofComparisons.word strong (middle coarse) (outgoing coarse) (K coarse ambient) ambient
  keep cancelRight (middleMarked coarse strong ambient keep cancelRight cancelLeft data) (fun _ h => h.2) input
  (nextFamily coarse strong data)

/-- The literal four columns of the two chosen reversals, prior to any
    reduction and with both original exterior columns still moving. -/
def concatenated := (firstWord coarse strong ambient keep cancelRight cancelLeft data input).append
  (nextWord coarse strong ambient keep cancelRight cancelLeft data input)

theorem concatenated_strong : strongBackwards ambient (V := strong.weak)
    (concatenated coarse strong ambient keep cancelRight cancelLeft data input) :=
  HorizontalReplacement.append_strong ambient strong _ _
    ⟨fun i => (firstFamily coarse strong data).strong (input.diagram.obj i), trivial⟩
    ⟨fun i => (nextFamily coarse strong data).strong (input.diagram.obj i), trivial⟩

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column ambient n} (w : Word (Column.marking ambient n) A B) :=
  w.map (Column.marking ambient m) (Column.restrictFunctor ambient shape) (fun _ mark => Column.restrict_marked shape mark)

theorem concatenated_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    restriction ambient shape (concatenated coarse strong ambient keep cancelRight cancelLeft data input) =
      concatenated coarse strong ambient keep cancelRight cancelLeft data (input.restrict shape) :=
  Word.map_append (Column.marking ambient m) (Column.restrictFunctor ambient shape)
    (fun _ mark => Column.restrict_marked shape mark) _ _

variable (X Y : C.Obj)
private abbrev frame := @MovingRoofComparisons.framedWord (Pairs coarse) C strong (incoming coarse) (outgoing coarse)
  (K coarse ambient) ambient (fun _ h => h.1) (fun _ h => h.2) X Y

/-- Draw the actual raw concatenation of the two original chosen
    reversals in an arbitrary moving frame, then normalize it. -/
def concatenationMap : Simplicial.Map (CoarseFusionComparison.movingContexts coarse strong ambient X Y)
    (HorizontalReplacement.horizontalSubcomplex ambient strong X Y).domain where
  apply c := ⟨Word.reduce (frame coarse strong ambient X Y c
      (concatenated coarse strong ambient keep cancelRight cancelLeft data c.core)),
    HorizontalReplacement.reduce_strong ambient strong _
      (MovingRoofComparisons.framedStrong strong (incoming coarse) (outgoing coarse) (K coarse ambient) ambient
        (fun _ h => h.1) (fun _ h => h.2) X Y c
        (concatenated_strong coarse strong ambient keep cancelRight cancelLeft data c.core))⟩
  natural shape c := Subtype.ext <| by
    let w := concatenated coarse strong ambient keep cancelRight cancelLeft data c.core
    have draw := MovingRoofComparisons.framed_restrict strong (incoming coarse) (outgoing coarse) (K coarse ambient)
      ambient (fun _ h => h.1) (fun _ h => h.2) X Y shape c w
    have reads := concatenated_restrict coarse strong ambient keep cancelRight cancelLeft data c.core shape
    exact (congrArg (fun word => Word.reduce (frame coarse strong ambient X Y
        ((CoarseFusionComparison.movingContexts coarse strong ambient X Y).restrict shape c) word)) reads.symm).trans
      ((congrArg Word.reduce draw).symm.trans (restrict_word ambient shape (frame coarse strong ambient X Y c w)).symm)

end
end SyntacticCwF.Hammock.CoarseFusionColumns
