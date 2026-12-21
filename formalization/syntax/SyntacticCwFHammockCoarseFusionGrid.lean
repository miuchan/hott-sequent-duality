import SyntacticCwFHammockCoarseFusionCompression
import SyntacticCwFHammockIndependentReductionGrid

namespace SyntacticCwF.Hammock.CoarseFusionGrid

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open RoofLocalization (Functor)
open OperationalHypercovers (HypercoverSystem)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open IndependentReductionGrid (ColumnFamily TimedBlock)
open MovingRoofs (Replacement)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} {J : SortCategory.{u,u}} (K : Marking J) (M : Marking C) {X : Simplicial.{u}}

/-- Apply a marked functor to an entire simplicial family of moving
    columns, preserving the original cuts and vertical restrictions. -/
def mapFamily (F : Functor J C) (keeps : ∀ {A B} (f : J.Hom A B), K.weak f → M.weak (F.map f))
    (input : ColumnFamily K X) : ColumnFamily M X where
  read x := Column.mapColumn M F keeps (input.read x)
  natural shape x := by rw [input.natural]; rfl

private theorem dependentHEq {A : Sort _} {B : A → Sort _} (f : (a : A) → B a) {a b : A} (same : a = b) :
    HEq (f a) (f b) := by cases same; rfl

variable (coarse strong ambient : Marking C)
  (keep : ∀ {A B} (f : C.Hom A B), strong.weak f → ambient.weak f)
  (cancelRight : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak g →
    ambient.weak (C.thenDo f g) → ambient.weak f)
  (cancelLeft : ∀ {A B D} (f : C.Hom A B) (g : C.Hom B D), ambient.weak f →
    ambient.weak (C.thenDo f g) → ambient.weak g)
  (data : Replacement strong coarse) (covers : HypercoverSystem (D := C) strong.weak)

private abbrev exterior := CoarseFusionComparison.exteriorMarks coarse ambient
variable (input : ColumnFamily (exterior coarse ambient) X)

abbrev incoming := mapFamily (exterior coarse ambient) ambient (CoarseFusionComparison.incoming coarse) (fun _ h => h.1) input
abbrev outgoing := mapFamily (exterior coarse ambient) ambient (CoarseFusionComparison.outgoing coarse) (fun _ h => h.2) input

/-- Use the exact coarse backward pullback compression as one factor
    in a simultaneous finite grid of independently timed reductions. -/
def compressionBlock : TimedBlock ambient strong X (incoming coarse ambient input) (outgoing coarse ambient input) where
  word x time := CoarseFusionCompression.timed coarse strong ambient keep cancelRight cancelLeft data covers (input.read x) time
  strong x time := CoarseFusionCompression.timed_strong coarse strong ambient keep cancelRight cancelLeft data covers (input.read x) time
  natural shape x time :=
    (dependentHEq (fun column => CoarseFusionCompression.timed coarse strong ambient keep cancelRight cancelLeft
      data covers column (shape.comp time)) (input.natural shape x)).trans
      (heq_of_eq (CoarseFusionCompression.timed_restrict coarse strong ambient keep cancelRight cancelLeft
        data covers (input.read x) time shape).symm)

/-- The first coordinate face recovers the actual strong pullback roof. -/
theorem compression_zero {n : Nat} (x : X.grade n) :
    Word.reduce ((compressionBlock coarse strong ambient keep cancelRight cancelLeft data covers input).word x (Nerve.constantTime n false)) =
      Word.reduce (MovingRoofComparisons.word strong (CoarseFusionComparison.incoming coarse)
        (CoarseFusionComparison.outgoing coarse) (exterior coarse ambient) ambient keep cancelRight
        (fun _ h => h.1) (fun _ h => h.2) (input.read x) (CoarseFusionComparison.compositeFamily coarse strong data covers)) :=
  CoarseFusionCompression.timed_zero coarse strong ambient keep cancelRight cancelLeft data covers (input.read x)

/-- The other coordinate face reads the literal four-column
    concatenation of the separate strong replacements. -/
theorem compression_one {n : Nat} (x : X.grade n) :
    (compressionBlock coarse strong ambient keep cancelRight cancelLeft data covers input).word x (Nerve.constantTime n true) =
      CoarseFusionColumns.concatenated coarse strong ambient keep cancelRight cancelLeft data (input.read x) :=
  CoarseFusionCompression.timed_one coarse strong ambient keep cancelRight cancelLeft data covers (input.read x)

end
end SyntacticCwF.Hammock.CoarseFusionGrid
