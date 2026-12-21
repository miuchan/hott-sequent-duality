import CubicalSignatureNativeVaryingArrowReplacement
import SyntacticCwFHammockMappingSpaces

namespace NatCubical.Glue.Sections.SignatureNativeVaryingColumnReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SyntacticCwF.Hammock
open SignatureNativeVaryingArrowReplacement
  (Inputs middle left right sectionOf left_marked right_marked section_coarse section_left section_right middle_map_marked)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.lineMarks ends
private abbrev original := lineMarks ends

variable {n : Nat} {X Y : Column (coarse ends) n}
  (f : Column.Hom X Y) (mark : (Column.marking (coarse ends) n).weak f)

/-- The full marked backward transformation gives a single diagram
of earlier-marked arrows. It includes every original vertical square. -/
def diagram : Functor (Nerve.ordinal n) (Inputs ends) where
  obj i := ⟨X.diagram.obj i, Y.diagram.obj i, f.component i, mark i⟩
  map move := ⟨X.diagram.map move, Y.diagram.map move, X.marked move, Y.marked move, (f.natural move).symm⟩
  map_id i := by
    have source := X.diagram.map_id i
    have target := Y.diagram.map_id i
    apply square_ext source target
  map_comp first next := square_ext (X.diagram.map_comp first next) (Y.diagram.map_comp first next)
where
  square_ext {a b : (Inputs ends).Obj} {first next : (Inputs ends).Hom a b}
      (source : first.source = next.source) (target : first.target = next.target) : first = next := by
    cases first
    cases next
    cases source
    cases target
    rfl

variable (fills : RelativeEndpointFills ends)

/-- Replace a whole horizontal weak column in one functorial
construction. The middle remains a genuine coarse-marked column. -/
def replacement : Column (coarse ends) n where
  diagram := (diagram ends f mark).comp (middle fills)
  marked move := middle_map_marked fills ((diagram ends f mark).map move)

def back : Column.Hom (replacement ends f mark fills) X where
  component i := (left fills).component ((diagram ends f mark).obj i)
  natural move := (left fills).natural ((diagram ends f mark).map move)

def advance : Column.Hom (replacement ends f mark fills) Y where
  component i := (right fills).component ((diagram ends f mark).obj i)
  natural move := (right fills).natural ((diagram ends f mark).map move)

def graph : Column.Hom X (replacement ends f mark fills) where
  component i := (sectionOf fills).component ((diagram ends f mark).obj i)
  natural move := (sectionOf fills).natural ((diagram ends f mark).map move)

theorem back_original (i : Fin (n+1)) :
    (original ends).weak ((back ends f mark fills).component i) :=
  left_marked fills _

theorem advance_original (i : Fin (n+1)) :
    (original ends).weak ((advance ends f mark fills).component i) :=
  right_marked fills _

theorem graph_coarse : (Column.marking (coarse ends) n).weak (graph ends f mark fills) :=
  fun i => section_coarse fills ((diagram ends f mark).obj i)

theorem graph_back :
    Column.thenDo (graph ends f mark fills) (back ends f mark fills) = Column.identity X :=
  Column.hom_ext fun i => section_left fills ((diagram ends f mark).obj i)

theorem graph_advance :
    Column.thenDo (graph ends f mark fills) (advance ends f mark fills) = f :=
  Column.hom_ext fun i => section_right fills ((diagram ends f mark).obj i)

/-- Read a weak backward column as two genuine horizontal arrows,
whose backward leg is originally marked at every row. -/
def word : Word (Column.marking (coarse ends) n) Y X :=
  .cons .backward ⟨advance ends f mark fills, fun i => (advance_original ends f mark fills i).1⟩
    (.cons .forward (back ends f mark fills) (Word.nil (M := Column.marking (coarse ends) n) X))

variable {m : Nat} (rows : Nerve.OrdinalMap m n)

/-- All row restrictions, including repeated and skipped rows,
preserve the chosen whole column literally. -/
theorem restrict_replacement :
    (replacement ends f mark fills).restrict rows =
      replacement ends (Column.restrictHom f rows) (Column.restrict_marked rows mark) fills :=
  rfl

theorem restrict_word :
    (word ends f mark fills).map (Column.marking (coarse ends) m) (Column.restrictFunctor (coarse ends) rows)
      (fun _ good => Column.restrict_marked rows good) =
      word ends (Column.restrictHom f rows) (Column.restrict_marked rows mark) fills :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeVaryingColumnReplacement
