import CubicalSignatureNativeFixedSpanForwardFusion
import SyntacticCwFHammockMovingFourColumns

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanMovingFusionHammocks

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeFixedSpanMovingRoofReplacement (Arrows replacement action_marked)
open SignatureNativeFixedSpanForwardFusion (Pairs pairMarks firstArrow secondArrow fusedArrow apexFunctor move_marked
  firstLeg secondLeg first_marked first_natural second_natural single single_marked single_natural)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.LocalizedEquivalence (compose precomp)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory (Zigzag)
open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.MovingFourColumns (Station Shift Row Motion view)

universe u
noncomputable section

variable {K : Context.{u}} (ends : Bool → Model K)

private abbrev C := category ends
private abbrev V := originalMarks ends
private abbrev mark := pairMarks ends

/-- Actual source, shared middle, and target of a moving pair. -/
def source : Station (mark ends) (V ends) where
  family := ⟨fun p => p.outgoing, fun s => s.outgoing, fun _ => rfl, fun _ _ => rfl⟩
  keeps _ h := h.1

def middle : Station (mark ends) (V ends) where
  family := ⟨fun p => p.middle, fun s => s.middle, fun _ => rfl, fun _ _ => rfl⟩
  keeps _ h := h.2.1

def target : Station (mark ends) (V ends) where
  family := ⟨fun p => p.incoming, fun s => s.incoming, fun _ => rfl, fun _ _ => rfl⟩
  keeps _ h := h.2.2

private def selected (f : Functor (Pairs ends) (Arrows ends))
    (keeps : ∀ {a b} (s : (Pairs ends).Hom a b), (mark ends).weak s →
      (V ends).weak (f.map s).source ∧ (V ends).weak (f.map s).target) :
    Station (mark ends) (V ends) where
  family := f.comp (replacement ends).selected
  keeps s h := action_marked (f.map s) (keeps s h).1 (keeps s h).2

private abbrev leftSelected := selected ends (firstArrow ends) (fun _ h => ⟨h.1, h.2.1⟩)
private abbrev rightSelected := selected ends (secondArrow ends) (fun _ h => ⟨h.2.1, h.2.2⟩)

private def common : Station (mark ends) (V ends) where
  family := apexFunctor ends
  keeps := move_marked

private def firstTo : Shift (common ends) (leftSelected ends) where
  move := ⟨fun p => firstLeg p.next p.first, first_natural⟩
  marked p := first_marked p.next p.first

private def secondTo : Transformation (common ends).family (rightSelected ends).family :=
  ⟨fun p => secondLeg p.next p.first, second_natural⟩

private abbrev leftCap : Transformation (leftSelected ends).family (source ends).family :=
  precomp (firstArrow ends) (replacement ends).exit

private abbrev leftRead : Transformation (leftSelected ends).family (middle ends).family :=
  precomp (firstArrow ends) (replacement ends).cover

private abbrev rightCap : Transformation (rightSelected ends).family (middle ends).family :=
  precomp (secondArrow ends) (replacement ends).exit

private abbrev rightRead : Transformation (rightSelected ends).family (target ends).family :=
  precomp (secondArrow ends) (replacement ends).cover

private def rightShift : Shift (rightSelected ends) (middle ends) :=
  ⟨rightCap ends, fun p => (replacement ends).exitMarked ((secondArrow ends).obj p)⟩

private abbrev commonLeft : Transformation (common ends).family (source ends).family :=
  compose (firstTo ends).move (leftCap ends)

/-- The actual first marked common refinement with the padding at the
    right chosen path. -/
def commonRow : Row (source ends) (target ends) where
  first := common ends
  seam := rightSelected ends
  last := rightSelected ends
  enter := commonLeft ends
  across := secondTo ends
  guard := (MovingFourColumns.stationary (rightSelected ends)).move
  leave := rightRead ends
  enterMarked p := (V ends).compose ((firstTo ends).marked p) ((replacement ends).exitMarked ((firstArrow ends).obj p))
  guardMarked p := (MovingFourColumns.stationary (rightSelected ends)).marked p

/-- The literal two expanded forward roofs, still with their original
    intermediate vertex. -/
def pairedRow : Row (source ends) (target ends) where
  first := leftSelected ends
  seam := middle ends
  last := rightSelected ends
  enter := leftCap ends
  across := leftRead ends
  guard := rightCap ends
  leave := rightRead ends
  enterMarked p := (replacement ends).exitMarked ((firstArrow ends).obj p)
  guardMarked p := (replacement ends).exitMarked ((secondArrow ends).obj p)

/-- Exact moving comparison to the juxtaposition of the two old
    forward replacements. The only crossing maps are the original
    marked first-leg refinement, right denominator, and identity. -/
def toPair : Motion (source ends) (target ends) (commonRow ends) (pairedRow ends) where
  first := firstTo ends
  seam := rightShift ends
  last := MovingFourColumns.stationary (rightSelected ends)
  enter _ := rfl
  across p := SignatureNativeFixedSpanForwardFusion.middle p.next p.first
  guard _ := rfl
  leave p := (C ends).id_then ((rightRead ends).component p)

section Readbacks

open MovingFourColumns (read padded roofWord)

variable {n : Nat} (input : Column (mark ends) n)

/-- The selected left forward replacement in the original moving
    column. -/
def firstRoof : Word (Column.marking (V ends) n) (view (source ends) input) (view (middle ends) input) :=
  roofWord input (leftCap ends) (fun p => (replacement ends).exitMarked ((firstArrow ends).obj p)) (leftRead ends)

/-- The selected right forward replacement in the original moving
    column. -/
def secondRoof : Word (Column.marking (V ends) n) (view (middle ends) input) (view (target ends) input) :=
  roofWord input (rightCap ends) (fun p => (replacement ends).exitMarked ((secondArrow ends).obj p)) (rightRead ends)

/-- The actual common two-leg refinement of the moving pair. -/
def commonRoof : Word (Column.marking (V ends) n) (view (source ends) input) (view (target ends) input) :=
  roofWord input (commonLeft ends) (commonRow ends).enterMarked (compose (secondTo ends) (rightRead ends))

theorem common_read :
    Word.reduce (read input (commonRow ends)) = Word.reduce (commonRoof ends input) :=
  MovingFourColumns.padded_reduce input (common ends) (rightSelected ends) (commonLeft ends)
    (commonRow ends).enterMarked (secondTo ends) (rightRead ends)

theorem paired_read :
    read input (pairedRow ends) = (firstRoof ends input).append (secondRoof ends input) := rfl

end Readbacks

section Fused

open MovingFourColumns (read padded doubled roofWord)

private abbrev fusedSelected := selected ends (fusedArrow ends) (fun _ h => ⟨h.1, h.2.2⟩)
private abbrev fusedCap : Transformation (fusedSelected ends).family (source ends).family :=
  precomp (fusedArrow ends) (replacement ends).exit
private abbrev fusedRead : Transformation (fusedSelected ends).family (target ends).family :=
  precomp (fusedArrow ends) (replacement ends).cover

private def singleTo : Shift (common ends) (fusedSelected ends) where
  move := ⟨fun p => single p.next p.first, single_natural⟩
  marked p := single_marked p.next p.first

/-- The same common roof padded at the chosen single composite path. -/
def pivotRow : Row (source ends) (target ends) :=
  padded (common ends) (fusedSelected ends) (commonLeft ends) (commonRow ends).enterMarked
    (singleTo ends).move (fusedRead ends)

/-- The actual single selected composite roof with two literal unit
    columns that disappear under reduction. -/
def fusedRow : Row (source ends) (target ends) :=
  doubled (fusedSelected ends) (fusedCap ends) (fun p => (replacement ends).exitMarked ((fusedArrow ends).obj p))
    (fusedRead ends)

/-- The other original marked motion is from the same common square
    to the selected actual image of the fused original forward arrow. -/
def toSingle : Motion (source ends) (target ends) (pivotRow ends) (fusedRow ends) where
  first := singleTo ends
  seam := MovingFourColumns.stationary (fusedSelected ends)
  last := MovingFourColumns.stationary (fusedSelected ends)
  enter p := SignatureNativeFixedSpanForwardFusion.source p.next p.first
  across _ := rfl
  guard _ := rfl
  leave p := (C ends).id_then ((fusedRead ends).component p)

private theorem transformationExt {F G : Functor (Pairs ends) (C ends)}
    {a b : Transformation F G} (same : ∀ i, a.component i = b.component i) : a = b := by
  cases a
  cases b
  cases funext same
  rfl

private theorem sameOutput :
    compose (singleTo ends).move (fusedRead ends) = compose (secondTo ends) (rightRead ends) :=
  transformationExt ends (fun p => SignatureNativeFixedSpanForwardFusion.target p.next p.first)

/-- The pivot and the pair comparison use exactly the same normalized
    common roof on arbitrary moving columns. -/
theorem pivot_read {n : Nat} (input : Column (mark ends) n) :
    Word.reduce (read input (pivotRow ends)) = Word.reduce (commonRoof ends input) :=
  (MovingFourColumns.padded_reduce input (common ends) (fusedSelected ends) (commonLeft ends)
    (commonRow ends).enterMarked (singleTo ends).move (fusedRead ends)).trans
    (congrArg (fun right => Word.reduce (roofWord input (commonLeft ends) (commonRow ends).enterMarked right))
      (sameOutput ends))

/-- The actual chosen roof of the strictly fused old arrow. -/
def fusedRoof {n : Nat} (input : Column (mark ends) n) :
    Word (Column.marking (V ends) n) (view (source ends) input) (view (target ends) input) :=
  roofWord input (fusedCap ends) (fun p => (replacement ends).exitMarked ((fusedArrow ends).obj p)) (fusedRead ends)

theorem fused_read {n : Nat} (input : Column (mark ends) n) :
    Word.reduce (read input (fusedRow ends)) = Word.reduce (fusedRoof ends input) :=
  MovingFourColumns.doubled_reduce input (fusedSelected ends) (fusedCap ends)
    (fun p => (replacement ends).exitMarked ((fusedArrow ends).obj p)) (fusedRead ends)

end Fused

variable (X Z : ReedySpan ends)

/-- The actual comparison in every simplicial degree of an arbitrary
    originally marked exterior frame for a moving pair. -/
def pairedHomotopy :
    Simplicial.Homotopy (MovingFourColumns.framedRead X Z (commonRow ends))
      (MovingFourColumns.framedRead X Z (pairedRow ends)) :=
  MovingFourColumns.framedHomotopy (toPair ends) X Z

/-- The other actual comparison in every original exterior grade. -/
def singleHomotopy :
    Simplicial.Homotopy (MovingFourColumns.framedRead X Z (pivotRow ends))
      (MovingFourColumns.framedRead X Z (fusedRow ends)) :=
  MovingFourColumns.framedHomotopy (toSingle ends) X Z

theorem common_pivot :
    MovingFourColumns.framedRead X Z (commonRow ends) = MovingFourColumns.framedRead X Z (pivotRow ends) :=
  MovingFourColumns.framedRead_congr X Z (commonRow ends) (pivotRow ends)
    (fun input => (common_read ends input).trans (pivot_read ends input).symm)

/-- All-grade forward-fusion coherence in the original unsaturated
    mapping space. Both timed transitions preserve the actual
    original marks in arbitrary moving exterior frames. -/
theorem fusionZigzag :
    Zigzag (MovingFourColumns.framedRead X Z (pairedRow ends))
      (MovingFourColumns.framedRead X Z (fusedRow ends)) :=
  .trans (.backward (pairedHomotopy ends X Z))
    (.forward ((common_pivot ends X Z).symm ▸ singleHomotopy ends X Z))

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanMovingFusionHammocks
