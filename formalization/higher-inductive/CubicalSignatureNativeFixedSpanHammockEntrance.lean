import CubicalSignatureNativeFixedSpanReversalPullback
import CubicalSignatureNativeFixedFunctionalRoofReplacement
import SyntacticCwFHammockNarrowLowEntrance

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanHammockEntrance

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanMappingPaths (allWeak Functional)
open SignatureNativeFixedSpanReversalPullback (cartesian)
open SignatureNativeFixedFunctionalRoofReplacement
  (WeakRoof apex cover exit moveApex move_cover move_exit move_id move_comp insert insert_cover insert_exit insert_natural cover_marked)
open SignatureNativeReedySpanMarkedFactor (refinementInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev spans := category ends

def originalMarks : Marking (spans ends) where
  weak := SignatureNativeReedyEndpointSpans.marks ends
  identity := (SignatureNativeReedyEndpointSpans.hypercovers ends).identities
  compose := (SignatureNativeReedyEndpointSpans.hypercovers ends).composition

/-- Both fixed-profile reversal assumptions come from the native
    geometry, including the strict Cartesian lifts of weak squares. -/
def reversals : Reversals.ReversalSystem (allWeak ends) (originalMarks ends).weak Functional where
  contracts := SignatureNativeFixedFunctionalRoofReplacement.reversalContraction
  cartesian := cartesian

variable (X Y : ReedySpan ends)

private abbrev Original := Cocycle.category (originalMarks ends).weak X Y
private abbrev Weak := Cocycle.category (allWeak ends).weak X Y

def widen : Functor (Original ends X Y) (Weak ends X Y) :=
  SignatureMarkedRoofReplacement.includeOriginal (W := originalMarks ends) (V := allWeak ends) (X := X) Y
    (fun _ _ => trivial)

/-- Forget only the functionality proof of the native chosen replacement. -/
def replace : Functor (Weak ends X Y) (Original ends X Y) where
  obj roof := ⟨apex roof, cover roof, exit roof, cover_marked roof⟩
  map move := ⟨moveApex move, move_cover move, move_exit move⟩
  map_id roof := Cocycle.Refinement.ext (originalMarks ends).weak (move_id roof)
  map_comp first next := Cocycle.Refinement.ext (originalMarks ends).weak (move_comp first next).symm

private def weakUnit : Transformation (Nerve.identity (Weak ends X Y)) ((replace ends X Y).comp (widen ends X Y)) where
  component roof := ⟨insert roof, insert_cover roof, insert_exit roof⟩
  natural move := Cocycle.Refinement.ext (allWeak ends).weak (insert_natural move).symm

private def originalUnit : Transformation (Nerve.identity (Original ends X Y)) ((widen ends X Y).comp (replace ends X Y)) where
  component roof := ⟨insert ((widen ends X Y).obj roof), insert_cover ((widen ends X Y).obj roof),
    insert_exit ((widen ends X Y).obj roof)⟩
  natural move := Cocycle.Refinement.ext (originalMarks ends).weak (insert_natural ((widen ends X Y).map move)).symm

/-- Widening neither discards any strict refinement nor changes the
    homotopy type of the original full roof nerve. -/
def widenInverse : Inverse (nativeRealization.nerveFunctor.map (widen ends X Y)) :=
  let eval := nativeRealization
  let original := widen ends X Y
  let back := replace ends X Y
  ⟨eval.nerveFunctor.map back,
    (eval.nerveFunctor.map_comp original back).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (originalUnit ends X Y)))).symm.trans (eval.nerveFunctor.map_id _)),
    (eval.nerveFunctor.map_comp back original).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (weakUnit ends X Y)))).symm.trans (eval.nerveFunctor.map_id _))⟩

abbrev allEntrance := RoofWords.toHammock (allWeak ends) (originalMarks ends).weak (X := X) (Y := Y)
  (fun _ => trivial) (fun _ _ => trivial)

/-- The exact original roof entrance into the full all-weak reduced
    hammock is inverted after native Kan completion. -/
def allEntranceInverse :
    Inverse (nativeRealization.functor.map (allEntrance ends X Y)) := by
  let weakEntrance := RoofWords.toHammock (allWeak ends) (allWeak ends).weak (X := X) (Y := Y)
    (fun _ => trivial) (fun _ _ => trivial)
  have routes : (Simplicial.nerveMap (widen ends X Y)).thenMap weakEntrance = allEntrance ends X Y :=
    Simplicial.Map.ext (fun _ => rfl)
  let low := LowCompression.weakRoofInverseWithoutTerminal (allWeak ends) (originalMarks ends) Functional
    (SignatureNativeReedyEndpointSpans.hypercovers ends) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (reversals ends) X Y
  exact routes ▸ nativeRealization.composed (widenInverse ends X Y) low

theorem all_saturated {S T : ReedySpan ends} (f : (spans ends).Hom S T) :
    (SaturatedRoofs.marking (originalMarks ends)).weak f :=
  ⟨Components.inverseFromWords (originalMarks ends) f (refinementInverse f)⟩

private abbrev Sat := SaturatedRoofs.marking (originalMarks ends)

abbrev widenHammock := mapMappingSpace (allWeak ends) (Nerve.identity (spans ends))
  (M := Sat ends) (fun _ _ => trivial) X Y

def widenHammockInverse : Inverse (E := Simplicial.category) (widenHammock ends X Y) :=
  inverseMappingSpace (allWeak ends) (Nerve.identity (spans ends)) (fun _ _ => trivial)
    (Nerve.identity (spans ends)) (fun f _ => all_saturated ends f) rfl rfl X Y

theorem saturatedEntrance_reads :
    (SaturatedRoofs.entrance (originalMarks ends) X Y).thenMap (widenHammock ends X Y) = allEntrance ends X Y :=
  RoofWords.toHammock_natural (Nerve.identity (spans ends)) (originalMarks ends).weak (originalMarks ends).weak
    (fun _ mark => mark) X Y (Sat ends) (allWeak ends) (fun _ _ => trivial)
    (SaturatedRoofs.refinement_marked (originalMarks ends)) (fun _ => trivial)
    (SaturatedRoofs.includesOriginal (originalMarks ends)) (fun _ _ => trivial)

/-- The canonical original roof map into the actual saturated
     reduced hammock has a native realized inverse in all degrees. -/
def entranceInverse :
    Inverse (nativeRealization.functor.map (SaturatedRoofs.entrance (originalMarks ends) X Y)) := by
  let eval := nativeRealization
  let pair := widenHammockInverse ends X Y
  let forward := widenHammock ends X Y
  let K := SignatureSimplicialKanHomotopyCategory.category
  let target := eval.functor.map (allEntrance ends X Y)
  have reads := (eval.functor.map_comp (SaturatedRoofs.entrance (originalMarks ends) X Y) forward).symm.trans
    (congrArg eval.functor.map (saturatedEntrance_reads ends X Y))
  exact InvertibleSquare.top (reads.trans (K.id_then target).symm)
    ⟨_, K.id_then _, K.id_then _⟩
    (mapInverse eval.functor pair) (allEntranceInverse ends X Y)

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanHammockEntrance
