import SyntacticCwFHammockDerivedRoofEntrance
import CubicalSignatureNativeOriginalRoofComparison
import CubicalSignatureNativeHammockComponentComparison

namespace NatCubical.Glue.Sections.SignatureNativeDerivedHammockComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks spanMarks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection
open SyntacticCwF.Hammock
open DerivedRoofEntrance (Entrance entrance maps_natural hammockAction)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S) (X Y : Model ends)

private abbrev L := lineMarks ends
private abbrev R := spanMarks ends
private abbrev keeps {A B : Model ends} (f : SignatureNativePrefixCodeLineModels.Arrow A B)
    (marked : (L ends).weak f) := SignatureNativeVaryingSignedSpanCategory.transport_marked ends f marked
private abbrev eval := nativeRealization.functor
private abbrev KanHom := SignatureSimplicialKanHomotopyCategory.category

/-- The canonical derived entrances have an actual commuting
    comparison homotopy for original line-to-span transport. -/
abbrev entranceSquare (a : Entrance (L ends) X) (b : Entrance (R ends) ((transport ends).obj X)) :=
  maps_natural (L ends) X (R ends) (transport ends) (keeps ends) a b Y

/-- The comparison of original hammock mapping spaces reduces to
    inversion of the coherent roof entrance at the two actual pairs
    of endpoints. The comparison uses the original marked roof
    equivalence and the actual naturality interval. -/
def realizedInverseOfEntrances (fills : RelativeEndpointFills ends)
    (a : Entrance (L ends) X) (b : Entrance (R ends) ((transport ends).obj X))
    (first : Inverse (eval.map ((a.maps (L ends) X).component Y)))
    (next : Inverse (eval.map ((b.maps (R ends) ((transport ends).obj X)).component ((transport ends).obj Y)))) :
    Inverse (eval.map (SignatureNativeHammockComponentComparison.map ends X Y)) := by
  let Lmap := (a.maps (L ends) X).component Y
  let Rmap := (b.maps (R ends) ((transport ends).obj X)).component ((transport ends).obj Y)
  let strict := Simplicial.nerveMap (SignatureNativeOriginalRoofComparison.compare X Y)
  let full := SignatureNativeHammockComponentComparison.map ends X Y
  let completed := completeStrict full
  have roofInverse : Inverse (eval.map strict) := SignatureNativeOriginalRoofComparison.realizedInverse X Y fills
  have agree : KanHom.thenDo (eval.map Lmap) (eval.map completed) = KanHom.thenDo (eval.map strict) (eval.map Rmap) :=
    (eval.map_comp _ _).symm.trans ((nativeRealization.homotopy (Classical.choice (entranceSquare ends X Y a b))).trans (eval.map_comp _ _))
  have atCompleted : Inverse (eval.map completed) := InvertibleSquare.bottom agree.symm first next roofInverse
  have reads : KanHom.thenDo (eval.map full) (eval.map (unit (mappingSpace (R ends) ((transport ends).obj X) ((transport ends).obj Y)))) =
      KanHom.thenDo (eval.map (unit (mappingSpace (L ends) X Y))) (eval.map completed) :=
    (eval.map_comp _ _).symm.trans ((congrArg eval.map (completeStrict_reads full).symm).trans (eval.map_comp _ _))
  exact InvertibleSquare.top reads targetInverse targetInverse atCompleted

end
end NatCubical.Glue.Sections.SignatureNativeDerivedHammockComparison
