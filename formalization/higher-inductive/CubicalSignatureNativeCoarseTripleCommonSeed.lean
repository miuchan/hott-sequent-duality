import CubicalSignatureNativeCoarseTripleCriticalPair
import SyntacticCwFHammockCoarseTripleCoherentGluing
import SyntacticCwFHammockCoarseTripleWhiskeredSeed
import SyntacticCwFHammockCoarseTripleLeftWhiskeredSeed
import CubicalSignatureNativeCoarsePullbackBothLegs

namespace NatCubical.Glue.Sections.SignatureNativeCoarseTripleCommonSeed

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeCoarseSpanBackwardFusion (replacement strongPullbacks)
open SignatureNativeCoarseTripleCriticalPair (coarse strong ambient)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHorn (omitVertex)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends) (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i))

private abbrev C := SignatureNativeVaryingReedySpans.category ends
private theorem coarseMark {X Y : JointSpan ends} (f : (C ends).Hom X Y) (marked : (strong ends).weak f) :
    (coarse ends).weak f := marked.1.1
private theorem keep {X Y : JointSpan ends} (f : (C ends).Hom X Y) (marked : (strong ends).weak f) :
    (ambient ends).weak f := SaturatedRoofs.includesOriginal (SignatureNativeMarkedTransportRowLifts.spanMarks ends) f marked.1
private theorem cancelRight {X Y Z : JointSpan ends} (f : (C ends).Hom X Y) (g : (C ends).Hom Y Z)
    (marked : (ambient ends).weak g) (both : (ambient ends).weak ((C ends).thenDo f g)) : (ambient ends).weak f :=
  SaturatedRoofs.cancel_right (SignatureNativeMarkedTransportRowLifts.spanMarks ends) marked both
private theorem cancelLeft {X Y Z : JointSpan ends} (f : (C ends).Hom X Y) (g : (C ends).Hom Y Z)
    (marked : (ambient ends).weak f) (both : (ambient ends).weak ((C ends).thenDo f g)) : (ambient ends).weak g :=
  SaturatedRoofs.cancel_left (SignatureNativeMarkedTransportRowLifts.spanMarks ends) marked both

variable {J : SortCategory.{u+1,u+1}} (K : Marking J) {A B D E : Functor J (C ends)}
  (a : CoarseTripleCriticalPair.MarkedArrow (coarse ends) B A)
  (b : CoarseTripleCriticalPair.MarkedArrow (coarse ends) D B)
  (c : CoarseTripleCriticalPair.MarkedArrow (coarse ends) E D)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → (ambient ends).weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → (ambient ends).weak (E.map f))
  (X Y : JointSpan ends)

private abbrev context := CoarseTripleCommonSeed.frames (strong ends) (ambient ends) K markA markE X Y

/-- The actual native common-seed triangle for the nested chosen
    reversals of three original moving coarse arrows. -/
abbrev seedFill := CoarseTripleCommonSeed.fill (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The half-square retaining the original unnormalized native
    associator as an exact boundary. -/
abbrev squareLower := CoarseTripleCommonSeed.squareLower (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The other half-square attaches to the common normalized seed. -/
abbrev squareUpper := CoarseTripleCommonSeed.squareUpper (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The common normalized seed diagram glues through the original
    chosen associator to the actual native overlap pentagon. -/
theorem pentagon_glues : (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
    (squareLower ends fills arity endpoints K a b c markA markE X Y) =
    (CompressionPolygonFaces.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (CompressionPolygonFaces.render (SignatureNativeCoarseTripleCriticalPair.framed ends fills arity endpoints K a b c markA markE X Y)
        CompressionPolygonFaces.centralTriangle) :=
  CoarseTripleCoherentGluing.pentagon_square_glues (strong ends) (coarse ends) (ambient ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c K (keep ends) (cancelRight ends) (cancelLeft ends) markA markE X Y

theorem square_glues : (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (squareUpper ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
      (squareLower ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleCommonSeed.square_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

theorem seed_glues : (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (0 : Fin 3))).thenMap
    (squareUpper ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (0 : Fin 3))).thenMap
      (seedFill ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleCommonSeed.square_seed_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y


/-- The actual old partial-left seed, right-whiskered by the fixed
    following native strong roof. -/
abbrev partialFill := CoarseTripleWhiskeredSeed.partialFill (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The same coarse middle seed against the nested chosen native
    pullback, retaining the original third roof. -/
abbrev nestedFill := CoarseTripleWhiskeredSeed.nestedFill (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- Both right-whiskered native two-cells have the exact same
    original moving seed-to-middle boundary. -/
theorem middle_glues : (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
    (partialFill ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (nestedFill ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleWhiskeredSeed.middle_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The right-whiskered native pasting reaches the same nested seed
    boundary already glued to the original overlap pentagon. -/
theorem whisker_seed_glues : (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
    (nestedFill ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (seedFill ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleWhiskeredSeed.nested_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y


/-- The other projection of the actual swapped native pullback
    retains the old coarse mark. The argument uses inherited earlier
    marked pullbacks, with the original strong first return. -/
theorem swapped_projection : (MovingSixColumns.marks (J := J) (coarse ends)).weak
    (CoarseTripleLeftWhiskeredSeed.swappedPullback (strong ends) (coarse ends) (replacement ends fills)
      (strongPullbacks ends fills arity endpoints) a b c).right := by
  intro i
  let folded := CoarseTripleCommonSeed.secondPair (coarse ends) b c
  let f := folded.value.component i
  let g := (replacement ends fills).exit.component ((CoarseTripleCriticalPair.arrowFamily (coarse ends) a).obj i)
  exact SignatureNativeCoarsePullbackBothLegs.right_coarse arity endpoints fills f g (folded.marked i)
    ((replacement ends fills).exitMarked ((CoarseTripleCriticalPair.arrowFamily (coarse ends) a).obj i))

/-- The native right partial corridor with the first strong reversal
    fixed and the actual swapped coarse middle. -/
abbrev leftWhiskeredPartial := CoarseTripleLeftWhiskeredSeed.partialFill (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (swapped_projection ends fills arity endpoints a b c)
  (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The same native coarse middle compared to the right nested
    pullback, retaining the whole original first selected roof. -/
abbrev leftWhiskeredNested := CoarseTripleLeftWhiskeredSeed.nestedFill (strong ends) (coarse ends) (replacement ends fills)
  (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (swapped_projection ends fills arity endpoints a b c)
  (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The two native left-whiskered filled triangles share the exact
    actual normalized seed-to-middle edge. -/
theorem left_whisker_middle_glues :
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (leftWhiskeredPartial ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (2 : Fin 3))).thenMap
      (leftWhiskeredNested ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleLeftWhiskeredSeed.middle_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (swapped_projection ends fills arity endpoints a b c)
    (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

/-- The other original coarse branch now reaches the same common
    normalized seed pasting, on its exact right nested boundary. -/
theorem left_whisker_seed_glues :
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
      (leftWhiskeredNested ends fills arity endpoints K a b c markA markE X Y) =
    (FramedRoofTriangles.faceInput (X := context ends K markA markE X Y) (omitVertex (1 : Fin 3))).thenMap
      (seedFill ends fills arity endpoints K a b c markA markE X Y) :=
  CoarseTripleLeftWhiskeredSeed.nested_glues (strong ends) (coarse ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) (coarseMark ends) a b c (swapped_projection ends fills arity endpoints a b c)
    (ambient ends) K (keep ends) (cancelRight ends) markA markE X Y

end
end NatCubical.Glue.Sections.SignatureNativeCoarseTripleCommonSeed
