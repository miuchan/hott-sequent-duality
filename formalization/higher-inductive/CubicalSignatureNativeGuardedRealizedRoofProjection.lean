import CubicalSignatureNativeGuardedMixedRealization
import CubicalSignatureQuillenRealizedEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRealizedRoofProjection

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres roofFunctor)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeGuardedReedyChoiceFibres (earlierRead clocked readClocked)
open SignatureNativeGuardedReedyRoofComparison (earlierReplacement earlierOriginalUnit earlierReedyUnit earlierComma
  guardedReplacement guardedOriginalUnit guardedReedyUnit guardedComma)
open SignatureNativeGuardedRankedRules (constant interpret realize interpret_realize realize_interpret)
open SignatureNativeGuardedMixedRealization (earlier markedEarlier includeOld includeMarked realizeEquivalence forgetNerveInverse)
open SignatureNativeGuardedRealizationInputs (includeGuarded_atRank)
open SignatureNativeJointRoofMarkedFactor (includeMarked)
open SignatureNativeJointRoofReplacement (forgetReedy)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureMixedRealization (MixedRealization)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (composeInverse)
open RoofNerves
open BrownDenominators (UniformFillers ContractedFibres)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule) (names : Naming entry motion)
  (terminal : TerminalFibres rule P.terminal.obj) (base : P.Supported D) (support : EndpointSupport P entry)
  (geometry : Geometry P)

variable {T : SortCategory.{v,w}} {simplicial : Realization.{u+1,v,w} T} (eval : MixedRealization simplicial)

private def realizeComposite {A B C : SortCategory.{u+1,u+1}} (first : Functor A B) (next : Functor B C)
    (one : Inverse (simplicial.functor.map (Simplicial.nerveMap first)))
    (two : Inverse (simplicial.functor.map (Simplicial.nerveMap next))) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap (first.comp next))) :=
  (simplicial.functor.map_comp (Simplicial.nerveMap first) (Simplicial.nerveMap next)).symm ▸ composeInverse one two

private def earlierChart : NerveEquivalence (forgetReedy (P := P) (X := source.old) (Y := target.old)) :=
  ⟨earlierReplacement source target geometry,
    .reverse (.step (Nerve.transformationHomotopy (earlierReedyUnit source target geometry))),
    .reverse (.step (Nerve.transformationHomotopy (earlierOriginalUnit source target geometry)))⟩

private abbrev oldMarked := SignatureNativeJointRoofMarkedFactor.includeMarked P source.old target.old

private abbrev isCofinal := ∀ {A B : SortCategory.{u+1,u+1}} (f : Functor A B),
  (∀ b : B.Obj, Contraction (GuardedCarrierReflection.MarkedComma.category f b)) → Inverse (simplicial.functor.map (Simplicial.nerveMap f))

def earlierReadInverseOfComma (cofinal : isCofinal (simplicial := simplicial)) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap (earlierRead source target))) :=
  realizeComposite (oldMarked source target) forgetReedy
    (cofinal (oldMarked source target) (earlierComma source target geometry))
    (realizeEquivalence (earlierChart source target geometry))

def earlierInclusionInverseOfComma (cofinal : isCofinal (simplicial := simplicial)) :
    Inverse (eval.both.map (includeOld source target)) :=
  GuardedCarrierReflection.InvertibleSquare.bottom
    (eval.constant.natural (Simplicial.nerveMap (earlierRead source target))) (eval.constantInverse _) (eval.constantInverse _)
    (earlierReadInverseOfComma source target geometry cofinal)

variable (input : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) rule.input)
  (resultSquare : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) (total entry motion))

private abbrev clockedMarked (rank : Nat) := SignatureNativeJointRoofMarkedFactor.includeMarked (clocked names terminal base support rank)
  (constant rule rank source) (constant rule rank target)

private def guardedChart (rank : Nat) : NerveEquivalence
    (forgetReedy (P := clocked names terminal base support rank) (X := constant rule rank source) (Y := constant rule rank target)) :=
  ⟨guardedReplacement source target names terminal base support geometry rank,
    .reverse (.step (Nerve.transformationHomotopy (guardedReedyUnit source target names terminal base support geometry rank))),
    .reverse (.step (Nerve.transformationHomotopy (guardedOriginalUnit source target names terminal base support geometry rank)))⟩

private def interpretedChart (rank : Nat) : NerveEquivalence (interpret (rank := rank) source target) :=
  ⟨realize source target, (interpret_realize source target).symm ▸ .refl _, (realize_interpret source target).symm ▸ .refl _⟩

def readClockedInverseOfComma (cofinal : isCofinal (simplicial := simplicial)) (rank : Nat) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap (readClocked (source := source) (target := target) names terminal base support rank))) :=
  realizeComposite (clockedMarked source target names terminal base support rank) (forgetReedy.comp (interpret source target))
    (cofinal (clockedMarked source target names terminal base support rank)
      (guardedComma source target names terminal base support geometry input resultSquare rank))
    (realizeComposite forgetReedy (interpret source target)
      (realizeEquivalence (guardedChart source target names terminal base support geometry rank))
      (realizeEquivalence (interpretedChart source target rank)))

def guardedInclusionInverseOfComma (cofinal : isCofinal (simplicial := simplicial)) :
    Inverse (eval.both.map (SignatureNativeGuardedMixedRealization.includeMarked source target names terminal base support)) :=
  eval.columns (SignatureNativeGuardedMixedRealization.includeMarked source target names terminal base support) fun rank =>
    readClockedInverseOfComma source target names terminal base support geometry input resultSquare cofinal rank

variable (output : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

def realizedInverseOfComma (cofinal : isCofinal (simplicial := simplicial)) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap (roofFunctor source target))) :=
  forgetNerveInverse source target names terminal base support eval geometry input resultSquare output result
    (guardedInclusionInverseOfComma source target names terminal base support (geometry := geometry) (eval := eval) input resultSquare cofinal)
    (earlierInclusionInverseOfComma source target geometry eval cofinal)

/-- Realizing the actual guarded-to-earlier strict roof functor gives
    an equivalence. Both marked inclusions use the constructed comma
    contractions, and the synchronized projection uses its actual cubical fibres. -/
def realizedInverse : Inverse (simplicial.functor.map (Simplicial.nerveMap (roofFunctor source target))) :=
  realizedInverseOfComma source target names terminal base support geometry eval input resultSquare output result
    (fun F => SignatureQuillenDoubleNerve.realizedInverse F simplicial)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRealizedRoofProjection
