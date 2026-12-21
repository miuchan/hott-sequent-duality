import CubicalSignatureNativeArityHammocks
import CubicalSignatureSimplicialFunctorialDerivedPullback
import CubicalSignatureCubicalLeftMapsRealization
import CubicalSignatureNativeKanLeftFrobenius
import CubicalSignatureCubicalElementPullback

namespace NatCubical.Glue.Sections.SignatureNativeDerivedCompatibility

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices totals)
open SignatureNativePrefixArityLimits
open SignatureNativeVaryingEndpointRealization (elements elementMap)
open SignatureNativeArityHammocks (simplices hammockOf kanMarks widerNativeMarks widerKanMarks)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativePrefixGeneratedUniformity (Native)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialFibrantReduction (nativeRealization quotientInverse)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialFunctorialDerivedPullback
  (Cospan Change diagrams strict strictMap resolved resolvedMap resolvedFunctor resolvedInverse intoResolved intoResolved_natural intoResolved_injective)
open SignatureSimplicialDependentSections (left right pullback)
open SignatureSimplicialFiltrationLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open BrownDenominators (UniformFillers)
open SyntacticCwF.Hammock (mappingSpace)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {L R D : Shape P.paths}
  (l : Morphism L D) (r : Morphism R D)

/-- The original two interpreted arguments and the common result
    presheaf, evaluated as nerves of their genuine cubical elements. -/
def cospan (X : P.models.Obj) : Cospan.{u+1} :=
  ⟨elements (R.space X), elements (D.space X), elements (L.space X), elementMap (r.map X), elementMap (l.map X)⟩

def cospanChange {X Y : P.models.Obj} (f : P.models.Hom X Y) : Change (cospan l r X) (cospan l r Y) where
  source := elementMap (R.change f)
  base := elementMap (D.change f)
  parameter := elementMap (L.change f)
  sourceReads := congrArg elementMap (r.natural f).symm
  parameterReads := congrArg elementMap (l.natural f).symm

def cospans : Functor P.models diagrams where
  obj := cospan l r
  map := cospanChange l r
  map_id X := Change.ext (congrArg elementMap (R.change_id X))
    (congrArg elementMap (D.change_id X)) (congrArg elementMap (L.change_id X))
  map_comp f g := Change.ext (congrArg elementMap (R.change_comp f g))
    (congrArg elementMap (D.change_comp f g)) (congrArg elementMap (L.change_comp f g))

/-- Interpret compatibility by a strict diagram of Kan models for
    the homotopy pullback of the original interpreted arguments. -/
def interpretation := (cospans l r).comp resolvedFunctor

abbrev Invariant (S : Shape P.paths) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    Nonempty (Inverse (evaluation.map (elementMap (S.change f))))

theorem invariantOfUniform {S : Shape P.paths} (uniform : UniformArity (P := P) S) : Invariant S :=
  fun f mark => ⟨SignatureCubicalElements.inverse (S.change f) (Classical.choice (uniform f mark)).contractedFibres nativeRealization⟩

theorem indexUniform (P : Prefix B) : UniformArity (P := P) (indices P.paths) :=
  fun f mark => ⟨(Native.ofMarked f (P.coreMarked mark)).index⟩

theorem totalUniform (P : Prefix B) : UniformArity (P := P) (totals P.paths) :=
  fun {_ Y} f mark =>
    let native := Native.ofMarked f (P.coreMarked mark)
    ⟨native.relative.compose (native.index.pullback (P.carrier.obj Y).projection.value)⟩

set_option maxHeartbeats 900000 in
/-- Invariance of the original three diagrams suffices. No matching
    lift for the strict compatibility presheaf is a premise. -/
theorem marked (leftArity : Invariant L) (rightArity : Invariant R) (common : Invariant D)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    kanMarks.{u}.weak ((interpretation l r).map f) := by
  obtain ⟨source⟩ := rightArity f mark
  obtain ⟨base⟩ := common f mark
  obtain ⟨argument⟩ := leftArity f mark
  let change := cospanChange l r f
  exact ⟨quotientInverse (A := (interpretation l r).obj X) (B := (interpretation l r).obj Y)
    (resolvedMap change) (resolvedInverse change source base argument)⟩

def hammock (leftArity : Invariant L) (rightArity : Invariant R) (common : Invariant D) (X Y : P.models.Obj) :
    Simplicial.Map (mappingSpace (widerNativeMarks P) ⟨X⟩ ⟨Y⟩)
      (mappingSpace widerKanMarks ⟨(interpretation l r).obj X⟩ ⟨(interpretation l r).obj Y⟩) :=
  hammockOf (interpretation l r) (marked l r leftArity rightArity common) X Y

private abbrev nativeCompatibility := SignatureNativePrefixArityLimits.pullback l r
private abbrev leftRead (X : P.models.Obj) := elementMap ((SignatureNativePrefixArityLimits.left l r).map X)
private abbrev rightRead (X : P.models.Obj) := elementMap ((SignatureNativePrefixArityLimits.right l r).map X)

private abbrev intoStrict (X : P.models.Obj) : Simplicial.Map (elements ((nativeCompatibility l r).space X)) (strict (cospan l r X)) :=
  SignatureCubicalElementPullback.toPullback (r.map X) (l.map X)

/-- The strict interpretation reads the exact simplicial pullback of
    the original argument cospan. -/
def literalPullback (X : P.models.Obj) : Inverse (E := Simplicial.category) (intoStrict l r X) :=
  SignatureCubicalElementPullback.comparison (r.map X) (l.map X)

private theorem intoStrict_natural {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (elementMap ((nativeCompatibility l r).change f)).thenMap (intoStrict l r Y) =
      (intoStrict l r X).thenMap (strictMap (cospanChange l r f)) := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply x) (congrArg elementMap ((SignatureNativePrefixArityLimits.right l r).natural f).symm))
    (congrArg (fun m => m.apply x) (congrArg elementMap ((SignatureNativePrefixArityLimits.left l r).natural f).symm)))

/-- Keep the two original argument readings when comparing literal
    compatibility with its homotopy-coherent interpretation. -/
def compare (X : P.models.Obj) :
    Simplicial.Map (elements ((nativeCompatibility l r).space X)) (resolved (cospan l r X)) :=
  (intoStrict l r X).thenMap (intoResolved (cospan l r X))

theorem compare_natural {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (elementMap ((nativeCompatibility l r).change f)).thenMap (compare l r Y) =
      (compare l r X).thenMap (resolvedMap (cospanChange l r f)) :=
  (congrArg (·.thenMap (intoResolved (cospan l r Y))) (intoStrict_natural l r f)).trans
    (congrArg (intoStrict l r X).thenMap (intoResolved_natural (cospanChange l r f)).symm)

theorem compare_injective (X : P.models.Obj) (n : Nat) :
    Function.Injective ((compare l r X).apply (n := n)) := by
  apply (intoResolved_injective (cospan l r X) n).comp
  intro a b same
  let back := (literalPullback l r X).inv
  have split := (literalPullback l r X).forward_inv
  exact (congrArg (fun m => m.apply a) split).symm.trans
    ((congrArg back.apply same).trans (congrArg (fun m => m.apply b) split))

set_option maxHeartbeats 1200000 in
private def compareInverseOfProjection (X : P.models.Obj)
    (rightWeak : Inverse (evaluation.map (elementMap (r.map X))))
    (inputWeak : Inverse (evaluation.map (leftRead l r X))) :
    Inverse (evaluation.map (compare l r X)) := by
  let Y := cospan l r X
  let projection := SignatureSimplicialDependentSections.right
    (SignatureSimplicialFunctorialDerivedPullback.factored Y) (SignatureSimplicialFunctorialDerivedPullback.atBase Y)
  let parameter := leftRead l r X
  let finish := unit (elements (L.space X))
  have rightInv : Inverse (evaluation.map projection) :=
    SignatureSimplicialFunctorialDerivedPullback.resolvedProjectionInverse Y rightWeak
  have over : (compare l r X).thenMap projection = parameter.thenMap finish := rfl
  have square := (evaluation.map_comp _ projection).symm.trans ((congrArg evaluation.map over).trans
    (evaluation.map_comp parameter finish))
  exact GuardedCarrierReflection.InvertibleSquare.top square inputWeak rightInv targetInverse

/-- When the original right leg is uniformly marked, the canonical
    comparison agrees with strict native compatibility after realization. -/
def compareInverseOfUniform (X : P.models.Obj) (uniform : UniformFillers (over := r.map X) Cofibrations.original) :
    Inverse (evaluation.map (compare l r X)) :=
  compareInverseOfProjection l r X
    (SignatureCubicalElements.inverse _ uniform.contractedFibres nativeRealization)
    (SignatureCubicalElements.inverse _ (uniform.pullback (l.map X)).contractedFibres nativeRealization)

/-- A left lifting leg also gives the same strict compatibility model
    when its opposite leg has original Kan composition. -/
def compareInverseOfLeft (X : P.models.Obj)
    (left : SignatureNativeKanLeftLifting.Lifts (r.map X)) (kan : Kan Cofibrations.original (l.map X)) :
    Inverse (evaluation.map (compare l r X)) :=
  compareInverseOfProjection l r X
    (SignatureCubicalLeftMapsRealization.realizedInverse _ left)
    (SignatureCubicalLeftMapsRealization.realizedInverse _
      (SignatureNativeKanLeftFrobenius.pullback (r.map X) (l.map X) left kan))

/-- With the original uniform right input, constructor values over the
    literal compatible arguments extend across the canonical broader
    display by the ordinary relative Kan lifting property. -/
def compare_lifts (X : P.models.Obj) (uniform : UniformFillers (over := r.map X) Cofibrations.original)
    {E Y : Simplicial.{u+1}} (test : Simplicial.Map E Y) (kan : SignatureSimplicialHorn.Kan test) :
    Lifts (compare l r X) test :=
  SignatureSimplicialFibrationRecognition.monoReflection (compare l r X) (compare_injective l r X)
    (compareInverseOfUniform l r X uniform) test ⟨kan⟩

end
end NatCubical.Glue.Sections.SignatureNativeDerivedCompatibility
