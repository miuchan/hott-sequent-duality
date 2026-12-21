import CubicalSignatureNativeRelativeKanCompletionRows
import CubicalSignatureNativeCheckedArityTransport
import CubicalSignatureNativePrefixUniverseMatchingComposition

namespace NatCubical.Glue.Sections.SignatureNativeUniverseDisplayRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativeRelativeKanCompletionRows (Display fibrant fibrantMarks)
open SignatureNativePrefixUniverseMatchingComposition (totalUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open SyntacticCwF.Hammock (Marking)

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths)

private abbrev native := SignatureNativePrefixUniverseModels.category arity

def toDisplay (X : Model arity) : Display.{u} :=
  ⟨arity.space X.old, ⟨X.total, X.projection⟩⟩

def toDisplayArrow {X Y : Model arity} (f : Arrow X Y) :
    SignatureNativeRelativeKanCompletionRows.Arrow (toDisplay arity X) (toDisplay arity Y) :=
  ⟨arity.change f.old, f.value⟩

/-- Read the actual declared universe family over the original varying
    arity; all the originally selected Kan operations remain available. -/
def diagram : Functor (native arity) fibrant.{u} where
  obj X := ⟨toDisplay arity X, ⟨X.family.kan⟩⟩
  map f := ⟨toDisplayArrow arity f⟩
  map_id X := congrArg ULift.up (SignatureNativeRelativeKanCompletionRows.Arrow.ext (arity.change_id X.old) rfl)
  map_comp f g := congrArg ULift.up (SignatureNativeRelativeKanCompletionRows.Arrow.ext (arity.change_comp f.old g.old) rfl)

def marks : Marking (native arity) where
  weak := (P.adjoinUniverse arity).Marked
  identity := (P.adjoinUniverse arity).identityMarked
  compose first next := (P.adjoinUniverse arity).composeMarked first next

/-- Original relative matching fillers, combined with the actual
    arity fillers, invert both levels of the interpreted family map. -/
theorem diagram_marked (uniform : UniformArity (P := P) arity)
    {X Y : Model arity} (f : Arrow X Y) (marked : (P.adjoinUniverse arity).Marked f) :
    fibrantMarks.weak ((diagram arity).map f) := by
  let base := Classical.choice (uniform f.old marked.1)
  let total := totalUniform f base (Classical.choice marked.2)
  let eval := SignatureSimplicialFibrantReduction.nativeRealization
  exact ⟨⟨SignatureCubicalElements.inverse _ base.contractedFibres eval⟩,
    ⟨SignatureCubicalElements.inverse _ total.contractedFibres eval⟩⟩

def row (uniform : UniformArity (P := P) arity) (J : SortCategory.{v,v}) :=
  SignatureMarkedDiagramRows.map J (marks arity) fibrantMarks (diagram arity) (diagram_marked arity uniform)

theorem row_restrict (uniform : UniformArity (P := P) arity) {I J : SortCategory.{v,v}} (shape : Functor I J) :
    (row arity uniform J).comp (SignatureMarkedDiagramRows.restrict J fibrantMarks.{u} shape) =
      (SignatureMarkedDiagramRows.restrict J (marks arity) shape).comp (row arity uniform I) :=
  SignatureMarkedDiagramRows.map_restrict _ _ _ _ (diagram_marked arity uniform) shape

end
end NatCubical.Glue.Sections.SignatureNativeUniverseDisplayRows
