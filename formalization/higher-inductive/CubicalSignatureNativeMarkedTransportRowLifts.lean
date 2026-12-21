import CubicalSignatureMarkedRowCartesianLifts
import CubicalSignatureNativeMarkedLineTableReindexing
import CubicalSignatureNativeMarkedSpanReindexing

namespace NatCubical.Glue.Sections.SignatureNativeMarkedTransportRowLifts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureMarkedRowCartesianLifts (Lift)
open SignatureMarkedDiagramRows (Move)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open BrownDenominators (UniformFillers)
open SyntacticCwF.Hammock (Marking)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeUniform)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

abbrev lines := SignatureNativePrefixCodeLineModels.category ends
abbrev spans := SignatureNativeVaryingReedySpans.category ends
abbrev earlierLine := SignatureNativePrefixCodeLineModels.forget ends
abbrev earlierSpan :=
  (SignatureNativeVaryingReedySpans.forget ends).comp (SignatureNativeVaryingSignedSpanCategory.forget ends)

def earlierMarks : Marking P.models where
  weak := P.Marked
  identity := P.identityMarked
  compose := P.composeMarked

def lineMarks : Marking (lines ends) where
  weak := SignatureNativeMixedCodeLineExtension.Marked P ends
  identity X := ⟨P.identityMarked X.old, ⟨identityUniform X.native⟩⟩
  compose {_ _ _} {f g} first next := ⟨P.composeMarked first.1 next.1, ⟨
    composeUniform (first := f.native) (next := g.native) (Classical.choice first.2) (Classical.choice next.2)⟩⟩

def spanMarks : Marking (spans ends) where
  weak := SignatureNativeVaryingSignedSpanCategory.Marked ends
  identity X := (P.adjoinUniverse S).identityMarked X.span.middle
  compose first next := (P.adjoinUniverse S).composeMarked first next

theorem transport_forget :
    (SignatureNativeVaryingReedySpans.transport ends).comp (earlierSpan ends) = earlierLine ends :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- Only relative endpoint fillers along originally marked components
    are needed to lift marked vertical transformations of diagrams. -/
abbrev RelativeEndpointFills :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original

section Line

open SignatureNativeMarkedLineTableReindexing (object projection projection_marked factor factor_commutes factor_unique)

variable {X : P.models.Obj} (Y : Model ends) (f : P.models.Hom X Y.old)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original)

/-- The generic Cartesian lifting record uses the original
    signed-table projection and its strict universal factor. -/
def lineLift : Lift (earlierLine ends) Y rfl f where
  source := object Y f fills
  read := rfl
  project := projection Y f fills
  projects := rfl
  factor sourceRead leading g fit := by
    cases sourceRead
    exact factor Y f fills g leading fit
  factor_base sourceRead leading g fit := by
    cases sourceRead
    rfl
  factor_project sourceRead leading g fit := by
    cases sourceRead
    exact factor_commutes Y f fills g leading fit
  factor_unique sourceRead leading g fit candidate over reads := by
    cases sourceRead
    exact factor_unique Y f fills g leading fit candidate over reads

theorem lineLift_marked (mark : P.Marked f) :
    (lineMarks ends).weak (lineLift ends Y f fills).project :=
  projection_marked Y f fills mark

end Line

section Span

open SignatureNativeMarkedSpanReindexing (object project project_marked factor factor_earlier factor_reads factor_unique)

variable {X : P.models.Obj} (Y : JointSpan ends) (f : P.models.Hom X Y.span.middle.old)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original) (mark : P.Marked f)

/-- The span lift is the literal mixed endpoint-pair pullback,
    with strict triangles at both original endpoint families. -/
def spanLift : Lift (earlierSpan ends) Y rfl f where
  source := object Y f fills mark
  read := rfl
  project := project Y f fills mark
  projects := rfl
  factor sourceRead leading g fit := by
    cases sourceRead
    exact factor Y f fills mark g leading fit
  factor_base sourceRead leading g fit := by
    cases sourceRead
    exact factor_earlier Y f fills mark g leading fit
  factor_project sourceRead leading g fit := by
    cases sourceRead
    exact factor_reads Y f fills mark g leading fit
  factor_unique sourceRead leading g fit candidate over reads := by
    cases sourceRead
    exact factor_unique Y f fills mark g leading fit candidate over reads

theorem spanLift_marked :
    (spanMarks ends).weak (spanLift ends Y f fills mark).project :=
  project_marked Y f fills mark

end Span

section Rows

variable {J : SortCategory.{j,j}} (fills : RelativeEndpointFills ends) (X : Functor J P.models)

variable (line : Functor J (lines ends))
  (lineChange : Move J (earlierMarks (P := P)) X (line.comp (earlierLine ends)))

abbrev chooseLine (i : J.Obj) := lineLift ends (line.obj i) (lineChange.component i)
  (fills (lineChange.component i) (lineChange.marked i))

/-- An arbitrary horizontal diagram of original varying lines has a
    Cartesian lift along every pointwise originally marked refinement. -/
def lineDiagram : Functor J (lines ends) :=
  SignatureMarkedRowCartesianLifts.diagram (earlierLine ends) line X lineChange.toTransformation
    (chooseLine ends fills X line lineChange)

theorem lineDiagram_base : (lineDiagram ends fills X line lineChange).comp (earlierLine ends) = X :=
  SignatureMarkedRowCartesianLifts.diagram_base (earlierLine ends) line X lineChange.toTransformation
    (chooseLine ends fills X line lineChange)

def lineProject : Move J (lineMarks ends) (lineDiagram ends fills X line lineChange) line :=
  SignatureMarkedRowCartesianLifts.markedProject (earlierLine ends) line X lineChange.toTransformation
    (chooseLine ends fills X line lineChange) (lineMarks ends)
    fun i => lineLift_marked ends (line.obj i) _ _ (lineChange.marked i)

variable (span : Functor J (spans ends))
  (spanChange : Move J (earlierMarks (P := P)) X (span.comp (earlierSpan ends)))

abbrev chooseSpan (i : J.Obj) := spanLift ends (span.obj i) (spanChange.component i)
  (fills (spanChange.component i) (spanChange.marked i)) (spanChange.marked i)

/-- The corresponding actual joint spans lift the same earlier
    refinement, keeping every original horizontal arrow and square. -/
def spanDiagram : Functor J (spans ends) :=
  SignatureMarkedRowCartesianLifts.diagram (earlierSpan ends) span X spanChange.toTransformation
    (chooseSpan ends fills X span spanChange)

theorem spanDiagram_base : (spanDiagram ends fills X span spanChange).comp (earlierSpan ends) = X :=
  SignatureMarkedRowCartesianLifts.diagram_base (earlierSpan ends) span X spanChange.toTransformation
    (chooseSpan ends fills X span spanChange)

def spanProject : Move J (spanMarks ends) (spanDiagram ends fills X span spanChange) span :=
  SignatureMarkedRowCartesianLifts.markedProject (earlierSpan ends) span X spanChange.toTransformation
    (chooseSpan ends fills X span spanChange) (spanMarks ends) fun i => spanLift_marked ends (span.obj i) _ _ _

end Rows
end
end NatCubical.Glue.Sections.SignatureNativeMarkedTransportRowLifts
