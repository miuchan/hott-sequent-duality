import CubicalSignatureNativeWrittenOpeningSupport
import CubicalSignatureNativeRetainedMixedComposition
import CubicalSignatureNativeCompiledRecursiveKanRoofs

namespace NatCubical.Glue.Sections.SignatureNativeWrittenRecursiveKanInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureSurface (MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativeWrittenBinderCharts (AlignedOpening)
open SignatureNativeWrittenOpeningSupport (compiled compiled_supported)
open SignatureNativeRetainedPositiveComposition (Operand Retained)
open SignatureNativeRetainedMixedComposition (External Covered)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeCompiledAttachmentTower (rawBoundary rawInclusion)
open SignatureNativeIndexedCompiledTower (originalCell)
open SignatureNativeCompiledRecursiveKanRoofs (selected selectedKan selectedOutgoing attachment attachment_boundary seed)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- The original checked type must open using external binders and
positive decoded domains at the selected result slice, and end at its
actual decoded result. The opening is indexed by the written type. -/
structure Declaration (P : Prefix B) where
  host : Host.{u}
  scope : Scope.{u}
  site : Site P.paths scope
  written : RawType
  formed : TypeForm scope.total
  recipe : Recipe host scope written formed
  lastScope : Scope.{u}
  reached : Site P.paths lastScope
  codeSource : RawTerm
  codeRead : CodeRead host reached codeSource
  opening : Opening host P recipe site (.decoded codeRead.checked) reached
  start : Morphism site.input (indices P.paths)
  aligned : AlignedOpening host P opening start codeRead.index

namespace Declaration

variable (source : Declaration P)

theorem checks : RawType.elaborate source.host source.scope source.written = some source.formed :=
  source.recipe.source_replay

def target : Target (native P.paths).endpoint source.host source.reached source.codeSource :=
  ⟨source.codeRead.code, source.codeRead.checked, source.codeRead.index, source.codeRead.agrees⟩

abbrev chart (model : P.models.Obj) := (compiled source.aligned model).result

theorem supported {Support : Type u} (model : P.models.Obj) : Supported Support (source.chart model).generated :=
  compiled_supported source.aligned model

end Declaration

/-- A written guarded term may use selected external applications and
nested positive calls. The leaves and heads are the original lexical
readings. No separate raw final arity, guard, or support is supplied. -/
structure CheckedConstructor (model : P.models.Obj) where
  declaration : Declaration P
  leaves : ∀ source, Option (Operand (host := declaration.host) model (declaration.chart model) source)
  positives : ∀ head, Option (Retained (host := declaration.host) model (declaration.chart model) head)
  externals : ∀ head token, Option (External (host := declaration.host) model (declaration.chart model) head token)
  boundary : RawTerm
  outcome : Value declaration.lastScope.total
  accepted : RawTerm.elaborate declaration.host declaration.lastScope boundary = some outcome
  covered : Covered leaves positives externals boundary
  selectedMember : MemberAt declaration.codeRead.code.name
  selectedRead : declaration.host.atMember declaration.codeRead.code outcome = some selectedMember
  guards : List (Guard declaration.lastScope.base)

namespace CheckedConstructor

variable {model : P.models.Obj} (source : CheckedConstructor (P := P) model)

abbrev sourceRule := SignatureNativeRetainedMixedComposition.compiled source.leaves source.positives source.externals
  source.accepted source.covered source.declaration.target rfl source.selectedRead source.guards

abbrev rule := source.sourceRule.native

/-- Compile the actual boundary term and its covered original guards on
the raw arity and result index synthesized by the checked type opening. -/
def generated := SignatureNativeRetainedMixedComposition.generated source.leaves source.positives source.externals
  source.accepted source.covered source.declaration.target rfl source.selectedRead source.guards

theorem supported {Support : Type u} : Supported Support source.generated.arity :=
  source.declaration.supported model

end CheckedConstructor

variable {I : Type (u+1)} {model : P.models.Obj}
  (written : I → CheckedConstructor (P := P) model)

abbrev rules := fun i => (written i).rule
abbrev generated := fun i => (written i).generated

private theorem supported (i : I) : Supported (ULift.{u,0} Unit) ((written i).generated.arity) :=
  (written i).supported

/-- The choice of the original checked declarations suffices for the
joint transfinite recursive Kan carrier and every outgoing marked roof. -/
abbrev installed := selected (rules written) model (generated written) (supported written)
def installedKan := selectedKan (rules written) model (generated written) (supported written)
def installedOutgoing := selectedOutgoing (rules written) model (generated written) (supported written)

/-- Restriction to an original active face is the actual native term
read by the original checker, evaluated through the held seed map. -/
theorem reads_written_face (i : I) (face : Fin (written i).sourceRule.checked.length) :
    let checked := (written i).sourceRule
    let site := (written i).declaration.reached
    let below := (enter site.parameter (SignatureNativePrefixCheckedEndpointBoundaries.cover checked.checked) face).map model
    let added := attachment (rules written) model (generated written) (supported written)
    let given := seed (rules written) model (generated written) (supported written)
    (below.thenMap (rawInclusion (rules written i) model).val).thenMap
      (((originalCell (rules written) model i).thenDo added).val) =
      (((checked.checked.get face).read.native.map model).thenMap given.val) := by
  let checked := (written i).sourceRule
  let site := (written i).declaration.reached
  let below := (enter site.parameter (SignatureNativePrefixCheckedEndpointBoundaries.cover checked.checked) face).map model
  let given := seed (rules written) model (generated written) (supported written)
  exact (congrArg below.thenMap (attachment_boundary (rules written) model (generated written) (supported written) i)).trans
    (congrArg (fun morphism => (morphism.map model).thenMap given.val) (checked.reads face))

end
end NatCubical.Glue.Sections.SignatureNativeWrittenRecursiveKanInitiality
