import CubicalSignatureNativeAttachmentLexicalContinuation
import CubicalSignatureNativeSignedClockLeftLifting
import CubicalSignatureNativeDependentGuardedCellInitiality
import CubicalSignatureNativeGeneratedBoundaryPresentation

namespace NatCubical.Glue.Sections.SignatureNativeSignedGuardContinuationExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsSyntax (Host RawTerm RawType checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePointedRoofs (Model)
open SignatureNativeDependentGuardedCellInitiality (arity profile name sourceCode sourceMember sourceScope site
  checkedResult checkedBoundary result_reads boundary_reads aritySmall parts)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead Clause)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeGeneratedBoundaryPresentation (generateSameSource)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativePrefixResolutionDescent (Cover)
open SignatureNativePrefixExpressions (Morphism totals)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily)
open SignatureNativePrefixCartesianEndpoints (fixedReindex)
open SignatureNativePrefixSignedClockSystems (single)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixCompatibleUniformity (productUniform)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead ResultGeometry Continuation)
open SignatureNativeCheckedGuardedCoverTelescope (Admission install Tape)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativeSignedClockLeftLifting (guardLifts)
open SignatureNativeKanLeftFrobenius (of_square)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

/-- The signed source uses only native reflexive member conversion. -/
abbrev Reflexive (host : Host.{u}) :=
  ∀ {Γ : Context.{u}} (name : Map Γ russellUniverse.{u}), host.identity.converts name name

variable {B : Context.{u}} (P : Prefix B) (seed : Model Clock.{u})
  (host : Host.{u}) (converts : Reflexive host)

private abbrev old := SignatureNativeDependentGuardedCellInitiality.rule P seed
private abbrev entry := SignatureNativeDependentGuardedCellInitiality.entry P seed
private abbrev motions := SignatureNativeDependentGuardedCellInitiality.motions P seed
private abbrev face := single.{u} false

private def named : Target (entry P seed) host (site P seed) (.variable 1) where
  code := sourceCode seed
  checked := rfl
  index := Morphism.id _
  names X :=
    (Russell.classify_decodeFibrant (((site P seed).chart X).thenMap (sourceCode seed).name)).symm.trans
      ((congrArg Fibrant.classify (result_reads P seed X)).trans
        ((SignatureNativeCodeLineGeometry.classify_reindex ((entry P seed).family X) (Map.identityMap _)).symm))

private def read : ValueRead (motions P seed) host (onFace (site P seed) face) (.variable 0) where
  lexical := .core (.member (sourceCode seed).name (sourceMember seed))
  checked := checkedBoundary seed host
  code := (sourceCode seed).name
  member := sourceMember seed
  erased := rfl
  native := (old P seed).boundary
  observes X :=
    (boundary_reads P seed X).symm.trans
      (congrArg ((old P seed).boundary.map X).thenMap
        (SignatureKaposiKovacsDisplayedPathOverChange.ambient_universal seed.family
          ((entry P seed).family X) ((profile P).map X) rfl))

private def clause : Clause (named P seed host) (motions P seed) where
  face := face
  written := .variable 0
  read := read P seed host
  selected := sourceMember seed
  checked := (host.identity.member_eq_some (sourceMember seed) (sourceMember seed)).mpr
    ⟨converts (sourceCode seed).name, rfl⟩
  atIndex := (old P seed).describes

private def checked : Checked host (sourceScope seed) (.variable 0) (sourceCode seed).name :=
  ⟨(read P seed host).lexical, checkedBoundary seed host, sourceMember seed, rfl⟩

private theorem cover : Cover face (fun _ : PUnit.{u+1} => (clause P seed host converts).face) :=
  ⟨fun _ => ⟨fun appears => ⟨PUnit.unit, appears⟩, fun ⟨_, appears⟩ => appears⟩⟩

private def presentation : Presentation (motion := motions P seed) (named P seed host) face PUnit.{u+1} :=
  generateSameSource (checked P seed host) (Rechecks.variableSlot (checked P seed host))
    (fun _ => clause P seed host converts) face (cover P seed host converts) (fun _ => rfl)

abbrev formed := TypeForm.decoded (sourceCode seed)

/-- The source constructor and its sole signed clause use the actual
    original checker variables, rather than precomputed lexical charts. -/
def head : CheckedHead.{u,u} host (site P seed) (.decode (.variable 1)) (formed seed) where
  recipe := .decoded (named P seed host).checked
  terminalScope := sourceScope seed
  terminalSite := site P seed
  resultSource := .variable 1
  result := arity P
  seed := entry P seed
  motions := motions P seed
  named := named P seed host
  opened := .done _ _
  originalIndex := Morphism.id _
  retainedIndex := Morphism.ext rfl
  face := face
  clauses := PUnit.{u+1}
  boundary := presentation P seed host converts

private abbrev compiled := SignatureNativeCheckedGuardedTelescope.rule (head P seed host converts)

private def cellChart (X : P.models.Obj) :
    Iso (Product ((totals P.paths).space X) Clock.{u}) ((compiled P seed host converts).input.space X) where
  forward := ⟨fun point => name P point.1 point.2, fun _ _ => funext fun part => by cases part <;> rfl⟩
  backward := ⟨fun point => (point .argument, point .clock), fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := funext fun slot => by cases slot <;> rfl

private abbrev signed X := pullFace face (snd ((totals P.paths).space X) Clock.{u})

private def faceChart (X : P.models.Obj) :
    Iso (faceContext (signed P X)) ((compiled P seed host converts).guard.space X) where
  forward := ⟨fun point => ⟨(cellChart P seed host converts X).forward.apply point.val, by
      change face.Holds point.val.2
      exact point.property⟩,
    fun point sub => Subtype.ext ((cellChart P seed host converts X).forward.natural point.val sub)⟩
  backward := ⟨fun point => ⟨(cellChart P seed host converts X).backward.apply point.val, by
      change face.Holds (point.val .clock)
      exact point.property⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext ((cellChart P seed host converts X).forward_backward point.val)

/-- At every model the actual proper lower attaching face lifts,
    without a fibrancy assumption on the moving earlier total. -/
theorem guard_lifts (X : P.models.Obj) : Lifts ((compiled P seed host converts).includeGuard.map X) :=
  of_square (inclusion (signed P X)) ((compiled P seed host converts).includeGuard.map X)
    (faceChart P seed host converts X) (cellChart P seed host converts X)
    (Map.equal_of_apply_eq fun _ => rfl) (guardLifts ((totals P.paths).space X))

variable (smallBase : Small.{u} B)

private def geometry : ResultGeometry (P := P) (arity P) where
  supports := P.generated_supported (site P seed).generated
  small := aritySmall P smallBase
  uniform f mark := productUniform (parts P) f fun
    | .argument => Classical.choice (SignatureNativeDependentSorts.Marked.total (P.coreMarked mark))
    | .clock => UniformFillers.identity _ Cofibrations.original

private def ready : Admission (head P seed host converts) where
  result := geometry P seed smallBase
  beforeSmall := aritySmall P smallBase
  beforeUniform f _ := SignatureNativeCheckedOpeningUniformity.ofCartesian f (Morphism.id (arity P))
    (SignatureNativeCheckedOpeningCartesian.identity f (arity P))
  seed f _ := fixedReindex (profile P) seed.family f

section Tape

variable (stage : Stage (B := B)) (smallStage : Small.{u} B) (seed : Model Clock.{u}) (host : Host.{u}) (converts : Reflexive host)

abbrev following : Continuation stage (site stage.old seed) (head stage.old seed host converts) :=
  SignatureNativeAttachmentLexicalContinuation.ofLeftLifting stage (site stage.old seed)
    (head stage.old seed host converts) (guard_lifts stage.old seed host converts)

abbrev reached : Stage (B := B) :=
  install (head stage.old seed host converts) (ready stage.old seed host converts smallStage) stage rfl

/-- Run the actual checked tape with its automatically generated
    lexical continuation over the original signed guard. -/
def tape : Tape host (site stage.old seed) [.decode (.variable 1)]
    (reached stage smallStage seed host converts) ((sourceScope seed).bind (formed seed)) :=
  .next (head stage.old seed host converts) (ready stage.old seed host converts smallStage)
    (following stage seed host converts) (Tape.finish (first := reached stage smallStage seed host converts)
      (starting := (sourceScope seed).bind (formed seed)) (following stage seed host converts).site)

def certified := (tape stage smallStage seed host converts).certified

end Tape
end
end NatCubical.Glue.Sections.SignatureNativeSignedGuardContinuationExample
