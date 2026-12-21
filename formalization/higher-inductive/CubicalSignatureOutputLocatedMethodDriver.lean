import CubicalSignatureLocatedMethodReader
import CubicalSignatureMethodReaderGate

namespace NatCubical.Glue.Sections.SignatureOutputLocatedMethodDriver

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputGeneratedGuardDriver (MethodReader AcceptedWithMethod Reification compileWithMethod compileWithMethod_replay)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureLocatedClosureDispatch (FiniteNumberingReader noFiniteNumbering)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (provides : ∀ position (located : Reached position), (requests position located).ProvidesInputs)
  (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)

set_option hygiene false in
local notation "ProfilesAt" => Profiles current initial locations requests
set_option hygiene false in
local notation "Sites" => sites current initial locations requests

variable (profiles : ProfilesAt)
  (captures : ∀ position, Option (CapturesFor current initial locations requests provides printing registryExact profiles position))

set_option hygiene false in
local notation "Spelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (profiles index).1.val.1) (fun index => (profiles index).1.val.2)
  (fun index => requests index (profiles index).1) (fun index => (profiles index).2)

/-- Run the position-aware method reader on the original scope's
retained symbols and any interpreted function captures. -/
def locatedReader (finite : FiniteNumberingReader registry := noFiniteNumbering registry) :
    MethodReader current initial locations requests profiles := by
  subst registry
  let entries (position : BetaSites (Sites profiles)) :=
    SignatureOutputClosureMethods.entriesAt printing (Sites profiles) position (Spelling position)
      (profiles position.val).1.val.2 (profiles position.val).2 rfl
      (provides position.val (profiles position.val).1) (captures position)
  exact {
    Read := fun position => SignatureLocatedMethodReader.Supported current printing initial locations requests profiles
      position (Spelling position) (entries position) (finite := finite)
    read := fun position => SignatureLocatedMethodReader.read current printing initial locations requests profiles
      position (Spelling position) (entries position) (finite := finite)
    symbolic := fun _ found => found.body
  }

/-- Finite calls are dispatched by the position-aware reader so the
    callback's registered numbering is retained. -/
def methodReader (finite : FiniteNumberingReader registry := noFiniteNumbering registry) :=
  let previous := SignatureOutputRepresentedMethodDriver.methodReader current initial locations requests provides printing
    registryExact profiles captures
  (previous.onlyWhen (fun position => NoFiniteCall (generatedPair (Sites profiles) position).method)).orElse
    (locatedReader current initial locations requests provides printing registryExact profiles captures (finite := finite))

variable (reifyFamily : ∀ profiles : ProfilesAt, Reification current initial locations requests profiles)
  (representations : ∀ (profiles : ProfilesAt) position,
    Option (CapturesFor current initial locations requests provides printing registryExact profiles position))

set_option hygiene false in
local notation "Readers" finite:arg => fun profiles =>
  methodReader current initial locations requests provides printing registryExact profiles
    (representations profiles) (finite := finite)

abbrev AcceptedWithNumbering (finite : FiniteNumberingReader registry) :=
  AcceptedWithMethod current initial locations requests provides reifyFamily (Readers finite)

abbrev Accepted :=
  AcceptedWithNumbering current initial locations requests provides printing registryExact reifyFamily representations
    (noFiniteNumbering registry)

/-- Run the shared declaration and guard checks at exact descendant
positions. A registered finite reader supplies the native callback's
numbering at each finite call. -/
abbrev compileWithLocatedMethods (finite : FiniteNumberingReader registry := noFiniteNumbering registry) : Option
    (AcceptedWithNumbering current initial locations requests provides printing registryExact reifyFamily representations finite) :=
  compileWithMethod current initial locations requests provides reifyFamily (Readers finite)

theorem compileWithLocatedMethods_replay_numbered (finite : FiniteNumberingReader registry)
    (accepted : AcceptedWithNumbering current initial locations requests provides printing registryExact reifyFamily representations finite) :
    compileWithLocatedMethods current initial locations requests provides printing registryExact reifyFamily representations
        (finite := finite) = some accepted :=
  compileWithMethod_replay current initial locations requests provides reifyFamily (Readers finite) accepted

theorem compileWithLocatedMethods_replay
    (accepted : Accepted current initial locations requests provides printing registryExact reifyFamily representations) :
    compileWithLocatedMethods current initial locations requests provides printing registryExact reifyFamily representations =
      some accepted :=
  compileWithLocatedMethods_replay_numbered current initial locations requests provides printing registryExact reifyFamily representations
    (noFiniteNumbering registry) accepted

end
end NatCubical.Glue.Sections.SignatureOutputLocatedMethodDriver
