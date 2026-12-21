import CubicalSignatureOutputGeneratedGuardDriver
import CubicalSignatureOutputClosureMethods

namespace NatCubical.Glue.Sections.SignatureOutputRepresentedMethodDriver

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputGeneratedGuardDriver (MethodReader AcceptedWithMethod Reification basedReaders compileWithMethod
  compileWithMethod_replay)
open SignatureInferredComputationAssembly (BetaSites)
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
set_option hygiene false in
local notation "Readings" => fun profiles : ProfilesAt => fun position => (profiles position).1.val.2
set_option hygiene false in
local notation "Checks" => fun profiles : ProfilesAt => fun position => (profiles position).2
set_option hygiene false in
local notation "Tuples" => fun profiles : ProfilesAt => fun position => provides position (profiles position).1

set_option hygiene false in
local notation "Spelling" => fun profiles : ProfilesAt => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (profiles index).1.val.1) ((Readings) profiles)
  (fun index => requests index (profiles index).1) ((Checks) profiles)

variable (profiles : ProfilesAt)

-- These are representations of lexical function values at the actual
-- reached computation. The method body is inferred from those values.
def CapturesFor (position : BetaSites (Sites profiles)) : Type (m + 1) := by
  subst registry
  exact SignatureOutputClosureMethods.CapturesAt printing (Sites profiles) position ((Spelling) profiles position)
    ((Readings) profiles position.val) ((Checks) profiles position.val) rfl ((Tuples) profiles position.val)

variable (captures : ∀ position, Option (CapturesFor current initial locations requests provides printing registryExact profiles position))

def closureMethodReader : MethodReader current initial locations requests profiles := by
  subst registry
  exact {
    Read := fun position => Σ captured : CapturesFor current initial locations requests provides printing rfl profiles position,
      SignatureOutputClosureMethods.ReadAt printing (Sites profiles) position ((Spelling) profiles position)
        ((Readings) profiles position.val) ((Checks) profiles position.val) rfl ((Tuples) profiles position.val) captured
    read := fun position =>
      match captures position with
      | none => none
      | some captured =>
        (SignatureOutputClosureMethods.readAt printing (Sites profiles) position ((Spelling) profiles position)
          ((Readings) profiles position.val) ((Checks) profiles position.val) rfl ((Tuples) profiles position.val) captured).map
          fun checked => ⟨captured, checked⟩
    symbolic := fun position found => SignatureOutputClosureMethods.ReadAt.symbolic printing (Sites profiles) position
      ((Spelling) profiles position) ((Readings) profiles position.val) ((Checks) profiles position.val) rfl
      ((Tuples) profiles position.val) found.1 found.2
  }

def methodReader :=
  (basedReaders current initial locations requests profiles printing registryExact).orElse
    (closureMethodReader current initial locations requests provides printing registryExact profiles captures)

variable (reifyFamily : ∀ profiles : ProfilesAt, Reification current initial locations requests profiles)
  (representations : ∀ (profiles : ProfilesAt) position,
    Option (CapturesFor current initial locations requests provides printing registryExact profiles position))

set_option hygiene false in
local notation "Readers" => fun profiles =>
  methodReader current initial locations requests provides printing registryExact profiles (representations profiles)

abbrev Accepted :=
  AcceptedWithMethod current initial locations requests provides reifyFamily (Readers)

/-- Run the same declaration and guard checks, with represented
positive applications and both forms of external application available as methods. -/
abbrev compileWithRepresentedMethods : Option
    (Accepted current initial locations requests provides printing registryExact reifyFamily representations) :=
  compileWithMethod current initial locations requests provides reifyFamily (Readers)

theorem compileWithRepresentedMethods_replay
    (accepted : Accepted current initial locations requests provides printing registryExact reifyFamily representations) :
    compileWithRepresentedMethods current initial locations requests provides printing registryExact reifyFamily representations =
      some accepted :=
  compileWithMethod_replay current initial locations requests provides reifyFamily (Readers) accepted

end
end NatCubical.Glue.Sections.SignatureOutputRepresentedMethodDriver
