import CubicalSignatureOutputGeneratedGuardDriver

namespace NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver.MethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureLexicalTypeClosure (Value)

universe m u v

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token}
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  {initial : State.{u} Value} {locations : Index → Location current (registry := registry) written}

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable {requests : ∀ position (located : Reached position), Request sorts current.carrier VarLabel located.val.1 located.val.2}
  {profiles : Profiles current initial locations requests}
  (reader : MethodReader.{m,u,v} current initial locations requests profiles)
  (allowed : BetaSites (sites current initial locations requests profiles) → Prop)

/-- Gate the original option reader on a source condition while keeping
    its witness type and symbolic projection. -/
def onlyWhen : MethodReader.{m,u,v} current initial locations requests profiles where
  Read := reader.Read
  read := fun position => by classical exact if allowed position then reader.read position else none
  symbolic := reader.symbolic

theorem onlyWhen_read_allowed (position : BetaSites (sites current initial locations requests profiles))
    (accept : allowed position) : (reader.onlyWhen allowed).read position = reader.read position := by
  exact ite_eq_left accept

theorem onlyWhen_blocked (position : BetaSites (sites current initial locations requests profiles))
    (reject : ¬ allowed position) : (reader.onlyWhen allowed).read position = none := by
  exact ite_eq_right reject

theorem onlyWhen_none_of_none (position : BetaSites (sites current initial locations requests profiles))
    (missing : reader.read position = none) : (reader.onlyWhen allowed).read position = none := by
  simp [onlyWhen, missing]

theorem onlyWhen_some_iff (position : BetaSites (sites current initial locations requests profiles))
    (found : reader.Read position) :
    (reader.onlyWhen allowed).read position = some found ↔ allowed position ∧ reader.read position = some found := by
  classical
  by_cases accept : allowed position
  · rw [reader.onlyWhen_read_allowed allowed position accept]
    exact ⟨fun actual => ⟨accept, actual⟩, And.right⟩
  · rw [reader.onlyWhen_blocked allowed position accept]
    constructor
    · intro rejected
      cases rejected
    · intro actual
      exact (accept actual.1).elim

theorem onlyWhen_replay (position : BetaSites (sites current initial locations requests profiles))
    {found : reader.Read position} (accept : allowed position) (checked : reader.read position = some found) :
    (reader.onlyWhen allowed).read position = some found :=
  (reader.onlyWhen_read_allowed allowed position accept).trans checked

end

end NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver.MethodReader
