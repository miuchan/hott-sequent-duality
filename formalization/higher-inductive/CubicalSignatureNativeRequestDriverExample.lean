import CubicalSignatureNativeRequestDriver
import CubicalSignatureReflJMethodExample

namespace NatCubical.Glue.Sections.SignatureNativeRequestDriverExample

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputGeneratedGuardDriver (Reification)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureOutputLocatedMethodDriver (Accepted compileWithLocatedMethods)
open SignatureNativeRequestDriver (Reader Ready prepare prepare_replay)

universe m u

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
local notation "Place" site:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations site

variable {requests : ∀ site (place : Place site), Request sorts current.carrier VarLabel place.val.1 place.val.2}
  {provides : ∀ site (place : Place site), (requests site place).ProvidesInputs}
  {printing : Printing current.stage} {registryExact : registry = printing.registry current.stage}
  {reify : ∀ profiles : Profiles current initial locations requests, Reification current initial locations requests profiles}
  {representations : ∀ profiles : Profiles current initial locations requests, ∀ position,
    Option (CapturesFor current initial locations requests provides printing registryExact profiles position)}

set_option hygiene false in
local notation "Read" => Reader (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations

private def retainedRequests : Read := fun site place => some ⟨requests site place, provides site place⟩

private def omitRequest [DecidableEq Index] (blocked : Index) : Read := fun site place =>
  if site = blocked then none else retainedRequests (provides := provides) site place

private abbrev PreservesRequestGate [DecidableEq Index]
    {installed : Accepted current initial locations requests provides printing registryExact reify representations}
    (_compiled : compileWithLocatedMethods current initial locations requests provides printing registryExact reify representations =
      some installed) (blocked : Index) : Prop :=
  (prepare current initial locations (retainedRequests (provides := provides))).isSome ∧
    prepare current initial locations (omitRequest (provides := provides) blocked) = none

private theorem original_requests [DecidableEq Index]
    {installed : Accepted current initial locations requests provides printing registryExact reify representations}
    (compiled : compileWithLocatedMethods current initial locations requests provides printing registryExact reify representations =
      some installed) (blocked : Index) : PreservesRequestGate compiled blocked := by
  let kept : Ready current initial locations (retainedRequests (provides := provides)) := fun position =>
    ⟨(installed.profiles position).1, ⟨_, provides position (installed.profiles position).1⟩, rfl, (installed.profiles position).2⟩
  refine ⟨Option.isSome_of_eq_some (prepare_replay current initial locations _ kept), ?_⟩
  cases found : prepare current initial locations (omitRequest (provides := provides) blocked) with
  | none => rfl
  | some ready =>
    have impossible := (ready blocked).selected
    simp [omitRequest] at impossible

/-- A checked source with a J child under reflexivity prepares its
    original requests. Deliberately declining the real parent request
    makes the partial-reader driver fail. -/
theorem refl_j_requests_require_the_parent :
    PreservesRequestGate SignatureReflJMethodExample.written_refl_j_compiles false :=
  original_requests SignatureReflJMethodExample.written_refl_j_compiles false

end
end NatCubical.Glue.Sections.SignatureNativeRequestDriverExample
