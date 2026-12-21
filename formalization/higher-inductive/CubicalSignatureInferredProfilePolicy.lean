import CubicalSignatureOutputLocatedMethodDriver

namespace NatCubical.Glue.Sections.SignatureInferredProfilePolicy

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites)
open SignatureLexicalTypeClosure (Value)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles inferAll inferAll_of_profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)

universe m u p q

section Read

variable {A : Type p} {Payload : A → Type q} (read : Option A)
  {actual : A} (found : read = some actual) (selected : Option (Payload actual))

/-- Supply a dependent result at the index returned by a successful read. -/
noncomputable def chooseAt (candidate : A) : Option (Payload candidate) := by
  classical
  exact if matched : read = some candidate then
    Option.some.inj (found.symm.trans matched) ▸ selected
  else
    none

theorem chooseAt_found {candidate : A} (matched : read = some candidate) :
    chooseAt read found selected candidate = (Option.some.inj (found.symm.trans matched) ▸ selected) := by
  unfold chooseAt
  rw [dite_eq_left matched]

@[simp] theorem chooseAt_exact : chooseAt read found selected actual = selected := by
  rw [chooseAt_found read found selected found]

theorem chooseAt_missing {candidate : A} (missing : read ≠ some candidate) :
    chooseAt read found selected candidate = none := by
  unfold chooseAt
  rw [dite_eq_right missing]

end Read

section Profiles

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

set_option hygiene false in
local notation "ProfilesAt" => Profiles current initial locations requests

variable {actual : ProfilesAt} (found : inferAll current initial locations requests = some actual)

include found in
/-- Every profile supplied to the policy type already carries the
actual scope and request checks. The successful inference fixes it. -/
theorem profile_eq (candidate : ProfilesAt) : actual = candidate :=
  Option.some.inj (found.symm.trans (inferAll_of_profiles current initial locations requests candidate))

/-- Extend data at the actual inferred profiles to the dependent family
consumed by the compiler. This uses uniqueness of the checked profile. -/
def liftPolicy {Policy : ProfilesAt → Sort p} (selected : Policy actual)
    (candidate : ProfilesAt) : Policy candidate :=
  profile_eq current initial locations requests found candidate ▸ selected

@[simp] theorem liftPolicy_exact {Policy : ProfilesAt → Sort p} (selected : Policy actual) :
    liftPolicy current initial locations requests found selected actual = selected := rfl

variable (provides : ∀ position (located : Reached position), (requests position located).ProvidesInputs)
  (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)

set_option hygiene false in
local notation "CapturePolicy" profiles:arg => ∀ (position : BetaSites (sites current initial locations requests profiles)),
  Option (CapturesFor current initial locations requests provides printing registryExact profiles position)

/-- Supply the accepted profile's capture policy through the compiler's
dependent profile callback. -/
def liftCaptures (selected : CapturePolicy actual) (candidate : ProfilesAt) : CapturePolicy candidate :=
  liftPolicy current initial locations requests found (Policy := fun profiles => CapturePolicy profiles) selected candidate

@[simp] theorem liftCaptures_exact (selected : CapturePolicy actual) :
    liftCaptures current initial locations requests found provides printing registryExact selected actual = selected := rfl

/-- The full numbered method reader, including its finite-call guard,
uses the supplied per-site capture policy at the profiles it inferred. -/
theorem locatedMethodReader_exact (selected : CapturePolicy actual) (finite : FiniteNumberingReader registry) :
    SignatureOutputLocatedMethodDriver.methodReader current initial locations requests provides printing registryExact actual
        (liftCaptures current initial locations requests found provides printing registryExact selected actual)
        (finite := finite) =
      SignatureOutputLocatedMethodDriver.methodReader current initial locations requests provides printing registryExact actual
        selected (finite := finite) := by
  rw [liftCaptures_exact current initial locations requests found provides printing registryExact selected]

end Profiles
end NatCubical.Glue.Sections.SignatureInferredProfilePolicy
