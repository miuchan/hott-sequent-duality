import CubicalSignatureNativeRequestReindex
import CubicalSignaturePublicCompilerReindex

namespace NatCubical.Glue.Sections.SignatureNativeRequestInstallation

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureAdmittedFormationReplay (DeclarationReplay TelescopeChart telescope_replay_of_declarations)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Profiles sites)
open SignatureNativeRequestDriver (Reader Ready Accepted compile compile_replay)
open SignatureNativeRequestReindex (Family Queries recheckFamily)
open SignatureLexicalRecheckAssembly (CoreRelation)
open SignatureAdmittedLocatorReplay (EdgeReplay)
open SignatureAdmittedLexicalReplay (PrimitiveRules BasedRecursion)
open SignatureOutputGeneratedGuardDriver (Reification)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureOutputLocatedMethodDriver (AcceptedWithNumbering)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureRecheckedInference (SiteChart)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureInstalledBatchReindex (FreeComparison)
open SignaturePublicCompilerReindex (SupportedDomains SupportedReaders SupportedInputs
  compileWithLocatedMethods_free_from_inference)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token) (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier Registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (condition : MapCondition.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reads" state:arg => Reader (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations

set_option hygiene false in
local notation "Host" => fullHostWithOutput Registry environment external full supplier output

variable (readOld : Reads old) (readNext : Reads next)
  (reifyOld : ∀ (ready : Ready current old locations readOld) (profiles : Profiles current old locations ready.requests),
    Reification current old locations ready.requests profiles)
  (reifyNext : ∀ (ready : Ready current next locations readNext) (profiles : Profiles current next locations ready.requests),
    Reification current next locations ready.requests profiles)
  (captureOld : ∀ (ready : Ready current old locations readOld) (profiles : Profiles current old locations ready.requests) position,
    Option (CapturesFor current old locations ready.requests ready.provides printing rfl profiles position))
  (captureNext : ∀ (ready : Ready current next locations readNext) (profiles : Profiles current next locations ready.requests) position,
    Option (CapturesFor current next locations ready.requests ready.provides printing rfl profiles position))
  (oldFinite nextFinite : FiniteNumberingReader Registry)
  (source : Accepted current old locations readOld printing rfl reifyOld captureOld oldFinite)

set_option hygiene false in
local notation "OldReady" => source.1
set_option hygiene false in
local notation "OldInstallation" => source.2
set_option hygiene false in
local notation "CheckedFamily" => Family current environment external full supplier output values condition
  old next locations readOld readNext OldReady

variable (family : CheckedFamily)

set_option hygiene false in
local notation "TargetReady" => family.ready
set_option hygiene false in
local notation "NextInstallation" => AcceptedWithNumbering current next locations (TargetReady).requests (TargetReady).provides
  printing rfl (reifyNext TargetReady) (captureNext TargetReady) nextFinite
set_option hygiene false in
local notation "Compare" after:arg => ∀ position, SiteReplay current environment external full supplier output values
  old next locations (OldReady).requests (TargetReady).requests ((OldInstallation).profiles position) ((after).profiles position)
set_option hygiene false in
local notation "FreeAt" after:arg compared:arg => FreeComparison
  (sites current old locations (OldReady).requests (OldInstallation).profiles)
  (sites current next locations (TargetReady).requests (after).profiles) (fun position => (compared position).allocation)
  (OldInstallation).installed (after).installed current.rows

private theorem installed_charts :
    ∃ charts : ∀ position, SiteChart current environment external full supplier output values old next locations
        (OldReady).requests (TargetReady).requests ((OldInstallation).profiles position) ((TargetReady).profiles position),
      ∀ position, condition (charts position).site.scope.change := by
  have exactProfiles := Accepted.profiles_exact current old locations readOld printing rfl reifyOld captureOld oldFinite source
  rw [exactProfiles]
  exact ⟨family.charts, family.admitted⟩

structure InstallationChecks : Prop where
  domains : SupportedDomains current printing environment external full supplier output values old next locations
      (OldReady).requests (TargetReady).requests (OldReady).provides (reifyOld OldReady) (reifyNext TargetReady)
      (captureOld OldReady) oldFinite OldInstallation condition
  methods : SupportedReaders current printing environment external full supplier output values old next locations
      (OldReady).requests (TargetReady).requests (OldReady).provides (TargetReady).provides (reifyOld OldReady)
      (captureOld OldReady) (captureNext TargetReady) oldFinite nextFinite OldInstallation condition
  inputs : SupportedInputs current printing environment external full supplier output values old next locations
      (OldReady).requests (TargetReady).requests (OldReady).provides (reifyOld OldReady) (captureOld OldReady) oldFinite
      OldInstallation condition

def Success (initial : ReachedScope values condition old next) : Prop :=
  ∃ (target : NextInstallation) (compared : Compare target),
      compile current next locations readNext printing rfl reifyNext captureNext nextFinite = some ⟨TargetReady, target⟩ ∧
      Nonempty (FreeAt target compared) ∧
      Nonempty (TelescopeChart values condition initial (OldInstallation).telescope target.telescope) ∧
      ∀ position, condition (compared position).scope.change

set_option hygiene false in
local notation "ChecksAt" reached:arg => InstallationChecks current printing environment external full supplier output values condition
  old next locations readOld readNext reifyOld reifyNext captureOld captureNext oldFinite nextFinite source reached
set_option hygiene false in
local notation "SuccessAt" reached:arg initial:arg => Success current printing environment external full supplier output values condition
  old next locations readOld readNext reifyOld reifyNext captureOld captureNext oldFinite nextFinite source reached initial
set_option hygiene false in
local notation "Reflexivity" => ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
  environment.localCompiler.identity.converts code code

set_option maxHeartbeats 2300000 in
/-- Re-run the generated-request compiler using the arrived declarations and its actual inferred site family.
    The two installed guarded free models have the existing strict comparison over their original rows. -/
theorem compile_from_rechecked_family
    (initial : ReachedScope values condition old next)
    (declarations : DeclarationReplay Host Host values condition)
    (checks : ChecksAt family) (reflexive : Reflexivity) : SuccessAt family initial := by
  obtain ⟨telescope, declared, ⟨telescopeChart⟩⟩ := telescope_replay_of_declarations Host Host values condition
    declarations initial (OldInstallation).declared
  obtain ⟨charts, admitted⟩ := installed_charts current printing environment external full supplier output values condition
    old next locations readOld readNext reifyOld captureOld oldFinite source family
  obtain ⟨target, compared, _, exactTelescope, models, supported⟩ :=
    compileWithLocatedMethods_free_from_inference current printing environment external full supplier output values old next locations
      (OldReady).requests (TargetReady).requests (OldReady).provides (TargetReady).provides (reifyOld OldReady) (reifyNext TargetReady)
      (captureOld OldReady) (captureNext TargetReady) oldFinite nextFinite OldInstallation condition declared
      (TargetReady).native_inferAll charts admitted checks.domains checks.methods checks.inputs reflexive
  exact ⟨target, compared, compile_replay current next locations readNext printing rfl reifyNext captureNext nextFinite
    ⟨TargetReady, target⟩, models, ⟨exactTelescope.symm ▸ telescopeChart⟩, supported⟩

set_option maxHeartbeats 1200000 in
/-- Replay location and request inference before installing the guards. All the installation premises
    are asked at the family obtained by the actual target reader. -/
theorem compile_rechecked
    (initial : ReachedScope values condition old next) (cores : CoreRelation.{u})
    (declarations : DeclarationReplay Host Host values condition)
    (edges : EdgeReplay Registry environment external full supplier output values condition)
    (laws : PrimitiveRules Registry environment external supplier output values cores condition)
    (based : BasedRecursion Registry environment external full supplier output values cores condition)
    (requests : Queries current environment external full supplier output values condition old next locations readOld readNext)
    (checks : ∀ reached : CheckedFamily, ChecksAt reached) (reflexive : Reflexivity) :
    ∃ reached : CheckedFamily, SuccessAt reached initial := by
  obtain ⟨reached⟩ := recheckFamily current environment external full supplier output values condition old next locations
    readOld readNext cores initial declarations edges laws based requests OldReady
  exact ⟨reached, compile_from_rechecked_family current printing environment external full supplier output values condition
    old next locations readOld readNext reifyOld reifyNext captureOld captureNext oldFinite nextFinite source
    reached initial declarations (checks reached) reflexive⟩

end
end NatCubical.Glue.Sections.SignatureNativeRequestInstallation
