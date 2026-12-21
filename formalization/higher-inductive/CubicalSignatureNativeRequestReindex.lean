import CubicalSignatureNativeRequestDriver
import CubicalSignatureAdmittedInferenceReplay

namespace NatCubical.Glue.Sections.SignatureNativeRequestReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureLexicalRecheckAssembly (CoreRelation)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureAdmittedFormationReplay (DeclarationReplay)
open SignatureAdmittedLocatorReplay (EdgeReplay)
open SignatureAdmittedLexicalReplay (PrimitiveRules BasedRecursion)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located)
open SignatureNativeRequestDriver (Packet Reader Inferred Ready inferAt inferAt_replay prepare prepare_replay)
open SignatureOutputInferredSites (Request)
open SignatureRecheckedInference (LocatedChart SiteChart)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (condition : MapCondition.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" state:arg position:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations position

set_option hygiene false in
local notation "Reads" state:arg => Reader (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

set_option hygiene false in
local notation "ChartAt" before:arg after:arg => LocatedChart current environment external full supplier output values old next locations before after

variable (readOld : Reads old) (readNext : Reads next)

/-- A query at a reached destination. It asks for the actual returned packet and a comparison of its tests. -/
structure Reply {position : Index} (source : Inferred current old locations readOld position)
    (target : Place next position) (chart : ChartAt source.located target) where
  packet : Packet current next locations position target
  found : readNext position target = some packet
  compare : Request.Pullback source.packet.request packet.request source.checked chart.scope.change chart.native.binderMap

def Queries : Prop :=
  ∀ (position : Index) (source : Inferred current old locations readOld position) (target : Place next position)
    (chart : ChartAt source.located target), condition chart.scope.change →
      Nonempty (Reply current environment external full supplier output values old next locations readOld readNext source target chart)

structure Shift {position : Index} (source : Inferred current old locations readOld position) where
  located : Place next position
  chart : ChartAt source.located located
  admitted : condition chart.scope.change
  reply : Reply current environment external full supplier output values old next locations readOld readNext source located chart

namespace Shift

variable {current environment external full supplier output values condition old next locations readOld readNext}
  {position : Index} {source : Inferred current old locations readOld position}

def inferred (shift : Shift current environment external full supplier output values condition
    old next locations readOld readNext source) : Inferred current next locations readNext position :=
  ⟨shift.located, shift.reply.packet, shift.reply.found, shift.reply.compare.checked⟩

end Shift

variable (cores : CoreRelation.{u}) (initial : ReachedScope values condition old next)
  (declarations : DeclarationReplay Host Host values condition)
  (edges : EdgeReplay registry environment external full supplier output values condition)
  (laws : PrimitiveRules registry environment external supplier output values cores condition)
  (based : BasedRecursion registry environment external full supplier output values cores condition)
  (queries : Queries current environment external full supplier output values condition old next locations readOld readNext)

include cores initial declarations edges laws based queries in
set_option maxHeartbeats 750000 in
theorem recheckSite {position : Index} (source : Inferred current old locations readOld position) :
    Nonempty (Shift current environment external full supplier output values condition
      old next locations readOld readNext source) := by
  obtain ⟨target, _, chart, admitted⟩ := SignatureAdmittedInferenceReplay.locateAt_rechecked current environment
    external full supplier output values cores condition old next locations declarations edges laws based initial source.located
  obtain ⟨reply⟩ := queries position source target chart admitted
  exact ⟨⟨target, chart, admitted, reply⟩⟩

variable (source : Ready current old locations readOld)

set_option hygiene false in
local notation "SiteAt" target:arg position:arg => SiteChart current environment external full supplier output values
  old next locations source.requests (Ready.requests target) (source.profiles position) (Ready.profiles target position)

/-- A checked family from the two actual partial readers. Each comparison is with the profile used by the guard compiler. -/
structure Family where
  ready : Ready current next locations readNext
  charts : ∀ position, SiteAt ready position
  admitted : ∀ position, condition (charts position).site.scope.change

include cores initial declarations edges laws based queries in
set_option maxHeartbeats 750000 in
theorem recheckFamily : Nonempty (Family current environment external full supplier output values condition
    old next locations readOld readNext source) := by
  let shift (position : Index) := Classical.choice (recheckSite current environment external full supplier output
    values condition old next locations readOld readNext cores initial declarations edges laws based queries (source position))
  let target : Ready current next locations readNext := fun position => (shift position).inferred
  let charts (position : Index) : SiteAt target position :=
    let found := shift position
    ⟨⟨found.chart.scope, found.chart.lexical, found.chart.native.binderMap, found.reply.compare, rfl⟩,
      found.chart.native, rfl⟩
  exact ⟨⟨target, charts, fun position => (shift position).admitted⟩⟩

namespace Family

variable {current environment external full supplier output values condition old next locations readOld readNext source}
  (family : Family current environment external full supplier output values condition old next locations readOld readNext source)

theorem prepare_exact : prepare current next locations readNext = some family.ready :=
  prepare_replay current next locations readNext family.ready

theorem inferAt_exact (position : Index) : inferAt current next locations readNext position = some (family.ready position) :=
  inferAt_replay current next locations readNext (family.ready position)

end Family

end
end NatCubical.Glue.Sections.SignatureNativeRequestReindex
