import CubicalSignatureFormedBinderReplay
import CubicalSignatureMemberConversionReplay
import CubicalSignatureNativeOccurrenceChecks

namespace NatCubical.Glue.Sections.SignatureFormedMotiveReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open BasedIdentity (PointedMap)
open SignatureIdentityCompiler SignatureSurface SignatureBasedJReplay
open SignatureBasedInputCharts (prepared_methods_coordinates)
open SignatureBasedSourceReindex (binderOf pointed forgetMap memberCoordinates universeRead)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (Aligned ScopeMap)
open SignatureFormedValueReplay (CoreChart ValueChart respectsWeakening)
open SignatureFormedBinderReplay (respectsBasedLocals)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureLexicalTypeClosure (Value)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeOccurrenceChecks (RecheckInputs)

universe m u

noncomputable section

variable {Γ Δ : Context.{u}}

abbrev Prepared (binder : Binder Γ) :=
  (motive : MotiveJudgement binder) × (Expr motive.code × Expr motive.method)

theorem prepared_code_exact (host : Host.{u}) {binder : Binder Γ}
    (type : Term binder.scope russellUniverse.{u}) {method : Synthesized Γ} {prepared : Prepared binder}
    (found : Binding.motive host binder type method = some prepared) :
    prepared.1.code = type.name := by
  cases method with
  | code _ => cases found
  | codePath _ _ => cases found
  | member _ _ =>
    unfold Binding.motive at found
    obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp found
    exact (congrArg (fun (prepared : Prepared binder) => prepared.1.code) (Option.some.inj selected)).symm

theorem member_coordinates {change : Map Δ Γ} {old : Synthesized Γ} {next : Synthesized Δ}
    (related : CoreChart change old next) :
    memberCoordinates next = (memberCoordinates old).map change.thenMap := by
  cases related with
  | code _ => rfl
  | member names => exact congrArg some names.observed
  | line _ => rfl

section Preparation

variable {change : Map Δ Γ} {old : Binder Γ}

theorem expected_code_along {target : Binder Δ}
    (base : PointedMap target.pointed old.pointed change)
    {oldType : Term old.scope russellUniverse.{u}} {newType : Term target.scope russellUniverse.{u}}
    (body : newType.name = base.basedMap.thenMap oldType.name) :
    target.refl.thenMap newType.name = change.thenMap (old.refl.thenMap oldType.name) := by
  apply Map.equal_of_apply_eq
  intro degree entry
  exact (congrArg (fun name => name.apply (target.refl.apply entry)) body).trans
    (congrArg oldType.name.apply (base.refl entry))

variable (source target : Host.{u}) (converts : ConversionReplay source target)
  {shifted : Binder Δ} (base : PointedMap shifted.pointed old.pointed change)
  {oldType : Term old.scope russellUniverse.{u}} {newType : Term shifted.scope russellUniverse.{u}}
  {oldMethod : Synthesized Γ} {newMethod : Synthesized Δ} {prepared : Prepared old}

include converts in
/-- Replay the actual method conversion at the two reflexivity
substitutions of the selected motive body. -/
theorem method_premise_along
    (body : newType.name = base.basedMap.thenMap oldType.name)
    (method : CoreChart change oldMethod newMethod)
    (permitted : Binding.MethodPremise source old oldType oldMethod) :
    Binding.MethodPremise target shifted newType newMethod := by
  cases method with
  | code _ => cases permitted
  | line _ => cases permitted
  | member named =>
    exact converts change named.code_exact (expected_code_along base body) permitted

include converts in
/-- Actual target motive preparation succeeds from the independent
named readings of its body and method. It keeps both the motive code
and the entire decoded method chart. -/
theorem motive_replays
    (body : CoreChart base.basedMap (.code oldType) (.code newType))
    (method : CoreChart change oldMethod newMethod)
    (found : Binding.motive source old oldType oldMethod = some prepared) :
    ∃ moved : Prepared shifted,
      Binding.motive target shifted newType newMethod = some moved ∧
      base.basedMap.thenMap prepared.1.code = moved.1.code ∧
      moved.1.method.thenMap (universeRead moved.1.code) =
        (change.thenMap prepared.1.method).thenMap (universeRead prepared.1.code) := by
  have name : newType.name = base.basedMap.thenMap oldType.name := by
    cases body with
    | code exactCode => exact exactCode
  have permitted := (Binding.motive_succeeds source old oldType oldMethod).mp ⟨prepared, found⟩
  have replay := method_premise_along source target converts base name method permitted
  obtain ⟨moved, selected⟩ := (Binding.motive_succeeds target shifted newType newMethod).mpr replay
  have oldCode := prepared_code_exact source oldType found
  have newCode := prepared_code_exact target newType selected
  refine ⟨moved, selected, (congrArg base.basedMap.thenMap oldCode).trans (name.symm.trans newCode.symm), ?_⟩
  rcases prepared with ⟨oldData, oldBody, oldCase⟩
  rcases moved with ⟨newData, newBody, newCase⟩
  exact prepared_methods_coordinates change source target found selected (member_coordinates method)

end Preparation

/-- Open the actual new motive binder. Both fresh locals and the
previous locals are compared by the native based square. -/
def motiveScope (host : Host.{u}) (external : SignatureExternalProducts.Host.{u})
    {before after : State.{u} Value} (scope : ScopeMap ValueChart before after) (binder : Binder before.context) :
    ScopeMap ValueChart (before.based (SignatureCompleteSignature.termAdapter host external) binder)
      (after.based (SignatureCompleteSignature.termAdapter host external) (binderOf scope.change binder)) :=
  let over := forgetMap scope.change binder
  let locals := respectsBasedLocals scope.change binder
  ⟨over.value, .cons locals.1 (.cons locals.2 (scope.under over respectsWeakening).locals)⟩

section Inputs

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "HostAt" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter HostAt external
set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "ReadCore" => coreReadWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "CheckedInputs" => InputsWithOutput registry environment external full supplier Adapter output

variable (converts : ConversionReplay HostAt HostAt)
  {before after : State.{u} Value} (change : Map after.context before.context)
  {point motive method : Raw} (original : CheckedInputs before.context before.locals point motive method)

set_option hygiene false in
local notation "NextBinder" => binderOf change original.binder
set_option hygiene false in
local notation "Base" => pointed change original.binder

/-- Construct the actual selected inputs for the native checker.
Each input is read at its written source and the resulting motive
is the one that the target preparation actually selects. -/
def recheckInputs_of_reads {start methodValue : Synthesized after.context}
    {type : Term (NextBinder).scope russellUniverse.{u}}
    (pointRead : ReadCore after.context after.locals point = some start)
    (pointChart : CoreChart change original.start start)
    (motiveRead : ReadCore (NextBinder).scope ((Adapter).extendBinder (NextBinder) after.locals) motive = some (.code type))
    (bodyChart : CoreChart (Base).basedMap (.code original.type) (.code type))
    (methodRead : ReadCore after.context after.locals method = some methodValue)
    (methodChart : CoreChart change original.methodValue methodValue) :
    RecheckInputs change original :=
  let found := motive_replays HostAt HostAt converts (Base) bodyChart methodChart original.preparedRead
  let chosen := Classical.choose found
  let exactRead := Classical.choose_spec found
  let target : CheckedInputs after.context after.locals point motive method :=
    { start := start
      pointRead := pointRead
      binder := NextBinder
      binderRead := (pointChart.point_chart original.binderRead).binder_exact original.binderRead
      type := type
      motiveRead := motiveRead
      methodValue := methodValue
      methodRead := methodRead
      motiveJudgement := chosen.1
      bodyExpr := chosen.2.1
      methodExpr := chosen.2.2
      preparedRead := exactRead.1 }
  ⟨target, ⟨Base, exactRead.2.1, member_coordinates methodChart⟩⟩

set_option hygiene false in
local notation "Opened" scope:arg => motiveScope HostAt external scope original.binder
set_option hygiene false in
local notation "PreviousScope" => before.based (Adapter) original.binder
set_option hygiene false in
local notation "NextScope" scope:arg => after.based (Adapter) (binderOf (scope).change original.binder)

include converts in
/-- Replay only the three proper input subterms in their actual scopes.
The motive reply is indexed by the opened binder's fresh lexical values. -/
theorem recheckInputs_of_children_exact (scope : ScopeMap ValueChart before after)
    (pointReplay : ReadAgrees (CoreChart scope.change)
      (ReadCore before.context before.locals point) (ReadCore after.context after.locals point))
    (bodyReplay : ReadAgrees (CoreChart (Opened scope).change)
      (ReadCore (PreviousScope).context (PreviousScope).locals motive)
      (ReadCore (NextScope scope).context (NextScope scope).locals motive))
    (methodReplay : ReadAgrees (CoreChart scope.change)
      (ReadCore before.context before.locals method) (ReadCore after.context after.locals method)) :
    ∃ selected : RecheckInputs scope.change original,
      CoreChart scope.change original.start selected.target.start ∧
        selected.target.binder = binderOf scope.change original.binder ∧
        HEq selected.charts.base (pointed scope.change original.binder) := by
  obtain ⟨start, startRead, startChart⟩ := pointReplay original.start original.pointRead
  obtain ⟨methodValue, methodRead, methodChart⟩ := methodReplay original.methodValue original.methodRead
  obtain ⟨entry, bodyRead, bodyChart⟩ := bodyReplay (.code original.type) original.motiveRead
  obtain ⟨type, rfl, _⟩ := bodyChart.code_name
  exact ⟨recheckInputs_of_reads converts scope.change original startRead startChart bodyRead bodyChart methodRead methodChart,
    startChart, rfl, HEq.rfl⟩

include converts in
/-- The three proper child replies suffice to build target inputs. -/
theorem recheckInputs_of_children (scope : ScopeMap ValueChart before after)
    (pointReplay : ReadAgrees (CoreChart scope.change)
      (ReadCore before.context before.locals point) (ReadCore after.context after.locals point))
    (bodyReplay : ReadAgrees (CoreChart (Opened scope).change)
      (ReadCore (PreviousScope).context (PreviousScope).locals motive)
      (ReadCore (NextScope scope).context (NextScope scope).locals motive))
    (methodReplay : ReadAgrees (CoreChart scope.change)
      (ReadCore before.context before.locals method) (ReadCore after.context after.locals method)) :
    Nonempty (RecheckInputs scope.change original) := by
  obtain ⟨selected, _⟩ := recheckInputs_of_children_exact converts original scope pointReplay bodyReplay methodReplay
  exact ⟨selected⟩

include converts in
/-- Apply a recursive native core replayer to the same three inputs. -/
theorem recheckInputs_of_core_replay (scope : ScopeMap ValueChart before after)
    (replay : ∀ {entered shifted : State.{u} Value} (over : ScopeMap ValueChart entered shifted)
      (source : Raw), ReadAgrees (CoreChart over.change)
        (ReadCore entered.context entered.locals source) (ReadCore shifted.context shifted.locals source)) :
    Nonempty (RecheckInputs scope.change original) :=
  recheckInputs_of_children converts original scope (replay scope point) (replay (Opened scope) motive) (replay scope method)

end Inputs

end
end NatCubical.Glue.Sections.SignatureFormedMotiveReplay
