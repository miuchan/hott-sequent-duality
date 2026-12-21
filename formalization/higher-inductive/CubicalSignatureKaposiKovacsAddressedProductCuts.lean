import CubicalSignatureKaposiKovacsAddressedProductFormation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedProductCuts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (historical_result moved_domain_exact)
open SignatureKaposiKovacsPairedProductTails (Related advance_rechecks)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) {old next : Scope.{u}} (move : ScopeChange old next) (admitted : Admits move.base)

include kernel admitted in
/-- Cut using the retained heads. The primitive still checks the whole
    function code and the selected external argument domain literally. -/
theorem cut_rechecks {before : Host.ComputedProductProvenance old} {after : Host.ComputedProductProvenance next}
    (provenance : Related move.rename.change before after) {first : Value old.total} {shifted : Value next.total}
    (values : ValueChart move.rename.change first shifted) (token : Nat) :
    ReadAgrees (ValueChart move.rename.change) (source.smallApplyComputed old first token (fun _ => some before.head))
      (target.smallApplyComputed next shifted token (fun _ => some after.head)) := by
  classical
  intro result accepted
  have relatedNames := SignatureKaposiKovacsProductOperandCatalogue.related_code provenance
  obtain ⟨head, _⟩ := provenance
  let compared := head.normalized
  cases values with
  | bound histories =>
    cases histories
    unfold Host.smallApplyComputed at accepted
    obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
    cases impossible
  | core values =>
    cases values with
    | code | line =>
      unfold Host.smallApplyComputed at accepted
      obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
      cases impossible
    | @member oldCode newCode oldMember newMember charts =>
      unfold Host.smallApplyComputed at accepted
      obtain ⟨⟨external, argument⟩, selected, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      simp only [Option.bind_eq_bind, Option.bind_some] at accepted
      by_cases oldName : before.head.substitution.thenMap before.head.product.form.name = oldCode
      · rw [dite_eq_left oldName] at accepted
        by_cases oldDomain : external.reindex old.parameters = before.head.product.domain.reindex before.head.substitution
        · rw [dite_eq_left oldDomain] at accepted
          cases Option.some.inj accepted
          have newName : after.head.substitution.thenMap after.head.product.form.name = newCode :=
            relatedNames.trans
              ((congrArg move.rename.change.thenMap oldName).trans charts.code_exact.symm)
          have newDomain := moved_domain_exact move before.head.product after.head.product before.head.substitution
            after.head.substitution compared external oldDomain
          have checked := Host.smallApplyComputed_replays target next newMember (fun _ => some after.head) after.head
            rfl newName (move.externalArgument external argument) (kernel.arguments admitted selected) newDomain
          exact ⟨_, checked, .core (.member (historical_result move before.head.product after.head.product
            before.head.substitution after.head.substitution compared oldName newName charts external argument oldDomain))⟩
        · rw [dite_eq_right oldDomain] at accepted
          cases accepted
      · rw [dite_eq_right oldName] at accepted
        cases accepted

/-- The value and the available continuation after a checked cut. -/
structure State (scope : Scope.{u}) where
  value : Value scope.total
  provenance : Option (Host.ComputedProductProvenance scope)

def step (host : Host.{u}) (scope : Scope.{u}) (state : State scope) (token : Nat) : Option (State scope) :=
  state.provenance.bind fun head =>
    (host.smallApplyComputed scope state.value token (fun _ => some head.head)).map fun result =>
      ⟨result, host.advanceProduct scope head token result⟩

def State.Along (change : Map next.total old.total) (first : State old) (shifted : State next) : Prop :=
  ValueChart change first.value shifted.value ∧
    ReadAgrees (Related change) first.provenance shifted.provenance

include kernel admitted in
theorem step_rechecks {first : State old} {shifted : State next} (states : State.Along move.rename.change first shifted)
    (token : Nat) : ReadAgrees (State.Along move.rename.change) (step source old first token) (step target next shifted token) := by
  intro result accepted
  obtain ⟨head, headAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨value, valueAt, rfl⟩ := Option.map_eq_some_iff.mp cut
  obtain ⟨movedHead, movedHeadAt, provenance⟩ := states.2 head headAt
  obtain ⟨moved, movedAt, chart⟩ := cut_rechecks kernel move admitted provenance states.1 token value valueAt
  refine ⟨⟨moved, target.advanceProduct next movedHead token moved⟩, Option.bind_eq_some_iff.mpr ?_, chart, ?_⟩
  · exact ⟨movedHead, movedHeadAt, Option.map_eq_some_iff.mpr ⟨moved, movedAt, rfl⟩⟩
  · exact fun _ accepted => advance_rechecks kernel move admitted provenance chart accepted

/-- Run the primitive with the retained checked continuation at each step. -/
def run (host : Host.{u}) (scope : Scope.{u}) : State scope → List Nat → Option (State scope)
  | state, [] => some state
  | state, token :: rest => (step host scope state token).bind fun advanced => run host scope advanced rest

include kernel admitted in
theorem run_rechecks (tokens : List Nat) {first : State old} {shifted : State next}
    (states : State.Along move.rename.change first shifted) :
    ReadAgrees (State.Along move.rename.change) (run source old first tokens) (run target next shifted tokens) := by
  induction tokens generalizing first shifted with
  | nil =>
    intro result read
    cases Option.some.inj read
    exact ⟨shifted, rfl, states⟩
  | cons token rest ih =>
    intro result read
    obtain ⟨oldStep, actual, saved⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨newStep, accepted, paired⟩ := step_rechecks kernel move admitted states token oldStep actual
    obtain ⟨moved, completed, compared⟩ := ih paired result saved
    exact ⟨moved, Option.bind_eq_some_iff.mpr ⟨newStep, accepted, completed⟩, compared⟩

/-- When the original native checker uses the selected computed
    fallback, the addressed step returns that exact native value. -/
theorem step_native {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm}
    {first value : Value scope.total} {entry : Host.ComputedProductProvenance scope} {token : Nat}
    (firstAt : RawTerm.elaborate host scope function = some first)
    (entryAt : RawTerm.readComputedProductProvenance host scope function = some entry)
    (ordinaryMiss : host.smallApplyWithOrigin scope first token = none)
    (accepted : RawTerm.elaborate host scope (.infinitaryApply function token) = some value) :
    step host scope ⟨first, some entry⟩ token = some ⟨value, host.advanceProduct scope entry token value⟩ := by
  rw [RawTerm.elaborate, firstAt, Option.bind_eq_bind, Option.bind_some, ordinaryMiss, Option.orElse_none, entryAt, Option.map_some] at accepted
  unfold step
  rw [Option.bind_some, accepted]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedProductCuts
