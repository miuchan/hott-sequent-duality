import CubicalSignatureInferredParameters

namespace NatCubical.Glue.Sections.SignatureInferredParameters.Reindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Parameters)

universe m u v

variable {J : SortCategory.{m,m}} {SortLabel VarLabel : Type m}
  {sorts : Names SortLabel J.Obj} {labels : Labels VarLabel}
  {Γ : Context.{u}} {Δ : Context.{v}}
  {first : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {next : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Δ}

/-- Test the classifier at the original reached prefix. The old shape
is admissible at the new value, and every alternative at the new
value also satisfies the original classifier. -/
structure ClassificationReplay {scope : PrefixState J VarLabel} {index : Nat}
    {oldCore : Synthesized Γ} (selected : Unique sorts first scope index oldCore)
    (newCore : Synthesized Δ) where
  chosen : next scope.prior scope.names scope.origin index newCore selected.val.shape selected.val.profile
  reflects : ∀ alternative : Candidate sorts next scope index newCore,
    first scope.prior scope.names scope.origin index oldCore alternative.shape alternative.profile

namespace ClassificationReplay

variable {scope : PrefixState J VarLabel} {index : Nat} {oldCore : Synthesized Γ}
  {selected : Unique sorts first scope index oldCore} {newCore : Synthesized Δ}
  (reading : ClassificationReplay (next := next) selected newCore)

def unique : Unique sorts next scope index newCore := by
  refine ⟨⟨selected.val.shape, selected.val.profile, selected.val.reads, reading.chosen⟩, ?_⟩
  intro alternative
  let original : Candidate sorts first scope index oldCore :=
    ⟨alternative.shape, alternative.profile, alternative.reads, reading.reflects alternative⟩
  have equal := selected.property original
  have shape := congrArg Candidate.shape equal
  have profile := congrArg Candidate.profile equal
  rcases alternative with ⟨shape', profile', read, classifies⟩
  change shape' = selected.val.shape at shape
  change profile' = selected.val.profile at profile
  subst shape'
  subst profile'
  rfl

/-- Pointwise agreement of classifiers is sufficient, without asking
for a new uniqueness proof or the result of target inference. -/
theorem ofIff
    (agrees : ∀ shape profile,
      first scope.prior scope.names scope.origin index oldCore shape profile ↔
      next scope.prior scope.names scope.origin index newCore shape profile) :
    ClassificationReplay (next := next) selected newCore :=
  ⟨(agrees _ _).mp selected.val.explains, fun alternative => (agrees _ _).mpr alternative.explains⟩

end ClassificationReplay

variable {keepFirst : Nat → Synthesized Γ → Bool} {keepNext : Nat → Synthesized Δ → Bool}
  {oldLocals : List (Value Γ)} {newLocals : List (Value Δ)}

set_option hygiene false in
local notation "Old" => Trace labels sorts first keepFirst oldLocals
set_option hygiene false in
local notation "New" => Trace labels sorts next keepNext newLocals

variable (next keepNext newLocals) in
/-- At each original trace node, read the actual changed lexical entry
and replay the corresponding erasure or retained classifier branch. -/
inductive Replay :
    ∀ {scope : PrefixState J VarLabel} {indices : List Nat}, Old scope indices → Type (max (m+1) (u+2) (v+2)) where
  | done {scope} : Replay (Trace.done (scope := scope))
  | erased {scope : PrefixState J VarLabel} {index : Nat} {later : List Nat} {oldValue : Value Γ}
      {oldFound : oldLocals[index]? = some oldValue} {oldErased : oldValue.eraseCore = none}
      {tail : Old scope later}
      (value : Value Δ) (found : newLocals[index]? = some value) (erased : value.eraseCore = none)
      (rest : Replay tail) :
      Replay (.erased oldValue oldFound oldErased tail)
  | omitted {scope : PrefixState J VarLabel} {index : Nat} {later : List Nat}
      {oldValue : Value Γ} {oldCore : Synthesized Γ}
      {oldFound : oldLocals[index]? = some oldValue} {oldRead : oldValue.eraseCore = some oldCore}
      {oldOmitted : keepFirst index oldCore = false}
      {tail : Old scope later}
      (value : Value Δ) (found : newLocals[index]? = some value) (core : Synthesized Δ)
      (read : value.eraseCore = some core) (omitted : keepNext index core = false)
      (rest : Replay tail) :
      Replay (.omitted oldValue oldFound oldCore oldRead oldOmitted tail)
  | retained {scope : PrefixState J VarLabel} {index : Nat} {later : List Nat}
      {oldValue : Value Γ} {oldCore : Synthesized Γ}
      {oldFound : oldLocals[index]? = some oldValue} {oldRead : oldValue.eraseCore = some oldCore}
      {oldRetained : keepFirst index oldCore = true}
      {selected : Unique sorts first scope index oldCore}
      {tail : Old (scope.extend labels index selected.val.profile) later}
      (value : Value Δ) (found : newLocals[index]? = some value) (core : Synthesized Δ)
      (read : value.eraseCore = some core) (retained : keepNext index core = true)
      (classified : ClassificationReplay (next := next) selected core) (rest : Replay tail) :
      Replay (.retained oldValue oldFound oldCore oldRead oldRetained selected tail)

variable {scope : PrefixState J VarLabel} {indices : List Nat} (accepted : Old scope indices)

/-- The replay constructs the target trace and preserves both its
written parameter telescope and its final typed scope. -/
structure Replayed (next : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Δ)
    (keepNext : Nat → Synthesized Δ → Bool) (newLocals : List (Value Δ))
    (targetOrder : List Nat := indices) where
  trace : New scope targetOrder
  parameters : trace.parameters = accepted.parameters
  final : trace.final = accepted.final

namespace Replay

def run : ∀ {scope : PrefixState J VarLabel} {indices : List Nat} {accepted : Old scope indices},
    Replay next keepNext newLocals accepted → Replayed accepted next keepNext newLocals indices
  | _, _, _, .done => ⟨.done, rfl, rfl⟩
  | _, _, _, .erased value found notCore remaining =>
    let tail := run remaining
    ⟨.erased value found notCore tail.trace, tail.parameters, tail.final⟩
  | _, _, _, .omitted value found core read skipped remaining =>
    let tail := run remaining
    ⟨.omitted value found core read skipped tail.trace, tail.parameters, tail.final⟩
  | _, _, _, .retained value found core read kept classified remaining =>
    let tail := run remaining
    ⟨.retained value found core read kept classified.unique tail.trace,
      congrArg (Parameters.extend _ _ _ _) tail.parameters, tail.final⟩

end Replay

namespace Replayed

variable {accepted} {targetOrder : List Nat} (result : Replayed accepted next keepNext newLocals targetOrder)

theorem arity : result.trace.parameters.inputs = accepted.parameters.inputs :=
  congrArg Parameters.inputs result.parameters

def raw (slot : accepted.final.Scope) : result.trace.final.Scope :=
  cast (congrArg PrefixState.Scope result.final.symm) slot

def slot (oldSlot : accepted.parameters.inputs.scope.Variable) : result.trace.parameters.inputs.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) result.arity.symm) oldSlot

private theorem align_positions {oldPrefix newPrefix : PrefixState J VarLabel} {oldArity newArity : Arity J}
    (prefixSame : oldPrefix = newPrefix) (aritySame : oldArity = newArity)
    (oldInputs : oldArity = oldPrefix.prior.arity) (newInputs : newArity = newPrefix.prior.arity)
    (slot : oldPrefix.Scope) :
    cast (congrArg (fun a : Arity J => a.scope.Variable) newInputs.symm)
        (newPrefix.prior.position (cast (congrArg PrefixState.Scope prefixSame) slot)) =
      cast (congrArg (fun a : Arity J => a.scope.Variable) aritySame)
        (cast (congrArg (fun a : Arity J => a.scope.Variable) oldInputs.symm) (oldPrefix.prior.position slot)) := by
  cases prefixSame
  cases aritySame
  have proofSame : newInputs = oldInputs := Subsingleton.elim _ _
  cases proofSame
  rfl

/-- The corresponding typed slot is obtained through the unchanged
prefix position, including the chosen arity casts. -/
theorem typedSlot_commutes (rawSlot : accepted.final.Scope) :
    result.trace.typedSlot (result.raw rawSlot) = result.slot (accepted.typedSlot rawSlot) :=
  align_positions result.final.symm result.arity.symm accepted.inputs_exact result.trace.inputs_exact rawSlot

theorem rawSlot_commutes (oldSlot : accepted.parameters.inputs.scope.Variable) :
    result.trace.rawSlot (result.slot oldSlot) = result.raw (accepted.rawSlot oldSlot) := by
  have moves := result.typedSlot_commutes (accepted.rawSlot oldSlot)
  rw [accepted.typed_raw] at moves
  rw [← moves, result.trace.raw_typed]

private theorem move_profile {oldArity newArity : Arity J} (same : oldArity = newArity)
    (slot : oldArity.scope.Variable) :
    let moved := cast (congrArg (fun a : Arity J => a.scope.Variable) same) slot
    (newArity.scope.sort moved, newArity.scope.cube moved) =
      (oldArity.scope.sort slot, oldArity.scope.cube slot) := by
  cases same
  rfl

theorem slot_profile (oldSlot : accepted.parameters.inputs.scope.Variable) :
    (result.trace.parameters.inputs.scope.sort (result.slot oldSlot),
      result.trace.parameters.inputs.scope.cube (result.slot oldSlot)) =
      (accepted.parameters.inputs.scope.sort oldSlot, accepted.parameters.inputs.scope.cube oldSlot) :=
  move_profile result.arity.symm oldSlot

private theorem move_origin {oldPrefix newPrefix : PrefixState J VarLabel} (same : oldPrefix = newPrefix)
    (slot : oldPrefix.Scope) :
    newPrefix.origin (cast (congrArg PrefixState.Scope same) slot) = oldPrefix.origin slot := by
  cases same
  rfl

theorem slot_origin (oldSlot : accepted.parameters.inputs.scope.Variable) :
    result.trace.final.origin (result.trace.rawSlot (result.slot oldSlot)) =
      accepted.final.origin (accepted.rawSlot oldSlot) := by
  rw [result.rawSlot_commutes]
  exact move_origin result.final.symm (accepted.rawSlot oldSlot)

private theorem move_lookup {oldPrefix newPrefix : PrefixState J VarLabel} (same : oldPrefix = newPrefix)
    (name : VarLabel) :
    newPrefix.names.lookup name =
      (oldPrefix.names.lookup name).map (cast (congrArg PrefixState.Scope same)) := by
  cases same
  cases oldPrefix.names.lookup name <;> rfl

theorem inputName_lookup (name : VarLabel) :
    result.trace.inputNames.lookup name = (accepted.inputNames.lookup name).map result.slot := by
  change (result.trace.final.names.lookup name).map result.trace.typedSlot =
    ((accepted.final.names.lookup name).map accepted.typedSlot).map result.slot
  rw [move_lookup result.final.symm name, Option.map_map, Option.map_map]
  exact congrArg ((accepted.final.names.lookup name).map) (funext result.typedSlot_commutes)

def reorder {order : List Nat} (same : targetOrder = order) :
    Replayed accepted next keepNext newLocals order := same ▸ result

end Replayed

section MappedLocals

variable (moveValue : Value Γ → Value Δ) (moveCore : Synthesized Γ → Synthesized Δ)
  (mapped : newLocals = oldLocals.map moveValue)
  (erase : ∀ oldValue, (moveValue oldValue).eraseCore = oldValue.eraseCore.map moveCore)
  (keep : ∀ index oldCore, keepNext index (moveCore oldCore) = keepFirst index oldCore)
  (classified : ∀ (reached : PrefixState J VarLabel) index oldCore shape profile,
    first reached.prior reached.names reached.origin index oldCore shape profile ↔
      next reached.prior reached.names reached.origin index (moveCore oldCore) shape profile)

include mapped in
private theorem mapped_lookup {index : Nat} {value : Value Γ} (found : oldLocals[index]? = some value) :
    newLocals[index]? = some (moveValue value) := by
  rw [mapped, List.getElem?_map, found, Option.map_some]

include mapped erase keep classified in
/-- Rebuild the replay from actual mapped locals and their local laws.
The previously selected trace supplies the prefix at every classifier read. -/
noncomputable def Replay.mapLocals : Replay next keepNext newLocals accepted := by
  induction accepted with
  | done => exact .done
  | erased value found read _ ih =>
    refine .erased (moveValue value) (mapped_lookup moveValue mapped found) ?_ ih
    rw [erase, read, Option.map_none]
  | omitted value found core read omitted _ ih =>
    refine .omitted (moveValue value) (mapped_lookup moveValue mapped found) (moveCore core) ?_ ?_ ih
    · rw [erase, read, Option.map_some]
    · exact (keep _ core).trans omitted
  | @retained reached index _ value found core read retained selected _ ih =>
    refine .retained (moveValue value) (mapped_lookup moveValue mapped found) (moveCore core) ?_
      ((keep index core).trans retained) (ClassificationReplay.ofIff (selected := selected) (classified reached index core)) ih
    rw [erase, read, Option.map_some]

end MappedLocals

section Inference

variable {source : State.{u} Value} {target : State.{v} Value}
  {classifySource : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) source.context}
  {classifyTarget : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) target.context}
  {keepSource : Nat → Synthesized source.context → Bool}
  {keepTarget : Nat → Synthesized target.context → Bool}
  {original : Trace labels sorts classifySource keepSource source.locals PrefixState.empty (order source)}
  (reading : Replay classifyTarget keepTarget target.locals original)
  (sameLength : source.locals.length = target.locals.length)

/-- Changing the lexical values preserves their visit order whenever
the source and target have the same number of lexical locals. -/
def Replay.runInferred : Replayed original classifyTarget keepTarget target.locals (order target) :=
  reading.run.reorder (congrArg (fun length => (List.range length).reverse) sameLength)

theorem Replay.infer_replays :
    infer labels sorts target classifyTarget keepTarget = some (reading.runInferred sameLength).trace :=
  infer_replay labels sorts target classifyTarget keepTarget _

include reading sameLength in
/-- A transported typed slot reads a genuine retained local in the
target inference, with the exact original origin and grade. -/
theorem Replay.inferredSlot (oldSlot : original.parameters.inputs.scope.Variable) :
    Nonempty (RetainedAt sorts classifyTarget keepTarget target.locals
      (original.final.origin (original.rawSlot oldSlot))
      (original.parameters.inputs.scope.sort oldSlot, original.parameters.inputs.scope.cube oldSlot)) := by
  let replayed := reading.runInferred sameLength
  have found := replayed.trace.inferred_slot (replayed.slot oldSlot)
  exact replayed.slot_origin oldSlot ▸ (replayed.slot_profile oldSlot ▸ found)

end Inference

end NatCubical.Glue.Sections.SignatureInferredParameters.Reindex
