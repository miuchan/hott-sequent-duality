import CubicalSignatureKaposiKovacsDisplayedTraceSuffix

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields readback)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes (Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

theorem source_append (host : Host.{u}) (scope : Scope.{u}) (before after : RawSignature) :
    checkSignature host scope (before ++ after) =
      (checkSignature host scope before).bind (fun next => checkSignature host next after) := by
  induction before generalizing scope with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, checkSignature, Option.bind_eq_bind, Option.bind_assoc, ih]

/-- Extend an actual checked source telescope by a checked telescope
formed over its final scope. -/
noncomputable def appendFields : ∀ {scope : Scope.{u}} {before after : RawSignature}
    (first : Fields host scope before), Fields host first.finish after → Fields host scope (before ++ after)
  | _, _, _, .empty _, later => later
  | _, _, _, .extend formation checked tail, later => .extend formation checked (appendFields tail later)

theorem append_finish {before after : RawSignature} (first : Fields host scope before)
    (later : Fields host first.finish after) :
    (appendFields first later).finish = later.finish := by
  induction first with
  | empty => rfl
  | extend _ _ tail ih => exact ih later

theorem append_source_replay {before after : RawSignature} (first : Fields host scope before)
    (later : Fields host first.finish after) :
    readback host scope (before ++ after) = some (appendFields first later) :=
  source_replays (appendFields first later)

section Display

/-- Compose two checked display runs along their literal common
endpoint. The final local valuation is the one produced by the
actual continuation. -/
noncomputable def appendDisplay : ∀ {scope : Scope.{u}} {before after : RawSignature}
    {first : Fields host scope before} {P : Context.{u}} {over : Map P scope.total}
    (display : DisplayedFields first over) {later : Fields host first.finish after},
    Compiled later display.total.erase → Compiled (appendFields first later) over
  | _, _, _, _, _, _, .empty _, _, later => later
  | _, _, _, _, _, _, .extend field tail, _, later =>
    let kept := appendDisplay tail later
    ⟨.extend field kept.display, kept.locals⟩

variable {before after : RawSignature} {first : Fields host scope before}
  (display : DisplayedFields first over) {later : Fields host first.finish after}
  (continuation : Compiled later display.total.erase)

theorem append_context : (appendDisplay display continuation).display.total.context = continuation.display.total.context := by
  induction display with
  | empty => rfl
  | extend _ tail ih => exact ih continuation

theorem append_erase : HEq (appendDisplay display continuation).display.total.erase continuation.display.total.erase := by
  induction display with
  | empty => rfl
  | extend _ tail ih => exact ih continuation

theorem append_locals : HEq (appendDisplay display continuation).locals continuation.locals := by
  induction display with
  | empty => rfl
  | extend _ tail ih => exact ih continuation

private theorem thenMap_heq {X Y Z W : Context.{u}} (sameContext : X = Y)
    {first : Map X Z} {next : Map Y Z} (same : HEq first next) (after : Map Z W) :
    HEq (first.thenMap after) (next.thenMap after) := by
  cases sameContext
  cases same
  rfl

/-- Reading the old displayed prefix after appending a continuation
agrees with first projecting to the continuation's initial context. -/
theorem append_previous :
    HEq (appendDisplay display continuation).display.total.previous
      (continuation.display.total.previous.thenMap display.total.previous) := by
  induction display with
  | empty => rfl
  | extend field tail ih =>
    exact thenMap_heq (append_context tail continuation) (ih continuation) (fieldPrefix field)

end Display

namespace Trace

variable {other : OtherCodes host} {identities : CodeIdentities host}
  {before after : RawSignature} {first : Fields host scope before}
  {locals : Locals host over} {compiled : Compiled first over}
  (firstRun : Trace other identities locals compiled)
  {later : Fields host first.finish after} {continuation : Compiled later compiled.display.total.erase}
  (nextRun : Trace other identities compiled.locals continuation)

/-- Two successful field traces can be appended without asking the
compiler to rediscover any fields or local valuations. -/
noncomputable def append : Trace other identities locals (appendDisplay compiled.display continuation) := by
  induction firstRun with
  | empty => exact nextRun
  | extend field read _ ih => exact .extend field read (ih nextRun)

include firstRun nextRun in
theorem append_replay :
    compileFields other identities (appendFields first later) locals =
      some (appendDisplay compiled.display continuation) :=
  (firstRun.append nextRun).replays

end Trace

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
