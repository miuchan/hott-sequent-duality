import CubicalSignatureKaposiKovacsDisplayedLocalCompiler

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes (Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)

universe u

variable {host : Host.{u}} (other : OtherCodes host) (identities : CodeIdentities host)

theorem source_replays {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written) :
    SignatureKaposiKovacsBinding.readback host scope written = some fields := by
  induction fields with
  | empty => rfl
  | extend formation accepted tail ih =>
    have read := (RawType.elaborate_iff host).mpr accepted
    rw [SignatureKaposiKovacsBinding.readback]
    split
    · rename_i rejected
      cases read.symm.trans rejected
    · rename_i selected found
      have exactFormation := Option.some.inj (found.symm.trans read)
      subst selected
      rw [ih]
      rfl

/-- Read back the successful field checks in the exact order of the
original declaration telescope. Each step retains the generated
local valuation used by its actual continuation. -/
inductive Trace : ∀ {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
    {P : Context.{u}} {over : Map P scope.total}, Locals host over → Compiled fields over → Type (u+2) where
  | empty {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} (locals : Locals host over) :
    Trace locals (⟨DisplayedFields.empty over, locals⟩ : Compiled (.empty scope) over)
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature} {formation : TypeForm scope.total}
      {checked : RawType.Derives host scope written formation} {tail : Fields host (scope.bind formation) rest}
      {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} (field : Step (host := host) formation over)
      (read : compileField other identities locals (Recipe.ofDerives checked) = some field)
      {next : Compiled tail (fieldErase field.family)} (suffix : Trace field.locals next) :
    Trace locals (⟨DisplayedFields.extend (checked := checked) field.family next.display, next.locals⟩ :
      Compiled (.extend formation checked tail) over)

namespace Trace

variable {other identities} {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} {compiled : Compiled fields over}

theorem replays (trace : Trace other identities locals compiled) :
    compileFields other identities fields locals = some compiled := by
  induction trace with
  | empty => rfl
  | extend field read _ ih =>
    rw [compileFields, Option.bind_eq_bind, read, Option.bind_some, ih, Option.map_some]

theorem exact :
    compileFields other identities fields locals = some compiled ↔ Nonempty (Trace other identities locals compiled) := by
  refine ⟨?_, fun ⟨trace⟩ => trace.replays⟩
  induction fields generalizing P with
  | empty =>
    intro checked
    cases Option.some.inj checked
    exact ⟨.empty locals⟩
  | extend formation reads tail ih =>
    intro checked
    have source : (compileField other identities locals (Recipe.ofDerives reads)).bind
        (fun first => (compileFields other identities tail first.locals).map fun next =>
          ⟨DisplayedFields.extend (checked := reads) first.family next.display, next.locals⟩) = some compiled := checked
    obtain ⟨field, read, later⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨next, finished, rfl⟩ := Option.map_eq_some_iff.mp later
    obtain ⟨suffix⟩ := ih finished
    exact ⟨.extend field read suffix⟩

end Trace

/-- A selected field can now reuse the proof that the native displayed
compiler generated its particular predicate, rather than requesting
an independently supplied comparison of result families. -/
structure AcceptedField where
  scope : Scope.{u}
  context : Context.{u}
  over : Map context scope.total
  locals : Locals host over
  written : RawType
  type : TypeForm scope.total
  source : RawType.Derives host scope written type
  generated : Step (host := host) type over
  accepted : compileField other identities locals (Recipe.ofDerives source) = some generated

namespace Trace

variable {other identities}

noncomputable def select : ∀ {scope : Scope.{u}} {written : RawSignature}
    {fields : Fields host scope written} {P : Context.{u}} {over : Map P scope.total}
    {locals : Locals host over} {compiled : Compiled fields over},
    Trace other identities locals compiled → Fin written.length → AcceptedField other identities
  | _, _, _, _, _, _, _, .empty _, index => Fin.elim0 index
  | scope, written :: _, _, P, over, locals, _, .extend field accepted suffix, index =>
    Fin.cases ⟨scope, P, over, locals, written, _, _, field, accepted⟩ (select suffix) index

theorem select_source {scope : Scope.{u}} {written : RawSignature}
    {fields : Fields host scope written} {P : Context.{u}} {over : Map P scope.total}
    {locals : Locals host over} {compiled : Compiled fields over}
    (trace : Trace other identities locals compiled) (index : Fin written.length) :
    (trace.select index).written = written[index.val] := by
  induction trace with
  | empty => exact Fin.elim0 index
  | extend field accepted suffix ih =>
    refine Fin.cases ?_ (fun rest => ?_) index
    · rfl
    · exact ih rest

end Trace

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
