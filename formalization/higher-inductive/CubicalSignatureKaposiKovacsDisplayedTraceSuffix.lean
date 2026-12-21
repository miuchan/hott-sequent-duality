import CubicalSignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler

universe u

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}

/-- An accepted earlier field, its actual checked suffix, and its
displayed suffix. Both suffix endpoints are the final contexts of the
original compilation. -/
structure FieldSuffix (other : OtherCodes host) (identities : CodeIdentities host)
    (last : Scope.{u}) (context : Context.{u}) (erase : Map context last.total) where
  field : AcceptedField other identities
  rest : RawSignature
  original : Fields host (field.scope.bind field.type) rest
  displayed : DisplayedFields original (fieldErase field.generated.family)
  nativeEnd : original.finish = last
  displayedEnd : displayed.total.context = context
  erasure : HEq displayed.total.erase erase

namespace FieldSuffix

variable {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}
  (reference : FieldSuffix other identities last context erase)

noncomputable def nativeProjection : Map last.total (reference.field.scope.bind reference.field.type).total :=
  cast (congrArg (fun scope => Map scope.total (reference.field.scope.bind reference.field.type).total)
    reference.nativeEnd) (basePrefix reference.original)

noncomputable def displayedProjection : Map context reference.field.generated.family.total :=
  cast (congrArg (fun parameter => Map parameter reference.field.generated.family.total) reference.displayedEnd)
    reference.displayed.total.previous

theorem projection_commutes :
    reference.displayedProjection.thenMap (fieldErase reference.field.generated.family) =
      erase.thenMap reference.nativeProjection := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erased⟩
  cases nativeEnd
  cases displayedEnd
  cases erased
  exact displayed.prefix_commutes

/-- A code checked at the actual suffix end is already a code in the
final scope of the compilation. This transports only the two context
identifications and the verified equality of their erasure maps. -/
noncomputable def retainCode {written : RawTerm}
    (code : CheckedCode host reference.displayed.total.erase written) : CheckedCode host erase written := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erased⟩
  cases nativeEnd
  cases displayedEnd
  cases erased
  exact code

end FieldSuffix

namespace Trace

variable {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total}
  {locals : Locals host over} {compiled : Compiled fields over}
  (trace : Trace other identities locals compiled)

/-- Select an earlier declaration by source order, retaining the
actual suffix which was compiled after its accepted display. -/
noncomputable def locate : Fin written.length →
    FieldSuffix other identities fields.finish compiled.display.total.context compiled.display.total.erase := by
  induction trace with
  | empty => exact Fin.elim0
  | @extend scope written rest formation checked tail P over locals field accepted next suffix ih =>
    intro index
    exact Fin.cases ⟨⟨scope, P, over, locals, written, _, _, field, accepted⟩, rest,
      tail, next.display, rfl, rfl, HEq.rfl⟩ ih index

variable (index : Fin written.length)

theorem locate_field : (trace.locate index).field = trace.select index := by
  induction trace with
  | empty => exact Fin.elim0 index
  | extend _ _ _ ih =>
    exact Fin.cases rfl (fun rest => ih rest) index

theorem locate_source : (trace.locate index).field.written = written[index.val] := by
  rw [trace.locate_field index]
  exact trace.select_source index

theorem locate_depth : (trace.locate index).rest.length + (index.val + 1) = written.length := by
  induction trace with
  | empty => exact Fin.elim0 index
  | extend _ _ _ ih =>
    refine Fin.cases rfl (fun later => ?_) index
    have tail := ih later
    exact congrArg Nat.succ tail

end Trace

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
