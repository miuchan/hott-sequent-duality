import CubicalSignatureKaposiKovacsDisplayedFieldLookup
import CubicalSignatureKaposiKovacsDisplayedTermApplicationsReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedFieldLookup

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedTermApplications (Replay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureLexicalTypeClosure (Value)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {written : RawSignature} {fields : Fields host scope written} {display : DisplayedFields fields over}
  {index : Nat} (reading : Reading display index)

/-- A selected variable supplies the leaf of raw application replay
from the actual displayed declaration, with its original lexical read. -/
noncomputable def Reading.replay :
    Replay host fields.finish display.total.erase (fieldErase reading.family)
      (display.total.erase.thenMap reading.original) (.variable index) reading.localValue :=
  .lookup reading.checked ⟨reading.witness, reading.commutes⟩

theorem Reading.replay_value :
    reading.replay.witness.name = reading.witness := rfl

theorem Reading.replay_checked :
    RawTerm.elaborate host fields.finish (.variable index) = some reading.localValue :=
  reading.replay.accepted

/-- Use the predicate computed by a replayed application as the code
reading of a decoded type. Both the original code and the predicate
are taken from the replay's actual output. -/
noncomputable def codeOfReplay {actual : Term scope.total russellUniverse.{u}} {entry : Value scope.total}
    {source : RawTerm} {base : Context.{u}} {codes : Map base russellUniverse.{u}} {ordinary : Map P base}
    (trace : Replay host scope over (predicatesFor codes).family.projection ordinary source entry)
    (erases : entry.eraseCore = some (.code actual))
    (aligns : ordinary.thenMap codes = over.thenMap actual.name) : CheckedCode host over source where
  code := actual
  checked := by
    change (RawTerm.elaborate host scope source).bind Host.asCode = some actual
    rw [trace.accepted]
    change Host.asCode entry = some actual
    unfold Host.asCode
    rw [erases]
    rfl
  witness :=
    ⟨base, codes, trace.witness.name,
      (congrArg (fun map => map.thenMap codes) trace.witness.reads).trans aligns⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedFieldLookup
