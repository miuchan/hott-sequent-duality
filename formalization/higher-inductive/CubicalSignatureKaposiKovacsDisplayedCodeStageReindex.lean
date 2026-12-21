import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage)
open SignatureKaposiKovacsDisplayedMixedSpine (Cursor)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}}
  {over : Map P scope.total} {next : Map Q scope.total} {source : RawTerm}

/-- Reindex a selected code witness only in the displayed context,
keeping the exact native reading and written source. -/
def SignatureKaposiKovacsDisplayedLocalCodes.CheckedCode.changeDisplay
    (code : CheckedCode host over source) (change : Map Q P) (agrees : change.thenMap over = next) :
    CheckedCode host next source :=
  let witness := code.witness.reindex change
  ⟨code.code, code.checked, ⟨witness.context, witness.code, witness.predicate,
    witness.over.trans (congrArg (fun map => map.thenMap code.code.name) agrees)⟩⟩

namespace SignatureKaposiKovacsDisplayedRecursiveArgument.CodeStage

variable (stage : CodeStage host over source) (change : Map Q P) (agrees : change.thenMap over = next)

/-- Move an actual checked universe-ending cursor along a displayed
parameter map. Its lexical stage still refers to the same native term. -/
def changeDisplay : CodeStage host next source :=
  { stage with cursor := {
      stage.cursor with
      displayed := change.thenMap stage.cursor.displayed
      reads := (congrArg change.thenMap stage.cursor.reads).trans
        (congrArg (fun map => map.thenMap stage.cursor.term.name) agrees) } }

theorem changeDisplay_term : (stage.changeDisplay change agrees).cursor.term = stage.cursor.term := rfl

theorem changeDisplay_displayed :
    (stage.changeDisplay change agrees).cursor.displayed = change.thenMap stage.cursor.displayed := rfl

/-- Finishing in the new chart returns exactly the previous checked code
with its own chosen witness reindexed along the given parameter map. -/
theorem finish_changeDisplay :
    (stage.changeDisplay change agrees).finish =
      stage.finish.map (fun code => code.changeDisplay change agrees) := by
  rcases stage with ⟨origin, written, type, shape, prefixContext, site, old, value, plan, cursor⟩
  cases plan <;> rfl

end SignatureKaposiKovacsDisplayedRecursiveArgument.CodeStage

end
end NatCubical.Glue.Sections
