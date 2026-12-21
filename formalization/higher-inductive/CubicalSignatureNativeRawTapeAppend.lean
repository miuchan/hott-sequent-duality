import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRawTapeCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}
  {P Q R : Prefix B} {first middle last : Scope.{u}}
  {source : Site P.paths first} {cut : Site Q.paths middle} {target : Site R.paths last}
  {before after : RawSignature}

namespace Tape

variable (resolver : Resolver B host)
  (earlier : Tape host source before cut) (suffix : Tape host cut after target)

theorem append_state (state : resolver.State source) :
    (earlier.append suffix).finalState resolver state =
      suffix.finalState resolver (earlier.finalState resolver state) :=
  earlier.finalState_append resolver suffix state

theorem append_fits (state : resolver.State source) :
    (earlier.append suffix).Fits resolver state ↔
      earlier.Fits resolver state ∧ suffix.Fits resolver (earlier.finalState resolver state) := by
  induction earlier with
  | nil _ => exact ⟨fun fit => ⟨True.intro, fit⟩, And.right⟩
  | cons head rest next =>
    change (readHead resolver state _ = some head ∧
      (rest.append suffix).Fits resolver (resolver.advance state head)) ↔
      (readHead resolver state _ = some head ∧ rest.Fits resolver (resolver.advance state head)) ∧
        suffix.Fits resolver (rest.finalState resolver (resolver.advance state head))
    have children := next suffix (resolver.advance state head)
    exact ⟨fun fit => ⟨⟨fit.1, (children.mp fit.2).1⟩, (children.mp fit.2).2⟩,
      fun fit => ⟨fit.1.1, children.mpr ⟨fit.1.2, fit.2⟩⟩⟩

end Tape

variable (resolver : Resolver B host)

/-- Compose the actual results. The second run sees the exact final
    category, lexical scope, chart and query state of the first run. -/
def Result.append (earlier : Result resolver source before)
    (suffix : Result resolver earlier.finalSite after) : Result resolver source (before ++ after) where
  finalPrefix := suffix.finalPrefix
  finalScope := suffix.finalScope
  finalSite := suffix.finalSite
  tape := earlier.tape.append suffix.tape
  state := suffix.state

/-- A successful native run can be continued by any raw declaration
    list. The concatenated run returns the same installed result and
    retains the exact heads of both tapes. -/
theorem compile_append_result (state : resolver.State source)
    {earlier : Result resolver source before} {suffix : Result resolver earlier.finalSite after}
    (firstRead : compile resolver source state before = some earlier)
    (nextRead : compile resolver earlier.finalSite earlier.state after = some suffix) :
    compile resolver source state (before ++ after) = some (earlier.append resolver suffix) :=
  compile_append resolver state firstRead nextRead

end
end NatCubical.Glue.Sections.SignatureNativeRawTapeCompiler
