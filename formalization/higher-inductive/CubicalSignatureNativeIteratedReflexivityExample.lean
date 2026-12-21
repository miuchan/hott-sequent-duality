import CubicalSignatureNativeIteratedReflexivity
import CubicalSignatureNativeRawIdentityTapeExample

namespace NatCubical.Glue.Sections.SignatureNativeIteratedReflexivity.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion selected)
open SignatureNativeIteratedReflexivity (Frame syntaxAfter compile compile_all)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev declaration := SignatureNativeCheckedPointedUniverse.declaration site equalityHost
private abbrev atPoint := SignatureNativeCheckedPointedUniverse.finish site equalityHost

private abbrev scopeAt {old : Scope.{u}} {Q : Prefix B} (_ : Site Q.paths old) := old

/-- The actual installed universe and point are read from their original
    written slots. All higher sections come from the recursive compiler. -/
def frame : Frame equalityHost (atPoint site) (.variable 1) (.variable 0) :=
  ⟨retained (declaration site), retainedMotion (declaration site), SignatureNativeRawIdentityTapeExample.earlierPoint site⟩

private theorem initial : (frame site).findCenter.isSome := by
  rw [Frame.findCenter, Option.isSome_attach]
  apply (frame site).pointRead.select_exact.mpr
  exact Option.isSome_of_eq_some ((selected (declaration site) rfl).selected)

theorem compiled (depth : Nat) : ∃ final, compile (frame site) depth = some final ∧ final.findCenter.isSome :=
  compile_all (frame site) (initial site) (fun _ => rfl) depth

theorem source_accepted (depth : Nat) :
    (RawTerm.elaborate equalityHost (scopeAt (atPoint site))
      (syntaxAfter (.variable 1) (.variable 0) depth).2).isSome := by
  obtain ⟨final, _, _⟩ := compiled site depth
  exact Option.isSome_of_eq_some final.pointRead.value.checked

theorem two_written : (syntaxAfter (.variable 1) (.variable 0) 2).2 =
    .memberRefl (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) (.memberRefl (.variable 1) (.variable 0)) := rfl

private abbrev first := Classical.choose (compiled site 1)
private abbrev firstCenter := Classical.choose (Option.isSome_iff_exists.mp (Classical.choose_spec (compiled site 1)).2)

abbrev doubleGuarded (guard : Guard scope.base) := (first site).guarded (firstCenter site) rfl [guard]

private def firstGuard (guard : Guard scope.base) : Fin (doubleGuarded site guard).checked.length :=
  ⟨0, by
    rw [(doubleGuarded site guard).origins.length]
    change 0 < 1
    decide⟩

/-- The double reflection uses the originally written identity over the
    original point and retains the actual guard chosen for that clause. -/
theorem original_double_guard (guard : Guard scope.base) :
    ((doubleGuarded site guard).checked.get (firstGuard site guard)).face = guard ∧
    ((doubleGuarded site guard).checked.get (firstGuard site guard)).written =
      .memberRefl (.memberIdentity (.variable 1) (.variable 0) (.variable 0)) (.memberRefl (.variable 1) (.variable 0)) := by
  have original := (first site).guarded_original (firstCenter site) rfl [guard] (firstGuard site guard)
  exact ⟨original.1, original.2⟩

end
end NatCubical.Glue.Sections.SignatureNativeIteratedReflexivity.Example
