import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeInstalledUniverseSpineReplay

namespace NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpineCompile

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Result compile compile_after_head readHead)
open SignatureNativeRawMemberSlotIdentityCompiler (State nativeReader spineOperands)
open SignatureNativeAutomaticPointQueries (choices native compile_selected_spine_after_prefix)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeInstalledUniverseSpines (Operand Program Entry Cursor reachedRestriction specializeProgram recognize_program)
open SignatureNativeInstalledUniverseSpineReplay (Replay readFreshProgram_of_cuts)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

local notation "Native" => native converts external applications identity

variable (state : State host site) {written : RawType} (program : Program host site written)
  (first : Operand) (middle : List Operand) (last : Operand)

private abbrev arguments := first :: (middle ++ [last])

private abbrev reached := (Native).advance state program.head

private abbrev storedOperands := (spineOperands (nativeReader (choices B host) converts external applications)
  (reached converts external applications identity state program).readTables
  (SignatureNativeInstalledUniverseSpines.apply (.variable 0) (arguments first middle last))).down

/-- The ordinary tape first installs the written mixed function. Local
    cut comparisons then yield the decoded constructor in its actual
    scope, including the selected whole result certificate. -/
theorem compile_from_cuts
    (installed : readHead Native state written = some program.head)
    {specialized : Cursor (reachedRestriction program (Route.identity program.head.bound)) program.terminal program.head.bound}
    {result : Section (scope.bind program.form).total (TypeForm.universeType (Γ := program.terminalScope.total))}
    (selected : specializeProgram program (Route.identity program.head.bound) (Map.identityMap scope.base)
      (storedOperands converts external applications identity state program first middle last) (arguments first middle last) = some specialized)
    (cuts : ∀ X : program.head.next.models.Obj, Replay host (scope.bind program.form) (program.head.bound.chart X)
      X.old program.steps (.variable 0) (arguments first middle last) (Map.identityMap _) (specialized.arity.map X)
      (Section.fresh program.form) result) :
    (compile Native site state [written, .decode
      (SignatureNativeInstalledUniverseSpines.apply (.variable 0) (arguments first middle last))]).isSome := by
  let prefixResult : Result Native site [written] :=
    ⟨program.head.next, _, program.head.bound, .cons program.head (.nil _), reached converts external applications identity state program⟩
  have before : compile Native site state [written] = some prefixResult := by
    rw [compile_after_head Native state installed []]
    rfl
  let entry := Entry.install (installed := program.head) ⟨program, rfl⟩
  have stored : prefixResult.state.universeSpines.atAddress 0 = some entry := by
    change (SignatureNativeInstalledUniverseSpines.recognize program.head).map Entry.install = some entry
    rw [recognize_program]
    rfl
  obtain ⟨_, actual⟩ := readFreshProgram_of_cuts program (arguments first middle last)
    (storedOperands converts external applications identity state program first middle last) selected cuts
  exact compile_selected_spine_after_prefix converts external applications identity state before stored first middle last actual

end
end NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpineCompile
