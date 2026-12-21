import CubicalSignatureNativePrefixMarkCancellation
import CubicalSignatureNativeMixedCodeLineEvaluated
import CubicalSignatureNativeMixedCodeLineNamedExtension

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineMarkCancellation

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedCodeLineExtension (Cones Ready)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice)
open SignatureNativePrefixMarkCancellation (Cancel matching)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}

/-- The original matching test on a chosen signed cylinder is the
    same test on the actual native whole family. Cancellation leaves
    both signed comparisons unchanged. -/
theorem withCones (prior : Cancel old)
    (terminal : ∀ side, (ends side).family old.terminal.obj =
      SignatureNativePointedRoofs.unitFamily (S.space old.terminal.obj))
    (selected : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f)
    (cones : Cones old ends) :
    Cancel (SignatureNativeMixedCodeLineExtension.withCones old ends terminal selected cones) :=
  fun f g composite after fib =>
    ⟨prior f.native.old g.native.old composite.1 after.1 fib.1,
      ⟨matching f.native g.native (Classical.choice composite.2) (Classical.choice after.2) fib.2⟩⟩

theorem literal (prior : Cancel old) (checked : Ready old ends) :
    Cancel (SignatureNativeMixedCodeLineExtension.adjoin old ends checked) :=
  withCones prior checked.unitEnds checked.path (SignatureNativeMixedCodeLineExtension.literalCones old ends checked)

/-- Realigned pullbacks used by the repaired declaration do not
    alter the original relative matching mark. -/
theorem repaired (prior : Cancel old) (checked : Endpoints old ends) :
    Cancel (SignatureNativeMixedCodeLineEvaluated.adjoin old checked) :=
  withCones prior checked.unitEnds (fun f => SignatureNativePrefixCodeLineEndpointPaths.ready f checked.paths)
    (SignatureNativePrefixCodeLineMatchingGlue.cones old ends checked.arity checked.matching checked.kan)

/-- The same cancellation applies to the named, realigned path
    installation since its actual arrows have the same tests. -/
theorem named (prior : Cancel old) (terminal : TerminalChoice old ends)
    (motion : ∀ side, Motions (ends side)) (names : ∀ side, Naming (ends side) (motion side)) (cones : Cones old ends) :
    Cancel (SignatureNativeMixedCodeLineNamedExtension.withNamed old ends terminal motion names cones) :=
  fun f g composite after fib =>
    ⟨prior f.native.old g.native.old composite.1 after.1 fib.1,
      ⟨matching f.native g.native (Classical.choice composite.2) (Classical.choice after.2) fib.2⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineMarkCancellation
