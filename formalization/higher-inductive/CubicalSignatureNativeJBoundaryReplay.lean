import CubicalSignatureNativeCheckedJLineReplay
import CubicalSignatureNativeGlobalCrossReplay

namespace NatCubical.Glue.Sections.SignatureNativeJBoundaryReplay

open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeCheckedJLine
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureLexicalChartReindex (MemberChart observeMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawTerm} (original : Read host scope written)

/-- Use the original source check, at the actual emitted code, as a
    lexical member of the guarded boundary compiler. -/
def checked : Checked host scope written (Kernel.emittedCode original.result) :=
  ⟨.core (.member (Kernel.emittedCode original.result) (Kernel.emitted original.result)),
    original.result_read, Kernel.emitted original.result, rfl⟩

/-- A source recheck on an original face is tracked by its complete
    decoded line. Its result-code transport and endpoint reading follow. -/
structure FaceRead (face : Guard scope.base) where
  moved : Read host (restrictScope scope face) written
  line : moved.line = original.line.substitute (lexicalMap scope face)

namespace FaceRead

variable {original} {face : Guard scope.base} (replay : FaceRead original face)

theorem code_exact : Kernel.emittedCode replay.moved.result =
    (lexicalMap scope face).thenMap (Kernel.emittedCode original.result) := by
  have ends := congrArg (fun named => (named.map Russell.decoded.projection).endpoint true) replay.line
  exact (Kernel.upper_code replay.moved.result).symm.trans
    (ends.trans (congrArg (lexicalMap scope face).thenMap (Kernel.upper_code original.result)))

private theorem retag_observes {left right : Map (restrictScope scope face).total russellUniverse.{u}}
    (same : left = right) (value : Checked host (restrictScope scope face) written left) :
    observeMember (show Checked host (restrictScope scope face) written right from same ▸ value).member =
      observeMember value.member := by
  cases same
  rfl

def lexical : Checked host (restrictScope scope face) written
    ((lexicalMap scope face).thenMap (Kernel.emittedCode original.result)) :=
  replay.code_exact ▸ checked replay.moved

theorem chart : MemberChart (lexicalMap scope face) (checked original).member replay.lexical.member :=
  ⟨rfl, (retag_observes replay.code_exact (checked replay.moved)).trans
    (congrArg (fun named => named.endpoint true) replay.line)⟩

end FaceRead

/-- The checked J traces on the actual original faces are the only
    local input. The boundary compiler supplies the mixed replays itself. -/
def boundaryRechecks (faces : ∀ face : Guard scope.base, FaceRead original face) : Rechecks (checked original) where
  read face := (faces face).lexical
  chart face := (faces face).chart

end
end NatCubical.Glue.Sections.SignatureNativeJBoundaryReplay
