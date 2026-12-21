import CubicalSignatureNativeInstalledCodePathSpines
import CubicalSignatureNativePrefixCodeJOperandReplay

namespace NatCubical.Glue.Sections.SignatureNativeCodeJSpineReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeInstalledCodePathSpines (Packet)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixCodeJOperandReplay (PathRead readOnProof readOnProof_eq_readCodeJ)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {proof : RawTerm} (packet : Packet host site proof)

def checkedPath : PathRead host scope proof :=
  ⟨packet.lexical.type, packet.lexical.path, packet.lexical.checked⟩

/-- Run the ordinary J kernel on the actual proof returned by the
    installed mixed function at the reached lexical scope. -/
def read (start motive method endpoint : RawTerm) : Option (Elimination host scope start motive method endpoint proof) :=
  readOnProof (checkedPath packet) start motive method endpoint

theorem read_exact (start motive method endpoint : RawTerm) :
    read packet start motive method endpoint = readCodeJ host scope start motive method endpoint proof :=
  readOnProof_eq_readCodeJ (checkedPath packet) start motive method endpoint

theorem reads_complete_line {start motive method endpoint : RawTerm}
    (found : Elimination host scope start motive method endpoint proof) (X : P.models.Obj) :
    (packet.whole X).line = found.selected.line.substitute (site.chart X) :=
  packet.observesJ found X

end
end NatCubical.Glue.Sections.SignatureNativeCodeJSpineReplay
