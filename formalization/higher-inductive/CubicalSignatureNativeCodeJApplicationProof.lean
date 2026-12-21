import CubicalSignatureNativeCodeJArgumentSpine
import CubicalSignatureNativePrefixCodeJOperandReplay

namespace NatCubical.Glue.Sections.SignatureNativeCodeJApplicationProof

open SignatureIdentityCompiler (CodeIdentity)
open SignatureSurface (LargePathAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeCodeJArgumentSpine (Occurrence evaluateSuffix elaborate_selected)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeJOperandReplay (PathRead selected_line)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} (located : Occurrence source)
  (inner : Elimination host scope located.start located.motive located.method located.endpoint located.proof)
  {function cut result : Value scope.total} {type : CodeIdentity scope.total} {path : LargePathAt type}

/-- Check the original mixed proof source using its actual J operand,
    then retain the code line returned after its written suffix. -/
def read (prefixAt : RawTerm.elaborate host scope located.prefix = some function)
    (applied : Value.positiveApply host.identity function inner.output = some cut)
    (suffixAt : evaluateSuffix host scope (some cut) located.suffix = some result)
    (erases : result.eraseCore = some (.codePath type path)) : PathRead host scope source where
  type := type
  path := path
  checked := by
    rw [elaborate_selected host scope located inner prefixAt applied, suffixAt, Option.bind_some, erases]

theorem whole_line {start motive method endpoint : RawTerm}
    (outer : Elimination host scope start motive method endpoint source)
    (prefixAt : RawTerm.elaborate host scope located.prefix = some function)
    (applied : Value.positiveApply host.identity function inner.output = some cut)
    (suffixAt : evaluateSuffix host scope (some cut) located.suffix = some result)
    (erases : result.eraseCore = some (.codePath type path)) :
    outer.selected.line = SignatureLexical.largeLine type path :=
  selected_line (read located inner prefixAt applied suffixAt erases) outer

end
end NatCubical.Glue.Sections.SignatureNativeCodeJApplicationProof
