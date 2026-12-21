import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedCompoundJCursor

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCompiler (Compiled)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Stage)
open SignatureKaposiKovacsDisplayedCompoundJHistory (Selected fromStage)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} {compiled : Compiled fields over}
  (history : History locals compiled)
  {domainSource pointSource : RawTerm} (domain : CheckedCode host compiled.display.total.erase domainSource)

/-- Open the earlier field at its actual suffix and retain the
positive product recognized in its checked type. -/
def History.compoundHead (slot : Nat) : Option (Selected (slot := slot) domain) :=
  (history.roots slot).bind fun stage =>
    match stage with
    | .code candidate => fromStage domain candidate
    | _ => none

def History.compoundAtPoint (point : LiftedMember compiled.display.total.erase domain.code domain.witness host pointSource)
    (slot : Nat) : Option (CheckedCode host compiled.display.total.erase
      (SignatureKaposiKovacsDisplayedCompoundJ.atPointSource slot pointSource)) :=
  (history.compoundHead domain slot).bind fun chosen =>
    (chosen.readDisplayed point).map (chosen.atPoint point)

def History.compoundBeta (point : LiftedMember compiled.display.total.erase domain.code domain.witness host pointSource)
    (slot : Nat) (method : RawTerm)
    (reflexive : ∀ code : Map (SignatureKaposiKovacsDisplayedCompoundJ.opened domain point).total russellUniverse.{u},
      host.identity.converts code code) :
    Option (Reading host compiled.display.total.erase (.memberBeta domainSource pointSource
      (SignatureKaposiKovacsDisplayedCompoundJ.motiveSource slot) method)) := do
  let chosen ← history.compoundHead domain slot
  let read ← history.memberExpression method
  chosen.readBeta point read reflexive

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
