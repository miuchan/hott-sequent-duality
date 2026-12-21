import CubicalSignatureKaposiKovacsDisplayedInfinitaryApplyKernel
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedCodeWeakening (shift)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader BodyReader)
open SignatureKaposiKovacsDisplayedExternal (smallProduct retain)
open SignatureExternalProducts (Argument)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

variable (reader : Reader host over) (readBody : BodyReader host)
  {functionSource : RawTerm} (function : Reading host (current := scope) (E := P) over functionSource)

/-- Recheck the product body in its actual current external scope, then compare the written
    formation with the host's selected head and the function's actual displayed code. -/
def readCanonicalInfinitaryApply (product : ProductSource) (token : Nat) :
    Option (Reading host over (.infinitaryApply functionSource token)) :=
  readCanonicalInfinitaryApplyFrom (fun domain body => readBody (reader.openExternal domain) body) function product token

/-- A checked external body and the two exact rechecks recover the displayed application. -/
theorem readCanonicalInfinitaryApply_replays (product : ProductSource) (token : Nat)
    {domain : Fibrant.{u+1,u} scope.base} (external : host.external.type scope.base product.domainToken = some domain)
    {body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value product.body}
    (bodyRead : readBody (reader.openExternal domain) product.body = some body)
    (formed : (sourceCode (scope := scope) domain body.code).name = function.ordinaryCode)
    (selected : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct (scope := scope) (domain := domain) body.code, formed⟩)
    (argument : Argument domain) (argumentRead : host.external.term scope.base token = some ⟨domain, argument⟩)
    (shown : functionDisplayMatches (scope := scope) (E := P) (erase := over) function domain body.code body.witness formed) :
    readCanonicalInfinitaryApply reader readBody function product token =
      some (applyCanonical (scope := scope) (E := P) (erase := over) function domain body.code body.witness formed argument (token := token) argumentRead selected shown) :=
  readCanonicalInfinitaryApplyFrom_replays (fun domain body => readBody (reader.openExternal domain) body) function
    product token external bodyRead formed selected argument argumentRead shown

/-- Direct declared products supply candidate syntax from their accepted field and lexical depth.
    The current evaluator rechecks that candidate against the actual native and displayed function. -/
def readDeclaredInfinitaryApply {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {Q : Context.{u}} {original : Map Q last.total}
    (reference : FieldSuffix other identities last Q original) (opened : Nat) (token : Nat)
    (inScope : Reading host over (.variable (reference.rest.length + opened))) :
    Option (Reading host over (.infinitaryApply (.variable (reference.rest.length + opened)) token)) :=
  (ProductSource.ofFieldSuffix reference opened).bind fun product =>
    readCanonicalInfinitaryApply reader readBody inScope product token

/-- The declaration-directed reader uses exactly the rechecked candidate at the selected field. -/
theorem readDeclaredInfinitaryApply_replays {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {Q : Context.{u}} {original : Map Q last.total}
    (reference : FieldSuffix other identities last Q original) (opened token : Nat)
    (inScope : Reading host over (.variable (reference.rest.length + opened)))
    {typeToken : Nat} {body : RawTerm}
    (written : reference.field.written = .decode (.infinitaryProduct typeToken body)) :
    readDeclaredInfinitaryApply reader readBody reference opened token inScope =
      readCanonicalInfinitaryApply reader readBody inScope
        ⟨typeToken, shift (reference.rest.length + 1 + opened) 0 body⟩ token := by
  unfold readDeclaredInfinitaryApply
  rw [ProductSource.ofFieldSuffix_replays reference opened written, Option.bind_some]

section OpenedMotive

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedErase)
open SignatureKaposiKovacsDisplayedScopedEvaluation (readCode readMember)

variable {domainSource : RawTerm} (domain : CheckedCode host over domainSource)
  {other : OtherCodes host} {identities : CodeIdentities host}
  (reference : FieldSuffix other identities scope P over)

private abbrev openedFunction := RawTerm.variable (reference.rest.length + 2)

private abbrev formationReader : BodyReader host := fun opened body => readCode (sizeOf body) opened body

/-- In an opened universe motive, locate the inherited function at its actual shifted slot.
    The historical product body is checked at a depth determined by that body itself. -/
def readOpenedInfinitaryApply (token : Nat) :
    Option (Reading host (openedErase domain) (.infinitaryApply (openedFunction reference) token)) :=
  let opened := reader.openCode domain
  (readMember (sizeOf (openedFunction reference)) opened (openedFunction reference)).bind fun function =>
    readDeclaredInfinitaryApply opened formationReader reference 2 token function

theorem readOpenedInfinitaryApply_replays (token : Nat)
    {function : Reading host (openedErase domain) (openedFunction reference)}
    (found : readMember (sizeOf (openedFunction reference)) (reader.openCode domain) (openedFunction reference) = some function) :
    readOpenedInfinitaryApply reader domain reference token =
      readDeclaredInfinitaryApply (reader.openCode domain) formationReader reference 2 token function := by
  simp only [readOpenedInfinitaryApply, found, Option.bind_some]

end OpenedMotive


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
