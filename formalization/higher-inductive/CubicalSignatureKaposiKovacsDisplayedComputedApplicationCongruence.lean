import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope)
open SignatureKaposiKovacsDisplayedProofMotive (opened)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over) (first next : ScopeReader host)

/-- The computed code-J application is determined by its operand
reads and the codomain read at its selected external opening. -/
theorem Reader.readComputedCodeApplication_congr
    {type method endpoint proof body : RawTerm} {token argument : Nat}
    (written : Reading host over (.codeJ type (.infinitaryProduct token body) method endpoint proof))
    (domainSame : (first reader type).bind Readback.asCode = (next reader type).bind Readback.asCode)
    (methodSame : (first reader method).bind Readback.asMember = (next reader method).bind Readback.asMember)
    (endpointSame : (first reader endpoint).bind Readback.asCode = (next reader endpoint).bind Readback.asCode)
    (proofSame : (first reader proof).bind Readback.asCodePath = (next reader proof).bind Readback.asCodePath)
    (bodySame : ∀ (domain : CheckedCode host over type),
      (first reader type).bind Readback.asCode = some domain →
      ∀ (external : Fibrant.{u+1,u} (openedScope domain).base),
        host.external.type (openedScope domain).base token = some external →
        (first ((reader.openCode domain).openExternal external) body).bind Readback.asCode =
          (next ((reader.openCode domain).openExternal external) body).bind Readback.asCode) :
    reader.readComputedApplication first written argument = reader.readComputedApplication next written argument := by
  unfold Reader.readComputedApplication
  apply congrArg (fun origin : Option (ComputedProduct written) =>
    origin.bind fun product => product.residual.selection.readApplication argument)
  simp only [Reader.readComputedProduct.eq_def, Reader.readComputedRoot, Reader.readComputedCodeRoot]
  simp only [← domainSame, ← methodSame, ← endpointSame, ← proofSame]
  cases domainRead : (first reader type).bind Readback.asCode with
  | none => rfl
  | some domain =>
    simp only [Option.bind_some]
    apply Option.bind_congr
    intro computation _
    apply Option.bind_congr
    intro reached _
    apply Option.bind_congr
    intro input _
    split
    · rfl
    · rename_i external externalRead
      rw [bodySame domain domainRead external externalRead]

/-- The computed member-J comparison uses the codomain read at
the actual lifted center and external domain. -/
theorem Reader.readComputedMemberApplication_congr
    {type start method endpoint proof body : RawTerm} {token argument : Nat}
    (written : Reading host over (.memberJ type start (.infinitaryProduct token body) method endpoint proof))
    (domainSame : (first reader type).bind Readback.asCode = (next reader type).bind Readback.asCode)
    (startSame : (first reader start).bind Readback.asMember = (next reader start).bind Readback.asMember)
    (methodSame : (first reader method).bind Readback.asMember = (next reader method).bind Readback.asMember)
    (endpointSame : (first reader endpoint).bind Readback.asMember = (next reader endpoint).bind Readback.asMember)
    (proofSame : (first reader proof).bind Readback.asMember = (next reader proof).bind Readback.asMember)
    (bodySame : ∀ (domain : CheckedCode host over type),
      (first reader type).bind Readback.asCode = some domain →
      ∀ (center : Reading host over start),
        (first reader start).bind Readback.asMember = some center →
        ∀ (point : LiftedMember over domain.code domain.witness host start),
          tryLiftAtCompatible domain center = some point →
          ∀ (external : Fibrant.{u+1,u} (opened domain point).base),
            host.external.type (opened domain point).base token = some external →
            (first ((reader.openMember domain point).openExternal external) body).bind Readback.asCode =
              (next ((reader.openMember domain point).openExternal external) body).bind Readback.asCode) :
    reader.readComputedApplication first written argument = reader.readComputedApplication next written argument := by
  unfold Reader.readComputedApplication
  apply congrArg (fun origin : Option (ComputedProduct written) =>
    origin.bind fun product => product.residual.selection.readApplication argument)
  simp only [Reader.readComputedProduct.eq_def, Reader.readComputedRoot, Reader.readComputedMemberRoot]
  simp only [← domainSame, ← startSame, ← methodSame, ← endpointSame, ← proofSame]
  cases domainRead : (first reader type).bind Readback.asCode with
  | none => rfl
  | some domain =>
    simp only [Option.bind_some]
    cases startRead : (first reader start).bind Readback.asMember with
    | none => rfl
    | some center =>
      simp only [Option.bind_some]
      cases pointRead : tryLiftAtCompatible domain center with
      | none => rfl
      | some point =>
        simp only [Option.bind_some]
        apply Option.bind_congr
        intro computation _
        apply Option.bind_congr
        intro reached _
        apply Option.bind_congr
        intro path _
        split
        · rfl
        · rename_i external externalRead
          rw [bodySame domain domainRead center startRead point pointRead external externalRead]

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
