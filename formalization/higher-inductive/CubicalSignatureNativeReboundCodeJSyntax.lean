import CubicalSignatureNativeCodeJArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeReboundCodeJSyntax

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureNativeInstalledUniverseSpines (Operand apply parse parse_apply)
open SignatureNativeCodeJArgumentSpine (Occurrence)

private def insert (needle : RawTerm) (localSlot : Nat) (addresses : Nat → Nat) : RawTerm → RawTerm :=
  fun written =>
    if written = needle then .variable localSlot else
    match written with
    | .variable slot => .variable (addresses slot)
    | .positiveApply function argument =>
      .positiveApply (insert needle localSlot addresses function) (insert needle localSlot addresses argument)
    | .externalApply function token => .externalApply (insert needle localSlot addresses function) token
    | .infinitaryApply function token => .infinitaryApply (insert needle localSlot addresses function) token
    | .infinitaryProduct token body => .infinitaryProduct token (insert needle localSlot addresses body)
    | .memberIdentity code lower upper =>
      .memberIdentity (insert needle localSlot addresses code) (insert needle localSlot addresses lower)
        (insert needle localSlot addresses upper)
    | .memberRefl code point => .memberRefl (insert needle localSlot addresses code) (insert needle localSlot addresses point)
    | .codeRefl point => .codeRefl (insert needle localSlot addresses point)
    | .codeJ start motive method endpoint proof =>
      .codeJ (insert needle localSlot addresses start)
        (insert (term (· + 2) needle) (localSlot + 2) (Renaming.underIndex addresses) motive)
        (insert needle localSlot addresses method) (insert needle localSlot addresses endpoint)
        (insert needle localSlot addresses proof)
    | .memberJ code start motive method endpoint proof =>
      .memberJ (insert needle localSlot addresses code) (insert needle localSlot addresses start)
        (insert (term (· + 2) needle) (localSlot + 2) (Renaming.underIndex addresses) motive)
        (insert needle localSlot addresses method) (insert needle localSlot addresses endpoint)
        (insert needle localSlot addresses proof)
    | .codeBeta start motive method =>
      .codeBeta (insert needle localSlot addresses start)
        (insert (term (· + 2) needle) (localSlot + 2) (Renaming.underIndex addresses) motive)
        (insert needle localSlot addresses method)
    | .memberBeta code start motive method =>
      .memberBeta (insert needle localSlot addresses code) (insert needle localSlot addresses start)
        (insert (term (· + 2) needle) (localSlot + 2) (Renaming.underIndex addresses) motive)
        (insert needle localSlot addresses method)
termination_by structural written => written

/-- Add the new member binder to an existing translation. Match the
    earlier expression at its raised position under each motive. -/
def bindEarlier (translate : RawTerm → RawTerm) (source written : RawTerm) : RawTerm :=
  insert (translate source) 0 (· + 1) (translate written)

theorem bindEarlier_self (translate : RawTerm → RawTerm) (source : RawTerm) :
    bindEarlier translate source source = .variable 0 := by
  rw [bindEarlier, insert.eq_def, ite_eq_left rfl]

def shiftedOperand (translate : RawTerm → RawTerm) : Operand → Operand
  | .positive source => .positive (term (· + 1) (translate source))
  | .external token => .external token

/-- Rebind a designated argument position, keeping the remainder of the
    original spine in order even when the same syntax occurs there again. -/
def bindSpine (translate : RawTerm → RawTerm) {source : RawTerm} (located : Occurrence source) : RawTerm :=
  apply (.positiveApply (term (· + 1) (translate located.prefix)) (.variable 0))
    (located.suffix.map (shiftedOperand translate))

theorem bindSpine_parse (translate : RawTerm → RawTerm) {source : RawTerm} (located : Occurrence source)
    {slot : Nat} {before : List Operand} (parsed : parse (term (· + 1) (translate located.prefix)) = some (slot, before)) :
    parse (bindSpine translate located) =
      some (slot, before ++ .positive (.variable 0) :: located.suffix.map (shiftedOperand translate)) := by
  have original := SignatureNativeInstalledUniverseSpines.parse_exact parsed
  calc
    parse (bindSpine translate located) =
        parse (apply (.variable slot) (before ++ .positive (.variable 0) :: located.suffix.map (shiftedOperand translate))) := by
      unfold bindSpine apply
      rw [List.foldl_append]
      rw [show List.foldl Operand.apply (.variable slot) before = term (· + 1) (translate located.prefix) from original]
      rfl
    _ = _ := parse_apply slot _

end NatCubical.Glue.Sections.SignatureNativeReboundCodeJSyntax
