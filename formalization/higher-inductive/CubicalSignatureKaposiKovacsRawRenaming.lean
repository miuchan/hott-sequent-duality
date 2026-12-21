import CubicalSignatureKaposiKovacsMemberIdentityReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRawRenaming

open SignatureKaposiKovacsSyntax (RawTerm RawType RawSignature)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsMemberIdentityReplay (decodedIndex)

/-- Rename the signature locals of the written term. External tokens
    belong to the other zone, and the motive binds endpoint and proof. -/
def term (addresses : Nat → Nat) : RawTerm → RawTerm
  | .variable index => .variable (addresses index)
  | .positiveApply function argument => .positiveApply (term addresses function) (term addresses argument)
  | .memberIdentity type left right => .memberIdentity (term addresses type) (term addresses left) (term addresses right)
  | .memberRefl type point => .memberRefl (term addresses type) (term addresses point)
  | .memberJ type point motive method endpoint proof =>
    .memberJ (term addresses type) (term addresses point) (term (Renaming.underIndex addresses) motive)
      (term addresses method) (term addresses endpoint) (term addresses proof)
  | .memberBeta type point motive method =>
    .memberBeta (term addresses type) (term addresses point) (term (Renaming.underIndex addresses) motive) (term addresses method)
  | .codeRefl point => .codeRefl (term addresses point)
  | .codeJ point motive method endpoint proof =>
    .codeJ (term addresses point) (term (Renaming.underIndex addresses) motive)
      (term addresses method) (term addresses endpoint) (term addresses proof)
  | .codeBeta point motive method =>
    .codeBeta (term addresses point) (term (Renaming.underIndex addresses) motive) (term addresses method)
  | .externalApply function token => .externalApply (term addresses function) token
  | .infinitaryProduct token body => .infinitaryProduct token (term addresses body)
  | .infinitaryApply function token => .infinitaryApply (term addresses function) token

/-- Positive products bind a signature local and external products leave
    those addresses alone. Their external token is retained. -/
def type (addresses : Nat → Nat) : RawType → RawType
  | .typeUniverse => .typeUniverse
  | .decode code => .decode (term addresses code)
  | .codeIdentity first next => .codeIdentity (term addresses first) (term addresses next)
  | .positiveProduct code body => .positiveProduct (term addresses code) (type (decodedIndex addresses) body)
  | .externalProduct token body => .externalProduct token (type addresses body)

def signature (addresses : Nat → Nat) : RawSignature → RawSignature
  | [] => []
  | head :: tail => type addresses head :: signature (decodedIndex addresses) tail

def finalAddresses (addresses : Nat → Nat) : RawSignature → Nat → Nat
  | [] => addresses
  | _ :: tail => finalAddresses (decodedIndex addresses) tail

private theorem decodedIndex_id : decodedIndex id = id := by
  funext index
  cases index <;> rfl

private theorem underIndex_id : Renaming.underIndex id = id := by
  funext index
  rcases index with _ | _ | index <;> rfl

theorem term_id (written : RawTerm) : term id written = written := by
  induction written <;> simp only [term, underIndex_id, id_eq, *]

theorem type_id (written : RawType) : type id written = written := by
  induction written <;> simp only [type, decodedIndex_id, term_id, *]

theorem signature_id (written : RawSignature) : signature id written = written := by
  induction written <;> simp only [signature, decodedIndex_id, type_id, *]

end NatCubical.Glue.Sections.SignatureKaposiKovacsRawRenaming
