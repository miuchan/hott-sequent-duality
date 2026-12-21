import CubicalSignatureKaposiKovacsRawRenaming

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRawRenaming

open SignatureKaposiKovacsSyntax (RawTerm RawType RawSignature)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsMemberIdentityReplay (decodedIndex)

private theorem based_then (first next : Nat → Nat) :
    Renaming.underIndex (next ∘ first) = Renaming.underIndex next ∘ Renaming.underIndex first := by
  funext index
  rcases index with _ | _ | index <;> rfl

private theorem decoded_then (first next : Nat → Nat) :
    decodedIndex (next ∘ first) = decodedIndex next ∘ decodedIndex first := by
  funext index
  cases index <;> rfl

/-- Successive source renamings agree with their composition, including
    the endpoint and proof addresses introduced by a based motive. -/
theorem term_then (first next : Nat → Nat) (written : RawTerm) :
    term next (term first written) = term (next ∘ first) written := by
  induction written generalizing first next <;> simp only [term, based_then, Function.comp_apply, *]

theorem type_then (first next : Nat → Nat) (written : RawType) :
    type next (type first written) = type (next ∘ first) written := by
  induction written generalizing first next <;> simp only [type, term_then, decoded_then, *]

/-- Collapse successive openings of a raw signature without changing
    any external token or introducing a fresh index for a prior binder. -/
theorem signature_then (first next : Nat → Nat) (written : RawSignature) :
    signature next (signature first written) = signature (next ∘ first) written := by
  induction written generalizing first next <;> simp only [signature, type_then, decoded_then, *]

theorem addresses_then (first next : Nat → Nat) (written : RawSignature) :
    finalAddresses next (signature first written) ∘ finalAddresses first written =
      finalAddresses (next ∘ first) written := by
  induction written generalizing first next <;> simp only [signature, finalAddresses, decoded_then, *]

end NatCubical.Glue.Sections.SignatureKaposiKovacsRawRenaming
