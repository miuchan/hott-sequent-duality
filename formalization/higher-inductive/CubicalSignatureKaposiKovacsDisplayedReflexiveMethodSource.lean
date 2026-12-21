import CubicalSignatureKaposiKovacsDisplayedProofMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedReflexiveMethodSource

open SignatureKaposiKovacsSyntax (RawTerm RawType)
open SignatureKaposiKovacsDisplayedProofMotive (reflexiveSource)

/-- A declaration of the reflexive method for an earlier positive
function taking an endpoint and a proof. -/
structure MethodSource (written : RawType) where
  slot : Nat
  typeSource : RawTerm
  pointSource : RawTerm
  exact_source : written = .decode (reflexiveSource slot typeSource pointSource)

namespace MethodSource

deriving instance DecidableEq for RawTerm
attribute [-instance] instDecidableEqRawTerm

section
attribute [local instance] instDecidableEqRawTerm

/-- The two occurrences of the fixed point must be the same raw term. -/
def parse : (written : RawType) → Option (MethodSource written)
  | .decode (.positiveApply (.positiveApply (.variable slot) point) (.memberRefl type repeated)) =>
      if same : repeated = point then
        some ⟨slot, type, point, by cases same; rfl⟩
      else none
  | _ => none

theorem parse_reflexive (slot : Nat) (typeSource pointSource : RawTerm) :
    parse (.decode (reflexiveSource slot typeSource pointSource)) = some ⟨slot, typeSource, pointSource, rfl⟩ := by
  simp [reflexiveSource, parse]

theorem parse_replays {written : RawType} (selected : MethodSource written) :
    parse written = some selected := by
  obtain ⟨slot, typeSource, pointSource, exact_source⟩ := selected
  cases exact_source
  exact parse_reflexive slot typeSource pointSource

end
end MethodSource
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedReflexiveMethodSource
