import CubicalSignatureComputationPositionCompose

namespace NatCubical.Glue.Sections.SignatureGeneratedComputations

open PrincipalMatching PrincipalMatching.DecodedConstructors

universe m

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

/-- The source contains a finite call at a typed lexical position.
    For an infinitary argument the path retains the resolved branch. -/
def HasFiniteCall (source : Raw) : Prop :=
  ∃ (head : Nat) (labels : List Nat) (count : Nat) (operands : Fin count → Raw),
    Nonempty (Position source (.finiteCall head labels count operands))

abbrev NoFiniteCall (source : Raw) : Prop := ¬ HasFiniteCall source

namespace HasFiniteCall

theorem root (head : Nat) (labels : List Nat) (count : Nat) (operands : Fin count → Raw) :
    HasFiniteCall (.finiteCall head labels count operands) :=
  ⟨head, labels, count, operands, ⟨.here⟩⟩

theorem ofPosition {root node : Raw} (path : Position root node) (found : HasFiniteCall node) : HasFiniteCall root := by
  obtain ⟨head, labels, count, operands, ⟨relative⟩⟩ := found
  exact ⟨head, labels, count, operands, ⟨path.compose relative⟩⟩

theorem ofChild {root node : Raw} (edge : Child root node) (found : HasFiniteCall node) : HasFiniteCall root :=
  ofPosition (.descend .here edge) found

end HasFiniteCall

namespace NoFiniteCall

theorem atPosition {root node : Raw} (path : Position root node) (clean : NoFiniteCall root) : NoFiniteCall node :=
  fun found => clean (HasFiniteCall.ofPosition path found)

theorem atChild {root node : Raw} (edge : Child root node) (clean : NoFiniteCall root) : NoFiniteCall node :=
  atPosition (.descend .here edge) clean

theorem finiteCall {head : Nat} {labels : List Nat} {count : Nat} {operands : Fin count → Raw}
    (clean : NoFiniteCall (.finiteCall head labels count operands)) : False :=
  clean (HasFiniteCall.root head labels count operands)

end NoFiniteCall

end NatCubical.Glue.Sections.SignatureGeneratedComputations
