import CubicalSignatureNativeGeneratedRawArities
import CubicalPrincipalMatchingOrdinalBounds

namespace NatCubical.Glue.Sections.SignatureNativeRawAritySmallSupport

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativePrefixTableContinuity (Probe Relation FibreBounds)
open PrincipalMatching

universe u v w

noncomputable section

/-- A coding for a request family into the support of the ordinal.
    The family of actual generalized probes may live in a larger universe. -/
def Embeds (Request : Type v) (Support : Type w) : Prop :=
  ∃ encode : Request → Support, Function.Injective encode

theorem bound_of_embedding {I : DirectedStages.{u}} {Request : Type v} {Support : Type w}
    (bounded : I.HasCommonBound Support) (small : Embeds Request Support) : I.HasCommonBound Request := by
  classical
  obtain ⟨encode, injective⟩ := small
  intro requested
  let stage (code : Support) : I.Stage :=
    if found : ∃ point, encode point = code then requested (Classical.choose found) else I.start
  obtain ⟨common, above⟩ := bounded stage
  refine ⟨common, fun point => ?_⟩
  have here : ∃ original, encode original = encode point := ⟨point, rfl⟩
  have shape : stage (encode point) = requested point := by
    unfold stage
    rw [dite_eq_left here]
    exact congrArg requested (injective (Classical.choose_spec here))
  exact shape ▸ above (encode point)

section Syntax

variable {A : Context.{u}}

/-- Every original product position and every generalized table probe
    and relation has a code in the chosen small support. No common size
    estimate on parameter families is imposed beyond these codings. -/
def Supported (Support : Type u) : {F : Endofunctor A} → Generated F → Prop
  | _, .carrier | _, .fixed _ | _, .path => True
  | _, .substitute first next => Supported Support first ∧ Supported Support next
  | _, .parameter body _ => Supported Support body
  | _, .product (J := J) _ children => Embeds J Support ∧ ∀ i, Supported Support (children i)
  | _, .compare _ _ first next common => Supported Support first ∧ Supported Support next ∧ Supported Support common
  | _, .tabulate (K := K) q _ body =>
    (∀ {d : Nat} (parameter : K.At d), Embeds (Probe q parameter) Support ∧ Embeds (Relation q parameter) Support) ∧
      Supported Support body
  | _, .restrict body _ _ => Supported Support body

theorem bounds {Support : Type u} {I : DirectedStages.{u}} (common : I.HasCommonBound Support)
    {F : Endofunctor A} (arity : Generated F) (supported : Supported Support arity) : arity.Bounds I := by
  induction arity with
  | carrier | fixed | path => exact True.intro
  | substitute _ _ first next => exact ⟨first supported.1, next supported.2⟩
  | parameter _ _ body => exact body supported
  | product _ _ children => exact ⟨bound_of_embedding common supported.1, fun j => children j (supported.2 j)⟩
  | compare _ _ _ _ _ first next middle => exact ⟨first supported.1, next supported.2.1, middle supported.2.2⟩
  | tabulate q _ _ body =>
    exact ⟨⟨fun parameter => bound_of_embedding common (supported.1 parameter).1,
      fun parameter => bound_of_embedding common (supported.1 parameter).2⟩, body supported.2⟩
  | restrict _ _ _ body => exact body supported

/-- The chosen support generates a single ordinal bound for every
    ingredient of the original declared raw arity. -/
theorem canonical_bounds {Support : Type u} {F : Endofunctor A} (arity : Generated F)
    (supported : Supported Support arity) : arity.Bounds ((SupportOrdinal.shape Support).directed (SupportOrdinal.start Support)) :=
  bounds (SupportOrdinal.common_bound Support) arity supported

end Syntax
end
end NatCubical.Glue.Sections.SignatureNativeRawAritySmallSupport
