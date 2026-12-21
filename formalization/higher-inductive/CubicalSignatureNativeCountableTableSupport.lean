import CubicalSignatureNativeRawAritySmallSupport
import CubicalSignatureNativeCompiledFiniteTableTower

namespace NatCubical.Glue.Sections.SignatureNativeCountableTableSupport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativePrefixTableContinuity (Probe Relation FibreBounds)
open SignatureNativeCompiledFiniteTableTower (Discrete)
open SignatureNativeRawAritySmallSupport (Embeds bound_of_embedding)
open PrincipalMatching

universe u z

/-- The source rank is implicit in a probe code. Its target rank,
    complete substitution and natural-number tag are recorded. -/
abbrev ProbeCode (d : Nat) := Σ e : Nat, CubeSub d e × Nat

/-- The two native equation constructors retain their different
    substitution data. Congruence proofs are proposition-valued. -/
abbrev EquationCode (d : Nat) :=
  Σ point : ProbeCode d, (Σ f : Nat, CubeSub point.1 f) ⊕ CubeSub d point.1

abbrev Support : Type := Σ d : Nat, ProbeCode d ⊕ EquationCode d

variable {S K : Context.{u}} (tag : ∀ e, S.At e → Nat)
  (injective : ∀ e, Function.Injective (tag e))
  {d : Nat} (parameter : K.At d)

def probeCode (point : Probe (snd S K) parameter) : ProbeCode d :=
  ⟨point.degree, point.sub, tag point.degree point.slot.1⟩

include injective in
theorem probeCode_injective : Function.Injective (probeCode tag parameter) := by
  rintro ⟨e, before, ⟨source, tick⟩, over⟩ ⟨f, after, ⟨target, time⟩, fits⟩ same
  have rank : e = f := congrArg Sigma.fst same
  subst f
  have pair : (before, tag e source) = (after, tag e target) := eq_of_heq (Sigma.mk.inj same).2
  have move : before = after := congrArg Prod.fst pair
  have coordinate : source = target := injective e (congrArg Prod.snd pair)
  subst after target
  have clockEq : tick = time := over.trans fits.symm
  subst time
  rfl

def equationCode : Relation (snd S K) parameter → EquationCode d
  | .restrict point move => ⟨probeCode tag parameter point, .inl ⟨_, move⟩⟩
  | .congruent point replacement _ => ⟨probeCode tag parameter point, .inr replacement⟩

include injective in
theorem equationCode_injective : Function.Injective (equationCode tag parameter) := by
  intro first next same
  cases first with
  | restrict point moved =>
    cases next with
    | restrict next shifted =>
      have probes := probeCode_injective tag injective parameter (congrArg Sigma.fst same)
      subst next
      have payload := Sum.inl.inj (eq_of_heq (Sigma.mk.inj same).2)
      have rank := congrArg Sigma.fst payload
      cases rank
      have equal := eq_of_heq (Sigma.mk.inj payload).2
      cases equal
      rfl
    | congruent next replacement equivalent =>
      have probes := probeCode_injective tag injective parameter (congrArg Sigma.fst same)
      subst next
      cases (eq_of_heq (Sigma.mk.inj same).2)
  | congruent point replacement equivalent =>
    cases next with
    | restrict next shifted =>
      have probes := probeCode_injective tag injective parameter (congrArg Sigma.fst same)
      subst next
      cases (eq_of_heq (Sigma.mk.inj same).2)
    | congruent next other agrees =>
      have probes := probeCode_injective tag injective parameter (congrArg Sigma.fst same)
      subst next
      have replacements := Sum.inr.inj (eq_of_heq (Sigma.mk.inj same).2)
      cases replacements
      rfl

include tag injective in
theorem project_probe_embeds : Embeds (Probe (snd S K) parameter) Support :=
  ⟨fun point => ⟨d, .inl (probeCode tag parameter point)⟩, fun _ _ same =>
    probeCode_injective tag injective parameter (Sum.inl.inj (eq_of_heq (Sigma.mk.inj same).2))⟩

include tag injective in
theorem project_relation_embeds : Embeds (Relation (snd S K) parameter) Support :=
  ⟨fun equation => ⟨d, .inr (equationCode tag parameter equation)⟩, fun _ _ same =>
    equationCode_injective tag injective parameter (Sum.inr.inj (eq_of_heq (Sigma.mk.inj same).2))⟩

section NaturalSlots

variable {K : Context.{0}} {d : Nat} (parameter : K.At d)

private def natTag (e : Nat) (label : (Discrete Nat).At e) : Nat := label.down

private theorem natTag_injective (e : Nat) : Function.Injective (natTag e) :=
  fun _ _ same => congrArg ULift.up same

/-- The actual constant natural-number slot fibre embeds, for any
    written external clock and any generalized parameter. -/
theorem probe_embeds : Embeds (Probe (snd (Discrete Nat) K) parameter) Support :=
  project_probe_embeds natTag natTag_injective parameter

theorem relation_embeds : Embeds (Relation (snd (Discrete Nat) K) parameter) Support :=
  project_relation_embeds natTag natTag_injective parameter

theorem fibreBounds {I : DirectedStages.{z}} (bounded : I.HasCommonBound Support) :
    FibreBounds (snd (Discrete Nat) K) I :=
  ⟨fun parameter => bound_of_embedding bounded (probe_embeds parameter),
    fun parameter => bound_of_embedding bounded (relation_embeds parameter)⟩

theorem canonicalFibreBounds :
    FibreBounds (snd (Discrete Nat) K) ((SupportOrdinal.shape Support).directed (SupportOrdinal.start Support)) :=
  fibreBounds (SupportOrdinal.common_bound Support)

end NaturalSlots
end NatCubical.Glue.Sections.SignatureNativeCountableTableSupport
