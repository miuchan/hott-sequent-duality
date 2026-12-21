import CubicalSignatureNativeProductOperandCollision
import CubicalSignatureKaposiKovacsComputedProductLiteralReplay
import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativeProductOperandCutFailure

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (MemberAt Term Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument)
open SignatureNativePrefixCodeJSource (codeJ_exact)
open SignatureBasedSourceReindex (kernel_output kernelMember)
open SignatureBasedJReplay (kernel_reflexivity)
open SignatureKaposiKovacsComputedProductLiteralReplay (formation_code)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
open SignatureNativeProductOperandCollision

noncomputable section

private theorem transported_member {X : Context.{u}} {first shifted : Map X russellUniverse.{u}} (same : first = shifted)
    (value : MemberAt first) : Synthesized.member first value = .member shifted (same ▸ value) := by
  cases same
  rfl

private theorem reflexive_member {motive : RawTerm} {formation : Host.ProductReading opened.total}
    (formed : RawTerm.readProductFormation host opened motive = some formation)
    (accepted : ∃ output, RawTerm.elaborate host extended
      (.codeJ (.variable 1) motive (.variable 0) (.variable 1) (.codeRefl (.variable 1))) = some (.core output)) :
    ∃ member : MemberAt (bind.refl.thenMap formation.product.form.name),
      RawTerm.elaborate host extended (.codeJ (.variable 1) motive (.variable 0) (.variable 1) (.codeRefl (.variable 1))) =
        some (.core (.member _ member)) := by
  obtain ⟨output, read⟩ := accepted
  obtain ⟨⟨start, startAt, call⟩, _, checked⟩ := codeJ_exact.mp read
  have startName : start = A := Option.some.inj (startAt.symm.trans rfl)
  subst start
  obtain ⟨binder, inferred, premises, endpoint, endpointAt, proof, proofAt, result, kernelAt⟩ := call
  have binderName : binder = bind := Option.some.inj (inferred.symm.trans rfl)
  subst binder
  have endName : endpoint = rawStart := Option.some.inj (endpointAt.symm.trans rfl)
  subst endpoint
  have proofName : proof = rawProof := Option.some.inj (proofAt.symm.trans rfl)
  subst proof
  have reflexive := kernel_reflexivity host.identity rawStart inferred premises.data premises.body premises.converted
    (show SignatureSurface.Binding.reflectReflexivity rawStart = some rawProof from rfl) kernelAt
  have motiveName : premises.code = formation.product.form :=
    Option.some.inj (premises.codeAt.symm.trans (formation_code formed))
  have codeName : premises.data.atArguments result.arguments.identity = bind.refl.thenMap formation.product.form.name :=
    (congrArg (fun args : Arguments bind => args.identity.thenMap premises.data.code) reflexive).trans
      (congrArg bind.refl.thenMap (premises.code_exact.trans (congrArg Term.name motiveName)))
  let member : MemberAt (bind.refl.thenMap formation.product.form.name) := codeName ▸ kernelMember result
  have core := (kernel_output result).trans (transported_member codeName (kernelMember result))
  exact ⟨member, read.trans (congrArg (fun value => some (Value.core value))
    ((Value.core.inj checked).symm.trans core))⟩

/-- The alias J emits precisely the code tested by the auxiliary reader. -/
theorem alias_member :
    ∃ member : MemberAt (operandCode stopping),
      RawTerm.elaborate host extended aliasOperand = some (.core (.member _ member)) :=
  reflexive_member alias_formation alias_accepts

/-- The literal J checks at the same code in the very same extended scope. -/
theorem retained_member :
    ∃ member : MemberAt (operandCode retaining),
      RawTerm.elaborate host extended functionSource = some (.core (.member _ member)) :=
  reflexive_member complete_formation literal_accepts

def aliasFirst : RawTerm := .infinitaryApply aliasOperand 4
def aliasSecond : RawTerm := .infinitaryApply aliasFirst 6

private theorem no_head {code : Map extended.total russellUniverse.{0}} (member : MemberAt code) (token : Nat) :
    host.smallApplyWithOrigin extended (.core (.member code member)) token = none :=
  (host.smallApplyWithOrigin_eq_none_iff extended (.core (.member code member)) token).mpr
    ⟨rfl, host.smallApplyAtOrigin_core extended _ token⟩

private theorem same_domain :
    (naturals extended.base).reindex extended.parameters = stopping.head.product.domain.reindex stopping.head.substitution := by
  change (naturals base).reindex extended.parameters = ((naturals base).reindex opened.parameters).reindex bind.refl
  exact (naturals_reindex extended.parameters).trans
    (((congrArg (fun (domain : Fibrant.{1,0} opened.total) => domain.reindex bind.refl)
      (naturals_reindex opened.parameters)).trans (naturals_reindex bind.refl)).symm)

def aliasArgument : Argument (stopping.head.product.domain.reindex stopping.head.substitution) :=
  same_domain ▸ ExternalTheory.pullArgument extended.parameters (numeral base 4)

abbrev aliasCutCode := aliasArgument.term.name.thenMap (stopping.head.product.reindex stopping.head.substitution).body.name

/-- The public checker accepts the first cut of the alias. Its native
    selected result is a member of the instantiated body code. -/
theorem alias_first_accepts :
    ∃ result : MemberAt aliasCutCode,
      RawTerm.elaborate host extended aliasFirst = some (.core (.member aliasCutCode result)) := by
  obtain ⟨operand, accepted⟩ := alias_member
  have head := congrArg (Option.map Host.ComputedProductProvenance.head) stops
  have cut := host.smallApplyComputed_replays extended operand
    (fun _ => RawTerm.readComputedProduct host extended aliasOperand) stopping.head head rfl
    (numeral base 4) rfl same_domain
  exact ⟨_, RawTerm.infinitary_apply_of_computed host extended accepted (no_head operand 4) cut⟩

theorem alias_first_provenance :
    RawTerm.readComputedProductProvenance host extended aliasFirst = none := by
  obtain ⟨operand, accepted⟩ := alias_member
  obtain ⟨result, applied⟩ := alias_first_accepts
  exact (RawTerm.readComputedProductProvenance_of_apply host extended accepted stops applied).trans
    (alias_cannot_advance 4 (.core (.member aliasCutCode result)))

/-- The second written application of the alias fails in the actual
    checker: the host table is empty and the first cut retained no head. -/
theorem alias_second_declines : RawTerm.elaborate host extended aliasSecond = none := by
  obtain ⟨result, applied⟩ := alias_first_accepts
  rw [aliasSecond, RawTerm.elaborate, applied]
  simp only [Option.bind_eq_bind, Option.bind_some, no_head result 6, Option.orElse_none,
    alias_first_provenance, Option.map_none]
  rfl

private theorem retained_domain :
    (naturals extended.base).reindex extended.parameters = retaining.head.product.domain.reindex retaining.head.substitution :=
  same_domain

def retainedArgument : Argument (retaining.head.product.domain.reindex retaining.head.substitution) :=
  retained_domain ▸ ExternalTheory.pullArgument extended.parameters (numeral base 4)

abbrev retainedCutCode := retainedArgument.term.name.thenMap (retaining.head.product.reindex retaining.head.substitution).body.name
abbrev retainedInner : Host.ComputedProductHead extended :=
  ⟨nativeInnerSite.total, innerProduct, retaining.head.bodySubstitution retainedArgument⟩

theorem retained_first_accepts :
    ∃ result : MemberAt retainedCutCode,
      RawTerm.elaborate host extended firstApplication = some (.core (.member retainedCutCode result)) := by
  obtain ⟨operand, accepted⟩ := retained_member
  have head := congrArg (Option.map Host.ComputedProductProvenance.head) retains
  have cut := host.smallApplyComputed_replays extended operand
    (fun _ => RawTerm.readComputedProduct host extended functionSource) retaining.head head rfl
    (numeral base 4) rfl retained_domain
  exact ⟨_, RawTerm.infinitary_apply_of_computed host extended accepted (no_head operand 4) cut⟩

private theorem retained_inner_code :
    retainedInner.substitution.thenMap retainedInner.product.form.name = retainedCutCode :=
  retaining.head.bodySubstitution_code retainedArgument innerProduct rfl

theorem retained_first_provenance :
    RawTerm.readComputedProductProvenance host extended firstApplication = some ⟨retainedInner, .last⟩ := by
  obtain ⟨operand, accepted⟩ := retained_member
  obtain ⟨result, applied⟩ := retained_first_accepts
  exact (RawTerm.readComputedProductProvenance_of_apply host extended accepted retains applied).trans
    (host.advanceProduct_replays extended retaining.head innerProduct rfl .last
      (numeral base 4) rfl retained_domain result retained_inner_code)

private theorem retained_inner_domain :
    (naturals extended.base).reindex extended.parameters = retainedInner.product.domain.reindex retainedInner.substitution :=
  (naturals_reindex extended.parameters).trans
    (((congrArg (fun (domain : Fibrant.{1,0} nativeInnerSite.total) => domain.reindex retainedInner.substitution)
      (naturals_reindex nativeInnerSite.parameters)).trans (naturals_reindex retainedInner.substitution)).symm)

theorem retained_second_accepts :
    ∃ (code : Map extended.total russellUniverse.{0}) (result : MemberAt code),
      RawTerm.elaborate host extended applicationSource = some (.core (.member code result)) := by
  obtain ⟨first, read⟩ := retained_first_accepts
  have head := congrArg (Option.map Host.ComputedProductProvenance.head) retained_first_provenance
  have cut := host.smallApplyComputed_replays extended first
    (fun _ => RawTerm.readComputedProduct host extended firstApplication) retainedInner head retained_inner_code
    (numeral base 6) rfl retained_inner_domain
  exact ⟨_, _, RawTerm.infinitary_apply_of_computed host extended read (no_head first 6) cut⟩

/-- The code collision in the auxiliary search has an observable
    consequence for the public checker on the two checked spellings. -/
theorem written_cut_difference :
    RawTerm.elaborate host extended aliasSecond = none ∧
      ∃ (code : Map extended.total russellUniverse.{0}) (result : MemberAt code),
        RawTerm.elaborate host extended applicationSource = some (.core (.member code result)) :=
  ⟨alias_second_declines, retained_second_accepts⟩

end
end NatCubical.Glue.Sections.SignatureNativeProductOperandCutFailure
