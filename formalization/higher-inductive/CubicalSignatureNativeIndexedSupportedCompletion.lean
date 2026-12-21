import CubicalSignatureNativeIndexedBlockTape
import CubicalSignatureNativeRawAritySmallSupport

namespace NatCubical.Glue.Sections.SignatureNativeIndexedSupportedCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Endofunctor Signature Stage)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativeIndexedGuardedOperations (FamilyAlgebra signature)
open SignatureNativeIndexedAlgebraExtension (labels base)
open SignatureNativeSuccessiveIndexedExtensions (Installation)
open SignatureNativeIndexedBlockTape (Tape)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawAritySmallSupport (Embeds)
open PrincipalMatching

universe u v

noncomputable section

variable {A : Context.{u}} {Support : Type u}

private theorem compose_embeddings {Request : Type v} {Prior Next : Type u}
    (prior : Embeds Request Prior) (next : Embeds Prior Next) : Embeds Request Next := by
  obtain ⟨first, firstInjective⟩ := prior
  obtain ⟨last, lastInjective⟩ := next
  exact ⟨last ∘ first, fun _ _ same => firstInjective (lastInjective same)⟩

open SignatureNativeRawAritySmallSupport in
theorem widen {Prior : Type u} {F : Endofunctor A}
    (arity : Generated F) (into : Embeds Prior Support) (prior : Supported Prior arity) :
    Supported Support arity := by
  induction arity with
  | carrier | fixed | path => exact True.intro
  | substitute _ _ inside outside => exact ⟨inside prior.1, outside prior.2⟩
  | parameter _ _ body => exact body prior
  | product _ _ children => exact ⟨compose_embeddings prior.1 into, fun i => children i (prior.2 i)⟩
  | compare _ _ _ _ _ first next common => exact ⟨first prior.1, next prior.2.1, common prior.2.2⟩
  | tabulate _ _ _ body =>
    exact ⟨fun parameter => ⟨compose_embeddings (prior.1 parameter).1 into,
      compose_embeddings (prior.1 parameter).2 into⟩, body prior.2⟩
  | restrict _ _ _ body => exact body prior

/-- The generated input and guard of an original rule are both bounded
    by the same support of generalized probes. -/
structure SupportedRule (Support : Type u) (theory : Signature A) where
  input : Generated theory.input
  guard : Generated theory.guard
  inputSupport : SignatureNativeRawAritySmallSupport.Supported Support input
  guardSupport : SignatureNativeRawAritySmallSupport.Supported Support guard

def SupportedRule.embed {Prior : Type u} {rule : Signature A}
    (data : SupportedRule Prior rule) (into : Embeds Prior Support) : SupportedRule Support rule :=
  ⟨data.input, data.guard, widen data.input into data.inputSupport, widen data.guard into data.guardSupport⟩

variable {I : Type (u+1)} (operations : I → Signature A) (initialStage : Stage (signature operations))

abbrev history := FromStage.history (O := SupportOrdinal.shape Support) (signature operations)
  initialStage (SupportOrdinal.start Support)

/-- The original input and guard are evaluated on the actual joined
    history, with bounds for the chosen directed order. -/
def completionAt {O : OrdinalShape.{u}} (start : O.Index) (later : ∀ i, ∃ j, O.before i j)
    (input : ∀ i, Generated (operations i).input) (guard : ∀ i, Generated (operations i).guard)
    (inputBounds : ∀ i, (input i).Bounds (O.directed start)) (guardBounds : ∀ i, (guard i).Bounds (O.directed start)) :
    (FromStage.history (O := O) (signature operations) initialStage start).Complete := by
  let system := (FromStage.history (O := O) (signature operations) initialStage start).before
  have pointwise : system.cocone.Pointwise :=
    ⟨system.chain.represented, fun _ _ same => (system.chain.inclusion_equal_iff _ _).mp same⟩
  exact SignatureNativeIndexedGuardedOperations.completion operations initialStage start later
    (fun i => (input i).preserves (inputBounds i) system.cocone pointwise)
    (fun i => (guard i).preserves (guardBounds i) system.cocone pointwise)

/-- At the shared support ordinal every rule is continuous on the
    actual mixed history, including inputs created by other labels. -/
def completion (rules : ∀ i, SupportedRule Support (operations i)) :
    (history (Support := Support) operations initialStage).Complete :=
  completionAt operations initialStage (SupportOrdinal.start Support) SupportOrdinal.later
    (fun i => (rules i).input) (fun i => (rules i).guard)
    (fun i => SignatureNativeRawAritySmallSupport.canonical_bounds (rules i).input (rules i).inputSupport)
    (fun i => SignatureNativeRawAritySmallSupport.canonical_bounds (rules i).guard (rules i).guardSupport)

variable {M : Type (u+1)} {earlier : I → Signature A} {added : M → Signature A}
  (initial : FamilyAlgebra earlier)

/-- Install new labelled constructors over the original named algebra
    using only support-bounded continuity. -/
def install (rules : ∀ i, SupportedRule Support (labels earlier added i)) : Installation earlier added initial where
  order := SupportOrdinal.shape Support
  seed := SupportOrdinal.start Support
  least := SupportOrdinal.least
  complete := completion (labels earlier added) (base earlier added initial) rules

variable {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
  (tape : Tape initial result)

/-- Construct the grouped ordinal installation from the original
    supported rules. The tape determines the exact label transport. -/
def combined (rules : ∀ i, SupportedRule Support (current i)) : Installation earlier tape.addedRules initial :=
  install initial fun i => (tape.grouping.back.rule i).symm ▸ rules (tape.grouping.back.label i)

end
end NatCubical.Glue.Sections.SignatureNativeIndexedSupportedCompletion
