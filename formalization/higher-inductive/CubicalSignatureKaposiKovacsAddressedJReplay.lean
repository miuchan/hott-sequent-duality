import CubicalSignatureKaposiKovacsAddressedProductCuts

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedJReplay

open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsAddressedProductFormation (readFormationAt formation_code)
open SignatureKaposiKovacsAddressedProductCuts (State)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {start : Synthesized scope.total}
  {token : Nat} {body method endpoint proof : RawTerm}
  (checked : JRead host scope start (.infinitaryProduct token body) method endpoint proof)

/-- Add the checked continuation to the value of the actual original
    native kernel. The body is read below its selected motive binder. -/
def withFormation (position : Nat) : Option (State scope) :=
  (readFormationAt host (scope.underMotive checked.binder) token body position).map fun selected =>
    ⟨.core checked.result.output, some ⟨⟨_, selected.product, checked.result.arguments.identity⟩, selected.tail⟩⟩

/-- Both the emitted universe code and complete checked output agree
    with the recorded product at the actual simultaneous J arguments. -/
theorem output_read {position : Nat} {state : State scope} (accepted : withFormation checked position = some state) :
    ∃ entry : Host.ComputedProductProvenance scope, state.provenance = some entry ∧
      state.value = .core checked.result.output ∧
      entry.head.substitution.thenMap entry.head.product.form.name =
        checked.premises.data.atArguments checked.result.arguments.identity := by
  obtain ⟨selected, read, rfl⟩ := Option.map_eq_some_iff.mp accepted
  have name := congrArg SignatureSurface.Term.name
    (Option.some.inj ((formation_code read).symm.trans checked.premises.codeAt))
  refine ⟨_, rfl, rfl, ?_⟩
  exact congrArg checked.result.arguments.identity.thenMap (name.trans checked.premises.code_exact.symm)

def readCodeAt (host : Host.{u}) (scope : Scope.{u}) (first : RawTerm) (token : Nat)
    (body method endpoint proof : RawTerm) (position : Nat) : Option (State scope) :=
  (SignatureNativePrefixCodeJSource.readCodeJ host scope first (.infinitaryProduct token body) method endpoint proof).bind
    fun found => withFormation found.call position

def readMemberAt (host : Host.{u}) (scope : Scope.{u}) (domain first : RawTerm) (token : Nat)
    (body method endpoint proof : RawTerm) (position : Nat) : Option (State scope) :=
  (SignatureNativePrefixMemberJSource.readMemberJ host scope domain first
    (.infinitaryProduct token body) method endpoint proof).bind fun found => withFormation found.call position

theorem code_accepts {first : RawTerm} {position : Nat} {state : State scope}
    (read : readCodeAt host scope first token body method endpoint proof position = some state) :
    RawTerm.elaborate host scope (.codeJ first (.infinitaryProduct token body) method endpoint proof) = some state.value := by
  obtain ⟨found, _, formation⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, value, _⟩ := output_read found.call formation
  exact found.checks.trans (congrArg some value.symm)

theorem member_accepts {domain first : RawTerm} {position : Nat} {state : State scope}
    (read : readMemberAt host scope domain first token body method endpoint proof position = some state) :
    RawTerm.elaborate host scope (.memberJ domain first (.infinitaryProduct token body) method endpoint proof) = some state.value := by
  obtain ⟨found, _, formation⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, value, _⟩ := output_read found.call formation
  exact found.checks.trans (congrArg some value.symm)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedJReplay
