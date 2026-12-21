import CubicalSignatureNativeExpandedIntervalProofContinuation
import CubicalSignatureKaposiKovacsRecursiveTermReplay

namespace NatCubical.Glue.Sections.SignatureNativeDecodedBinderReplay

open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsMemberIdentityReplay (CodeReplay)
open SignatureKaposiKovacsRawRenaming (term signature finalAddresses)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay MotiveReplay WholeReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)

universe u
noncomputable section

/-- Adding one actual decoded field weakens the signature locals and
    keeps the external context and every external token intact. -/
def bindChange (scope : Scope.{u}) (formation : TypeForm scope.total) : ScopeChange scope (scope.bind formation) where
  base := Map.identityMap scope.base
  rename := weakeningRenaming (ScopeWeakening.bind scope formation)
  parameters := rfl

theorem bindChange_index (scope : Scope.{u}) (formation : TypeForm scope.total) (slot : Nat) :
    (bindChange scope formation).rename.index slot = slot + 1 := rfl

section WholeElimination

variable {old next : Scope.{u}} {source target : Host.{u}}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay source.identity target.identity) (external : Kernel source target Admits)
  (applications : ApplicationReads source target Admits)
  (move : ScopeChange old next) (admitted : Admits move.base)

private abbrev shifted := term move.rename.index

include converts external applications admitted in
/-- The recursively chosen native J motive is rechecked in the actual
    opened endpoint and proof scope, not in the unextended scope. -/
theorem motive (binder : Binder old.total) (written : RawTerm) :
    ValueReplay source target (move.underMotive binder) written
      (term (move.underMotive binder).rename.index written) :=
  rechecks converts external applications written (move.underMotive binder) admitted

include converts external applications admitted in
/-- Every selected external branch supplies its actual moved domain.
    Structural replay then rechecks the entire branch body. -/
theorem externalBranch {token : Nat} {domain : Fibrant.{u+1,u} old.base}
    (selected : source.external.type old.base token = some domain) (written : RawTerm) :
    target.external.type next.base token = some (move.nextExternal domain) ∧
      ValueReplay source target (move.underExternal domain) written
        (term (move.underExternal domain).rename.index written) :=
  ⟨external.domains admitted selected,
    rechecks converts external applications written (move.underExternal domain)
      (external.underExternal admitted selected)⟩

include converts external applications admitted in
/-- A successful code J recheck preserves the whole chosen decoded
    result line, with both signed readings, under the actual shift. -/
theorem codeJ_whole {start motive method endpoint proof : RawTerm} {value : Value old.total}
    (accepted : RawTerm.elaborate source old (.codeJ start motive method endpoint proof) = some value) :
    WholeReplay source target move (.codeJ start motive method endpoint proof)
      (shifted move (.codeJ start motive method endpoint proof)) value :=
  SignatureKaposiKovacsRecursiveBasedReplay.codeJ_whole source target move converts
    (rechecks converts external applications start move admitted)
    (MotiveReplay.ofValues source target move fun binder =>
      rechecks converts external applications motive (move.underMotive binder) admitted)
    (rechecks converts external applications method move admitted)
    (rechecks converts external applications endpoint move admitted)
    (rechecks converts external applications proof move admitted) accepted

include converts external applications admitted in
/-- For member J the source conversion and full chosen motive line
    are replayed together, including mixed older handles in the motive. -/
theorem memberJ_whole {domain start motive method endpoint proof : RawTerm} {value : Value old.total}
    (accepted : RawTerm.elaborate source old (.memberJ domain start motive method endpoint proof) = some value) :
    WholeReplay source target move (.memberJ domain start motive method endpoint proof)
      (shifted move (.memberJ domain start motive method endpoint proof)) value :=
  SignatureKaposiKovacsRecursiveBasedReplay.memberJ_whole source target move converts
    (rechecks converts external applications domain move admitted)
    (rechecks converts external applications start move admitted)
    (MotiveReplay.ofValues source target move fun binder =>
      rechecks converts external applications motive (move.underMotive binder) admitted)
    (rechecks converts external applications method move admitted)
    (rechecks converts external applications endpoint move admitted)
    (rechecks converts external applications proof move admitted) accepted

end WholeElimination

section Binder

variable (host : Host.{u}) {scope : Scope.{u}} (formation : TypeForm scope.total)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (identityAdmitted : Admits (Map.identityMap scope.base))

abbrev shift (written : RawTerm) := term (fun slot => slot + 1) written

include converts external applications identityAdmitted in
/-- Recheck the entire raw source grammar at the actual added binder.
    Host conversion and external application laws are uniform across
    the lexical contexts reached by the recursion. -/
theorem codes (written : RawTerm) :
    CodeReplay (old := scope) (next := scope.bind formation) host host
      (baseProjection formation) written (shift written) :=
  (rechecks converts external applications written (bindChange scope formation) identityAdmitted).code

include converts external applications identityAdmitted in
/-- All subsequent written declarations recheck with their actual
    terminal two-zone chart under the decoded binder. Their term-code
    obligations are discharged by the structural checker itself. -/
theorem declarations (written : RawSignature) {terminal : Scope.{u}}
    (accepted : checkSignature host scope written = some terminal) :
    Nonempty (SignatureKaposiKovacsRecursiveSignatureReplay.Rechecked host Admits terminal (scope.bind formation)
      (signature (fun slot => slot + 1) written) (finalAddresses (fun slot => slot + 1) written)) :=
  SignatureKaposiKovacsRecursiveSignatureReplay.signature_rechecks external
    (SignatureKaposiKovacsRecursiveTermReplay.code_rechecks converts external applications)
    written (bindChange scope formation) identityAdmitted accepted

end Binder

end
end NatCubical.Glue.Sections.SignatureNativeDecodedBinderReplay
