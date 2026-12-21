import CubicalSignatureNativeCodeJArgumentSpine
import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeCompositeCodeJMotive

open SignatureSurface (Term MemberAt Synthesized)
open SignatureSurface.Binding (memberMeaning)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeInstalledUniverseSpines (Operand apply)
open SignatureNativeCodeJArgumentSpine (elaborate_apply evaluateSuffix)
open SignatureNativePrefixCodeJSource (Elimination)

universe u

noncomputable section

/-- The literal mixed code application stays in the identity domain below the external binder. -/
def written (token address : Nat) (arguments : List Operand) (first last : RawTerm) : RawTerm :=
  .infinitaryProduct token (.memberIdentity (apply (.variable address) arguments) first last)

variable {host : Host.{u}} {scope : Scope.{u}} {token address : Nat} {arguments : List Operand} {first last : RawTerm}
  {output : Term scope.total russellUniverse.{u}}

/-- The original checker selects the external domain, the code-valued
    application, and both member conversions before forming this Π. -/
structure Trace (host : Host.{u}) (scope : Scope.{u}) (token address : Nat)
    (arguments : List Operand) (first last : RawTerm) (output : Term scope.total russellUniverse.{u}) where
  external : Fibrant.{u+1,u} scope.base
  externalAt : host.external.type scope.base token = some external
  code : Term (scope.underExternal external).total russellUniverse.{u}
  codeAt : RawTerm.code host (scope.underExternal external) (apply (.variable address) arguments) = some code
  lower : MemberAt code.name
  upper : MemberAt code.name
  lowerAt : (RawTerm.elaborate host (scope.underExternal external) first).bind (host.atMember code) = some lower
  upperAt : (RawTerm.elaborate host (scope.underExternal external) last).bind (host.atMember code) = some upper
  formed : output = Product.form ⟨external.reindex scope.parameters, Term.named (memberMeaning lower upper).code⟩

theorem invert (checked : RawTerm.code host scope (written token address arguments first last) = some output) :
    Nonempty (Trace host scope token address arguments first last output) := by
  obtain ⟨lexical, accepted, erases⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp checked)
  obtain ⟨domain, domainAt, body, bodyAt, rfl⟩ :=
    (RawTerm.infinitary_product_iff host scope token (.memberIdentity (apply (.variable address) arguments) first last) lexical).mp accepted
  obtain ⟨identity, checkedBody, erasedBody⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp bodyAt)
  obtain ⟨code, codeAt, lower, upper, lowerAt, upperAt, rfl⟩ :=
    (RawTerm.member_identity_iff host (scope.underExternal domain) (apply (.variable address) arguments) first last identity).mp checkedBody
  have sameBody : body = Term.named (memberMeaning lower upper).code :=
    (Synthesized.code.inj (Option.some.inj erasedBody)).symm
  subst body
  exact ⟨⟨domain, domainAt, code, codeAt, lower, upper, lowerAt, upperAt,
    (Synthesized.code.inj (Option.some.inj erases)).symm⟩⟩

namespace Trace

variable (trace : Trace host scope token address arguments first last output)

abbrev body := Term.named (memberMeaning trace.lower trace.upper).code

theorem body_checked : RawTerm.code host (scope.underExternal trace.external)
    (.memberIdentity (apply (.variable address) arguments) first last) = some trace.body := by
  have evaluated := (RawTerm.member_identity_iff host (scope.underExternal trace.external)
    (apply (.variable address) arguments) first last _).mpr
      ⟨trace.code, trace.codeAt, trace.lower, trace.upper, trace.lowerAt, trace.upperAt, rfl⟩
  exact code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, evaluated, rfl⟩)

include trace in
theorem replays : RawTerm.code host scope (written token address arguments first last) = some output := by
  have formed := (RawTerm.infinitary_product_iff host scope token (.memberIdentity (apply (.variable address) arguments) first last) _).mpr
    ⟨trace.external, trace.externalAt, trace.body, trace.body_checked, rfl⟩
  have checked := code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, formed, rfl⟩)
  exact checked.trans (congrArg some trace.formed.symm)

/-- The selected code is exactly the result of the original lexical mixed cuts. -/
theorem application_exact : (evaluateSuffix host (scope.underExternal trace.external)
    (RawTerm.elaborate host (scope.underExternal trace.external) (.variable address)) arguments).bind Host.asCode = some trace.code :=
  (congrArg (fun result => result.bind Host.asCode)
    (elaborate_apply host (scope.underExternal trace.external) (.variable address) arguments).symm).trans trace.codeAt

end Trace

/-- The prepared outer kernel motive has the same classifier as the exact composite recheck. -/
theorem prepared {start method endpoint proof : RawTerm}
    (found : Elimination host scope start (written token address arguments first last) method endpoint proof) :
    ∃ trace : Trace host (scope.underMotive found.binder) token address arguments first last found.fixed.premises.code,
      found.fixed.premises.data.code =
        (Product.form ⟨trace.external.reindex (scope.underMotive found.binder).parameters, trace.body⟩).name := by
  obtain ⟨trace⟩ := invert found.fixed.premises.codeAt
  exact ⟨trace, found.fixed.premises.code_exact.trans (congrArg Term.name trace.formed)⟩

end
end NatCubical.Glue.Sections.SignatureNativeCompositeCodeJMotive
