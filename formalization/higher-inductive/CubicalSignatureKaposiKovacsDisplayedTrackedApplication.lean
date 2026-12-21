import CubicalSignatureKaposiKovacsDisplayedDerivedApplication
import CubicalSignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDerivedApplication (formation application recipe runCompiled)

universe u

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}

theorem sourceFormation {scope : Scope.{u}} {domainToken : Nat} {type}
    (source : RawType.Derives host scope (.externalProduct domainToken .typeUniverse) type)
    {domain : Fibrant.{u+1,u} scope.base} (domainRead : host.external.type scope.base domainToken = some domain) :
    type = formation scope domain := by
  have found := (RawType.elaborate_iff host).mpr source
  have selectedType : RawType.elaborate host scope (.externalProduct domainToken .typeUniverse) =
      some (formation scope domain) := by
    simp only [RawType.elaborate, domainRead]
    rfl
  exact Option.some.inj (found.symm.trans selectedType)

/-- Take the exact product display certified by a successful field
trace and apply it to an argument read in the original external
theory. Both the type and the application are recovered from the
recorded checks, using only the two source tokens. -/
noncomputable def AcceptedField.applyExternal
    (field : AcceptedField other identities) {domainToken : Nat}
    (isProduct : field.written = .externalProduct domainToken .typeUniverse) (argumentToken : Nat) :
    Option (CheckedCode host (fieldErase field.generated.family) (application argumentToken)) := by
  classical
  obtain ⟨scope, context, over, locals, written, selected, source, step, accepted⟩ := field
  change written = .externalProduct domainToken .typeUniverse at isProduct
  subst written
  cases domainRead : host.external.type scope.base domainToken with
  | none => exact none
  | some domain =>
    have same := sourceFormation source domainRead
    subst selected
    have exactRecipe : Recipe.ofDerives source = recipe scope domain domainRead :=
      eq_of_heq (Recipe.source_unique _ _)
    rw [exactRecipe] at accepted
    exact runCompiled scope domain over other identities locals domainRead accepted argumentToken

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
