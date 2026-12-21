import CubicalSignatureNativeScopedExternalIdentityCompleteness
import CubicalSignatureNativeRecursiveReplayExample

namespace NatCubical.Glue.Sections.SignatureNativeScopedExternalIdentityExample

open SignatureKaposiKovacsSyntax (RawTerm RawType RawSignature Scope checkSignature)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeRecursiveReplayExample (host conversions kernel applications Admitted)
open SignatureNativeScopedExternalIdentityCompleteness
  (ExternalIdentity CodeAdmission TypeAdmission compile_externalIdentity_after_universe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (compile)
open SignatureNativeRawMemberSlotIdentityCompiler (initial)
open SignatureNativeAutomaticPointQueries (native)

noncomputable section

private abbrev root := Prefix.native base
private abbrev start := Scope.empty base

def site : Site root.paths start where
  input := external root.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

/-- Two nested external binders surround the identity. The left code
    opens two more external domains, while the right opens one. -/
def left : RawTerm := .infinitaryProduct 11 (.infinitaryProduct 12 (.variable 0))
def right : RawTerm := .infinitaryProduct 13 (.variable 0)

def declaration : RawType := .externalProduct 7 (.externalProduct 8 (.codeIdentity left right))

def written : RawSignature := [.typeUniverse, declaration, .typeUniverse]

private def grammar : ExternalIdentity declaration :=
  .external 7 (.external 8 (.identity (.product 11 (.product 12 (.var 0))) (.product 13 (.var 0))))

private theorem codeAdmission {source : RawTerm} (shape : ExternalCode source) (scope : Scope.{0}) :
    CodeAdmission host Admitted scope shape := by
  induction shape generalizing scope with
  | var _ => exact True.intro
  | product _ _ ih =>
    intro domain _
    exact ⟨True.intro, ih (scope.underExternal domain)⟩

private theorem typeAdmission {source : RawType} (shape : ExternalIdentity source) (scope : Scope.{0}) :
    TypeAdmission host Admitted scope shape := by
  induction shape generalizing scope with
  | identity lower upper => exact ⟨codeAdmission lower scope, codeAdmission upper scope⟩
  | external _ _ ih =>
    intro domain _
    exact ⟨True.intro, ih (scope.underExternal domain)⟩

private abbrev driver := native (B := base) conversions kernel applications (fun _ => True.intro)

/-- The original raw entry installs the universe, the entire named
    identity product, and a final fresh universe in its returned scope. -/
theorem compiles :
    ∃ result, compile driver site (initial site) written = some result ∧
      checkSignature host start written = some result.finalScope := by
  let reached := start.bind .universeType
  have source : (RawType.elaborate host reached declaration).isSome := rfl
  obtain ⟨_, accepted⟩ := Option.isSome_iff_exists.mp source
  have checked := (RawType.elaborate_iff (host := host)).mp accepted
  exact compile_externalIdentity_after_universe conversions kernel applications (fun _ => True.intro)
    site grammar (typeAdmission grammar reached) checked (by decide)

end
end NatCubical.Glue.Sections.SignatureNativeScopedExternalIdentityExample
