import CubicalSignatureKaposiKovacsDeclarativeFormations
import CubicalSignatureKaposiKovacsDeclarativeInfinitaryCuts

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsCodeShapes

open SignatureIdentityCompiler (Binder Context)
open SignatureSurface (MemberAt Synthesized Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeFormations (checkedJ_inputs_exact memberRefl_exact codeRefl_exact)
open SignatureKaposiKovacsDeclarativeIdentityRules (MemberCase CodeCase)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (infinitaryApply_exact)

universe u

/-- The outer syntactic form of a successful ordinary universe-code read. -/
inductive Shape : RawTerm → Prop where
  | variable (index : Nat) : Shape (.variable index)
  | positiveApply (function argument : RawTerm) : Shape (.positiveApply function argument)
  | externalApply (function : RawTerm) (token : Nat) : Shape (.externalApply function token)
  | memberIdentity (domain first last : RawTerm) : Shape (.memberIdentity domain first last)
  | infinitaryProduct (token : Nat) (body : RawTerm) : Shape (.infinitaryProduct token body)

private theorem checkedJ_no_code {Γ : Context.{u}} {host : Host.{u}} {start output : Synthesized Γ}
    {motive : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u})}
    {method endpoint proof : Option (Synthesized Γ)} (found : host.checkedJ start motive method endpoint proof = some output) :
    Host.asCode (.core output) = none := by
  cases start with
  | code start =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, run⟩ :=
      (checkedJ_inputs_exact host (binder := .codes start.name) rfl motive method endpoint proof).mp found
    cases CodeCase.exact.mpr run
    rfl
  | member code start =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, run⟩ :=
      (checkedJ_inputs_exact host (binder := .members code start.term.name start.atParameter) rfl motive method endpoint proof).mp found
    cases MemberCase.exact.mpr run
    rfl
  | codePath _ _ => cases found

private theorem checkedBeta_no_code {Γ : Context.{u}} {host : Host.{u}} {start output : Synthesized Γ}
    {motive : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u})}
    {method : Option (Synthesized Γ)} (found : host.checkedBeta start motive method = some output) :
    Host.asCode (.core output) = none := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := (host.checkedBeta_iff start motive method output).mp found
  rfl

/-- All three accepted small external-application cuts yield a decoded
member, including the historical and recovered computed heads. -/
theorem infinitaryApply_member {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {token : Nat}
    {value : Value scope.total} (found : RawTerm.elaborate host scope (.infinitaryApply source token) = some value) :
    ∃ (type : Map scope.total russellUniverse.{u}) (member : MemberAt type), value.eraseCore = some (.member type member) := by
  obtain ⟨_, _, cut⟩ := (infinitaryApply_exact host scope source token value).mp found
  cases cut with
  | current checked => cases checked; exact ⟨_, _, rfl⟩
  | bound _ checked => cases checked; exact ⟨_, _, rfl⟩
  | computed _ _ _ checked => cases checked; exact ⟨_, _, rfl⟩

/-- Successful code elaboration has one of the five ordinary outer
forms. This theorem concerns the lexical checker. -/
theorem of_checked {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (found : RawTerm.code host scope source = some code) : Shape source := by
  obtain ⟨value, elaborated, reads⟩ := Option.bind_eq_some_iff.mp found
  cases source with
  | «variable» slot => exact .variable slot
  | positiveApply function argument => exact .positiveApply function argument
  | externalApply function token => exact .externalApply function token
  | memberIdentity domain first last => exact .memberIdentity domain first last
  | infinitaryProduct token body => exact .infinitaryProduct token body
  | memberRefl domain point =>
    obtain ⟨_, _, _, _, rfl⟩ := (memberRefl_exact host scope).mp elaborated
    cases reads
  | codeRefl point =>
    obtain ⟨_, _, rfl⟩ := (codeRefl_exact host scope).mp elaborated
    cases reads
  | memberJ domain point motive method endpoint proof =>
    rw [RawTerm.elaborate] at elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, run, rfl⟩ := Option.map_eq_some_iff.mp elaborated
    rw [checkedJ_no_code run] at reads
    cases reads
  | codeJ point motive method endpoint proof =>
    rw [RawTerm.elaborate] at elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, run, rfl⟩ := Option.map_eq_some_iff.mp elaborated
    rw [checkedJ_no_code run] at reads
    cases reads
  | memberBeta domain point motive method =>
    rw [RawTerm.elaborate] at elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, run, rfl⟩ := Option.map_eq_some_iff.mp elaborated
    rw [checkedBeta_no_code run] at reads
    cases reads
  | codeBeta point motive method =>
    rw [RawTerm.elaborate] at elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, run, rfl⟩ := Option.map_eq_some_iff.mp elaborated
    rw [checkedBeta_no_code run] at reads
    cases reads
  | infinitaryApply function token =>
    obtain ⟨_, _, member⟩ := infinitaryApply_member elaborated
    have asMember : Host.asCode value = none := by
      rw [Host.asCode, member]
      rfl
    rw [asMember] at reads
    cases reads

end NatCubical.Glue.Sections.SignatureKaposiKovacsCodeShapes
