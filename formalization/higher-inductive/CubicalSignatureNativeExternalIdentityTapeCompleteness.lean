import CubicalSignatureNativeScopedExternalIdentityCompleteness

namespace NatCubical.Glue.Sections.SignatureNativeExternalIdentityTapeCompleteness

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm RawType SignatureDerives)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (accepted compile compile_after_head readHead)
open SignatureNativeRawMemberSlotIdentityCompiler (State initial named_code_identity_head readNamedLine_certified)
open SignatureNativeAutomaticPointQueries (choices native)
open SignatureNativeIntrinsicTapeCoverage (HeadGeometry StateReady readHead_geometry)
open SignatureNativeScopedExternalIdentityCompleteness
  (CodeAdmission TypeAdmission ExternalIdentity read_externalCode read_externalCode_point read_externalIdentity_head)
open SignatureSurface (Term)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}

/-- A written declaration covered by the retained external-spine reader.
Admission is tested at the original lexical scope and concerns only
the selected external projections inside that declaration. -/
inductive HeadAdmission (host : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop)
    (scope : Scope.{u}) : RawType → Prop where
  | universe : HeadAdmission host Admits scope .typeUniverse
  | decoded {source : RawTerm} (shape : ExternalCode source) (admitted : CodeAdmission host Admits scope shape) :
      HeadAdmission host Admits scope (.decode source)
  | identity {written : RawType} (shape : ExternalIdentity written) (admitted : TypeAdmission host Admits scope shape) :
      HeadAdmission host Admits scope written

/-- A finite original signature derivation with the external projection
admission for each of its declarations. The checker determines every
reached scope, and no reached compiler state is part of this evidence. -/
inductive AdmittedSignature (host : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) :
    Scope.{u} → RawSignature → Scope.{u} → Prop where
  | empty (scope : Scope.{u}) : AdmittedSignature host (@Admits) scope [] scope
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature} {finish : Scope.{u}}
      {formation : TypeForm scope.total} (checked : RawType.Derives host scope written formation)
      (admitted : HeadAdmission host Admits scope written)
      (later : AdmittedSignature host (@Admits) (scope.bind formation) rest finish) :
      AdmittedSignature host (@Admits) scope (written :: rest) finish

theorem AdmittedSignature.derives {written : RawSignature} {finish : Scope.{u}}
    (checked : AdmittedSignature host Admits scope written finish) : SignatureDerives host scope written finish := by
  induction checked with
  | empty scope => exact .empty scope
  | extend checked _ _ later => exact .extend checked later

variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
variable (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

private theorem read_identity {first last : RawTerm} (lower : ExternalCode first) (upper : ExternalCode last)
    (state : State host site) (ready : StateReady state)
    (admitsLower : CodeAdmission host Admits scope lower) (admitsUpper : CodeAdmission host Admits scope upper)
    {a b : Term scope.total (russellUniverse.{u})} (firstChecked : RawTerm.code host scope first = some a)
    (lastChecked : RawTerm.code host scope last = some b) :
    (readHead Driver state (.codeIdentity first last)).isSome := by
  by_cases simple : ∃ i j, first = .variable i ∧ last = .variable j
  · obtain ⟨i, j, rfl, rfl⟩ := simple
    exact readHead_geometry converts external applications identity state ready (HeadGeometry.retainedLine firstChecked lastChecked)
  · obtain ⟨firstRead, firstCert, selectedFirst, certifiedFirst⟩ :=
      read_externalCode converts external applications lower state ready admitsLower firstChecked
    obtain ⟨lastRead, lastCert, selectedLast, certifiedLast⟩ :=
      read_externalCode converts external applications upper state ready admitsUpper lastChecked
    have reads := readNamedLine_certified (choices B host) converts external applications state selectedFirst selectedLast
      certifiedFirst certifiedLast
    cases ordinary : (Driver).codeLine state first last with
    | some found =>
      have legacy : (SignatureNativeRawMemberSlotIdentityCompiler.resolver (choices B host) converts external applications identity).codeLine
          state first last = some found := ordinary
      simp only [readHead, legacy, Option.isSome_some]
    | none =>
      exact Option.isSome_of_eq_some
        (SignatureNativeAutomaticPointQueries.keeps_code_identity converts external applications identity state
          (named_code_identity_head (choices B host) converts external applications identity state
            (fun i j equal => simple ⟨i, j, equal⟩) ordinary reads))

/-- The actual reader covers terminal code identities as well as the
positive-length external spines that reach those identities. -/
theorem readHead_admitted (state : State host site) (ready : StateReady state)
    {written : RawType} {formation : TypeForm scope.total} (checked : RawType.Derives host scope written formation)
    (admitted : HeadAdmission host Admits scope written) : (readHead Driver state written).isSome := by
  cases admitted with
  | «universe» => rfl
  | decoded shape admitted =>
    cases checked with
    | decode exactRead => exact read_externalCode_point converts external applications identity shape state ready admitted exactRead
  | identity shape admitted =>
    cases shape with
    | identity lower upper =>
      cases checked with
      | codeIdentity first last => exact read_identity converts external applications identity lower upper state ready admitted.1 admitted.2 first last
    | external token inner =>
      exact read_externalIdentity_head converts external applications identity (.external token inner) state ready admitted checked
        (Nat.succ_pos _)

/-- The original unannotated compiler accepts arbitrary finite
interleavings of these declarations. Each recursive call uses the
selected head's actual new prefix and yields the exact checked scope. -/
theorem compile_admitted (state : State host site) (ready : StateReady state)
    {written : RawSignature} {finish : Scope.{u}} (checked : AdmittedSignature host Admits scope written finish) :
    ∃ result, compile Driver site state written = some result ∧ result.finalScope = finish ∧ StateReady result.state := by
  induction written generalizing P scope finish with
  | nil =>
    cases checked
    exact ⟨_, rfl, rfl, ready⟩
  | cons written rest recurse =>
    cases checked with
    | extend formed admitted later =>
      obtain ⟨head, read⟩ := Option.isSome_iff_exists.mp
        (readHead_admitted converts external applications identity state ready formed admitted)
      have equal := Option.some.inj (((RawType.elaborate_iff host).mpr formed).symm.trans
        ((RawType.elaborate_iff host).mpr head.checks))
      have laterAtHead : AdmittedSignature host Admits (scope.bind head.formation) rest finish :=
        equal ▸ later
      have nextReady := StateReady.advance converts external applications identity state ready read
      obtain ⟨outcome, compiled, scopeRead, stillReady⟩ := recurse _ nextReady laterAtHead
      rw [compile_after_head Driver state read rest, compiled]
      exact ⟨_, rfl, scopeRead, stillReady⟩

theorem compile_admitted_empty {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {written : RawSignature} {finish : Scope.{u}} (checked : AdmittedSignature host Admits (Scope.empty A) written finish) :
    ∃ result, compile Driver site (initial site) written = some result ∧ result.finalScope = finish ∧ StateReady result.state :=
  compile_admitted converts external applications identity (initial site) (StateReady.initial site) checked

end
end NatCubical.Glue.Sections.SignatureNativeExternalIdentityTapeCompleteness
