import CubicalSignatureNativeIntrinsicTapeCoverage
import CubicalSignatureNativeWrittenGuardedHead

namespace NatCubical.Glue.Sections.SignatureNativeScopedExternalIdentityCompleteness

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawTapeCompiler (Head readHead compile compile_after_head accepted)
open SignatureNativeRawMemberSlotIdentityCompiler
  (State initial readAtState guardCertificateAt guardCertificate guardCertificateAt_recorded
    certifiedApplications native_external_product_replays readNamedLine readNamedLine_certified)
open SignatureNativeScopedNamedProduct (underExternal terminal lower)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeAutomaticPointQueries (choices native contextual_mixed_product_covered)
open SignatureNativeIntrinsicTapeCoverage (StateReady)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}

/-- Require host admission only at the external projections actually
    selected along the written code spine. -/
def CodeAdmission (host : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) :
    (scope : Scope.{u}) → {written : RawTerm} → ExternalCode written → Prop
  | _, _, .var _ => True
  | scope, _, .product token body =>
    ∀ domain, host.external.type scope.base token = some domain →
      Admits domain.family.projection ∧ CodeAdmission host Admits (scope.underExternal domain) body

/-- A finite list of external binders ending in a written code identity.
    Either endpoint can itself have an arbitrarily long external code spine. -/
inductive ExternalIdentity : RawType → Type where
  | identity {first last : RawTerm} (lower : ExternalCode first) (upper : ExternalCode last) :
      ExternalIdentity (.codeIdentity first last)
  | external {body : RawType} (token : Nat) (inner : ExternalIdentity body) :
      ExternalIdentity (.externalProduct token body)

def TypeAdmission (host : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) :
    (scope : Scope.{u}) → {written : RawType} → ExternalIdentity written → Prop
  | scope, _, .identity lower upper => CodeAdmission host Admits scope lower ∧ CodeAdmission host Admits scope upper
  | scope, _, .external token inner =>
    ∀ domain, host.external.type scope.base token = some domain →
      Admits domain.family.projection ∧ TypeAdmission host Admits (scope.underExternal domain) inner

variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)

theorem ready_underExternal {domain : Fibrant.{u+1,u} scope.base}
    (state : State host site) (ready : StateReady state) (admitted : Admits domain.family.projection) :
    StateReady (underExternal converts external applications state admitted) := by
  constructor
  · exact CodeSlots.Complete.external state.codes ready.complete domain
  · obtain ⟨known, found⟩ := Option.isSome_iff_exists.mp ready.certificates
    change (state.certificates.map (SignatureNativeExternalSlotSupport.supported domain state.codes)).isSome
    exact Option.isSome_of_eq_some (congrArg (Option.map (SignatureNativeExternalSlotSupport.supported domain state.codes)) found)

/-- Replay the original code reader and synthesize its complete
    geometric certificate from the retained slot at the end of each
    actual external code spine. -/
theorem read_externalCode {source : RawTerm} (shape : ExternalCode source) :
    ∀ {scope : Scope.{u}} {site : Site P.paths scope} (state : State host site), StateReady state →
      CodeAdmission host Admits scope shape → ∀ {code : Term scope.total russellUniverse.{u}},
      RawTerm.code host scope source = some code →
      ∃ (read : Read host site source)
        (cert : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)),
        readAtState (choices B host) converts external applications state source = some read ∧
        guardCertificateAt (choices B host) converts external applications state read = some cert := by
  induction shape with
  | var address =>
    intro _ _ state ready _ _ checked
    obtain ⟨read, found⟩ := ready.complete checked
    obtain ⟨cert, atCert⟩ := guardCertificateAt_recorded (choices B host) converts external applications state found
      (Option.isSome_iff_exists.mp ready.certificates).choose_spec
    exact ⟨read, cert, found, atCert⟩
  | @product body token shape recurse =>
    intro current reached state ready localAdmission original checked
    obtain ⟨value, raw, _⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨domain, selected, _, bodyAt, _⟩ := (RawTerm.infinitary_product_iff host current token body value).mp raw
    obtain ⟨admitted, innerAdmission⟩ := localAdmission domain selected
    let inner := underExternal converts external applications state admitted
    obtain ⟨read, cert, codeAt, certAt⟩ :=
      recurse inner (ready_underExternal converts external applications state ready admitted) innerAdmission bodyAt
    have outerRead := native_external_product_replays (choices B host) converts external applications
      state.readTables selected admitted codeAt
    obtain ⟨productCert, productAt⟩ := SignatureNativeScopedGuardCertificates.product_available converts external applications
      (fun {_ _ _ _} found => guardCertificate (choices B host) found)
      (certifiedApplications (choices B host) converts external applications)
      selected read state.guardEvidence admitted certAt
    exact ⟨Read.product selected read, productCert, outerRead, productAt⟩

/-- The actual scoped lowerer accepts every checked external-binder spine
    ending in a code identity of the supported lexical grammar. No native
    terminal read or matching packet is supplied by the caller. -/
theorem lower_externalIdentity {written : RawType} (shape : ExternalIdentity written) :
    ∀ {scope : Scope.{u}} {site : Site P.paths scope} {formed : TypeForm scope.total}
      (recipe : Recipe host scope written formed) (state : State host site), StateReady state →
      TypeAdmission host Admits scope shape →
      (lower (choices B host) converts external applications recipe state).isSome := by
  induction shape with
  | identity low high =>
    intro current reached formed recipe state ready admission
    cases recipe with
    | identity first last =>
      obtain ⟨lowerCode, lowerCert, lowerAt, lowerChecked⟩ :=
        read_externalCode converts external applications low state ready admission.1 first
      obtain ⟨upperCode, upperCert, upperAt, upperChecked⟩ :=
        read_externalCode converts external applications high state ready admission.2 last
      have selected := readNamedLine_certified (choices B host) converts external applications state lowerAt upperAt
        lowerChecked upperChecked
      exact SignatureNativeScopedNamedProduct.lower_terminal_available (choices B host) converts external applications state
        (SignatureNativePrefixCodeIdentitySource.Header.mk _ _ first last) selected
  | external token inner recurse =>
    intro current reached formed recipe state ready admission
    cases recipe with
    | external selected body =>
      obtain ⟨admitted, later⟩ := admission _ selected
      have bodyAt := recurse body (underExternal converts external applications state admitted)
        (ready_underExternal converts external applications state ready admitted) later
      obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp bodyAt
      exact Option.isSome_of_eq_some
        (SignatureNativeScopedNamedProduct.lower_external_replays (choices B host) converts external applications state
          selected body admitted found)

variable (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

/-- The same synthesized certificate feeds the actual decoded
    declaration branch with its original empty guard. -/
theorem read_externalCode_point {source : RawTerm} (shape : ExternalCode source) (state : State host site)
    (ready : StateReady state) (admission : CodeAdmission host Admits scope shape)
    {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope source = some code) :
    (readHead Driver state (.decode source)).isSome := by
  let own := choices B host
  obtain ⟨read, cert, selected, certified⟩ :=
    read_externalCode converts external applications shape state ready admission checked
  let resolve : Read host site source → Option (SignatureNativeRawTapeCompiler.Represented host site source) :=
    fun candidate => (SignatureNativeCodeSlotResolver.representRead own candidate).orElse fun _ =>
      (guardCertificateAt own converts external applications state candidate).bind fun evidence =>
        (own.boundary candidate).map fun boundary => ⟨candidate.tree, candidate.leaves, boundary, evidence.declaration boundary⟩
  have falls : (resolve read).isSome := by
    unfold resolve
    cases SignatureNativeCodeSlotResolver.representRead own read with
    | none =>
      rw [Option.orElse_none, certified]
      rfl
    | some _ => rfl
  have available : ((readAtState own converts external applications state source).bind resolve).isSome := by
    rw [selected, Option.bind_some]
    exact falls
  have head : ((Driver).represented state source).isSome := by
    cases shape <;>
      change (((readAtState own converts external applications state _).bind resolve).orElse _).isSome <;>
      cases attempt : (readAtState own converts external applications state _).bind resolve with
    | none => rw [attempt] at available; cases available
    | some _ => simp only [Option.orElse_some, Option.isSome_some]
  obtain ⟨field, found⟩ := Option.isSome_iff_exists.mp head
  exact Option.isSome_of_eq_some (SignatureNativeWrittenGuardedHead.raw_selects Driver state field found)

/-- Feed the synthesized reads into the original compiler, including
    the selected advanced state for the rest of the tape. -/
theorem read_externalIdentity_head {written : RawType} (shape : ExternalIdentity written) (state : State host site)
    (ready : StateReady state) (admission : TypeAdmission host Admits scope shape) {formed : TypeForm scope.total}
    (checked : RawType.Derives host scope written formed) (outer : 0 < Opening.binderCount written) :
    (readHead Driver state written).isSome :=
  contextual_mixed_product_covered converts external applications identity state outer
    (lower_externalIdentity converts external applications shape (Recipe.ofDerives checked) state ready admission)

theorem compile_externalIdentity_after_universe {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {written : RawType} (shape : ExternalIdentity written)
    (admission : TypeAdmission host Admits ((Scope.empty A).bind .universeType) shape)
    {formed : TypeForm ((Scope.empty A).bind .universeType).total}
    (checked : RawType.Derives host ((Scope.empty A).bind .universeType) written formed)
    (outer : 0 < Opening.binderCount written) :
    ∃ result, compile Driver site (initial site) [.typeUniverse, written, .typeUniverse] = some result ∧
      SignatureKaposiKovacsSyntax.checkSignature host (Scope.empty A) [.typeUniverse, written, .typeUniverse] =
        some result.finalScope := by
  let first : Head host site .typeUniverse := .universe
  let state := (Driver).advance (initial site) first
  have ready : StateReady state :=
    StateReady.advance converts external applications identity (initial site) (StateReady.initial site) (head := first) rfl
  obtain ⟨next, found⟩ := Option.isSome_iff_exists.mp
    (read_externalIdentity_head converts external applications identity shape state ready admission checked outer)
  have success : (compile Driver site (initial site) [.typeUniverse, written, .typeUniverse]).isSome := by
    rw [compile_after_head Driver (initial site) (head := first) rfl [_, _], compile_after_head Driver state found [_]]
    rfl
  obtain ⟨result, picked⟩ := Option.isSome_iff_exists.mp success
  exact ⟨result, picked, accepted Driver result⟩

end
end NatCubical.Glue.Sections.SignatureNativeScopedExternalIdentityCompleteness
