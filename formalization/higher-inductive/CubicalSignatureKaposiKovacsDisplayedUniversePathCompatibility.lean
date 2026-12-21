import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath)
open SignatureKaposiKovacsDisplayedVaryingJ (promotedPoint)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (PathInput openedScope openedErase)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource endpointSource proofSource : RawTerm}
  (domain : CheckedCode host over domainSource) (endpoint : CheckedCode host over endpointSource)

namespace SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath

/-- A declared path is admitted exactly at its two convertible native
    endpoints and compatible signed displayed faces. Its full cube
    supplies the returned based substitution. -/
theorem checkInput_eq_some_iff (path : DeclaredPath (host := host) (over := over) proofSource)
    (input : PathInput domain endpoint proofSource) :
    path.checkInput domain endpoint = some input ↔
      ∃ (lower : host.identity.converts path.native.codeIdentity.first domain.code.name)
        (upper : host.identity.converts path.native.codeIdentity.next endpoint.code.name)
        (sameLower : path.face false = promotedPoint domain),
        path.face true = promotedPoint endpoint ∧ input = path.toInput domain endpoint lower upper sameLower := by
  constructor
  · intro accepted
    unfold checkInput at accepted
    split at accepted
    · rename_i lower
      split at accepted
      · rename_i upper
        split at accepted
        · rename_i sameLower
          split at accepted
          · rename_i sameUpper
            exact ⟨lower, upper, sameLower, sameUpper, (Option.some.inj accepted).symm⟩
          · cases accepted
        · cases accepted
      · cases accepted
    · cases accepted
  · rintro ⟨lower, upper, sameLower, sameUpper, rfl⟩
    exact checkInput_replays domain path endpoint lower upper sameLower sameUpper

theorem checkInput_eq_none_iff (path : DeclaredPath (host := host) (over := over) proofSource) :
    path.checkInput domain endpoint = none ↔
      ¬ (host.identity.converts path.native.codeIdentity.first domain.code.name ∧
        host.identity.converts path.native.codeIdentity.next endpoint.code.name ∧
        path.face false = promotedPoint domain ∧ path.face true = promotedPoint endpoint) := by
  constructor
  · intro absent
    rintro ⟨lower, upper, sameLower, sameUpper⟩
    rw [checkInput_replays domain path endpoint lower upper sameLower sameUpper] at absent
    cases absent
  · intro rejects
    cases accepted : path.checkInput domain endpoint with
    | none => rfl
    | some input =>
      obtain ⟨lower, upper, sameLower, sameUpper, _⟩ := (checkInput_eq_some_iff domain endpoint path input).mp accepted
      exact (rejects ⟨lower, upper, sameLower, sameUpper⟩).elim

end SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath

namespace SignatureKaposiKovacsDisplayedCodeMotiveScope

/-- The reflexive spelling is accepted only at the identical checked
    endpoint and the host's native reflexive conversion. -/
structure ReflexivePathMatch (proof : RawTerm) : Prop where
  endpointSourceMatch : endpointSource = domainSource
  endpointMatch : (endpointSourceMatch ▸ endpoint : CheckedCode host over domainSource) = domain
  proofMatch : proof = .codeRefl domainSource
  native : host.identity.converts domain.code.name domain.code.name

def ReflexivePathMatch.input (selected : ReflexivePathMatch domain endpoint proofSource) :
    PathInput domain endpoint proofSource := by
  rcases selected with ⟨sameEndpoint, sameCode, sameProof, converted⟩
  subst endpointSource
  subst proofSource
  change endpoint = domain at sameCode
  subst endpoint
  exact PathInput.reflexive domain converted

theorem read_reflexive_path_eq_some_iff (input : PathInput domain endpoint proofSource) :
    readReflexivePath domain endpoint proofSource = some input ↔
      ∃ selected : ReflexivePathMatch domain endpoint proofSource, input = selected.input := by
  constructor
  · intro accepted
    unfold readReflexivePath at accepted
    split at accepted
    · rename_i sameEndpoint
      split at accepted
      · rename_i sameCode
        split at accepted
        · rename_i sameProof
          split at accepted
          · rename_i converted _
            refine ⟨⟨sameEndpoint, sameCode, sameProof, converted⟩, ?_⟩
            cases sameEndpoint
            cases sameProof
            change endpoint = domain at sameCode
            subst endpoint
            exact (Option.some.inj accepted).symm
          · cases accepted
        · cases accepted
      · cases accepted
    · cases accepted
  · rintro ⟨selected, rfl⟩
    rcases selected with ⟨sameEndpoint, sameCode, sameProof, converted⟩
    subst endpointSource
    subst proofSource
    change endpoint = domain at sameCode
    subst endpoint
    exact read_reflexive_path_replays domain converted

theorem read_reflexive_path_eq_none_iff :
    readReflexivePath domain endpoint proofSource = none ↔ ¬ ReflexivePathMatch domain endpoint proofSource := by
  constructor
  · intro absent selected
    rw [(read_reflexive_path_eq_some_iff domain endpoint selected.input).mpr ⟨selected, rfl⟩] at absent
    cases absent
  · intro rejects
    cases accepted : readReflexivePath domain endpoint proofSource with
    | none => rfl
    | some input =>
      obtain ⟨selected, _⟩ := (read_reflexive_path_eq_some_iff domain endpoint input).mp accepted
      exact (rejects selected).elim

end SignatureKaposiKovacsDisplayedCodeMotiveScope

namespace SignatureKaposiKovacsDisplayedGeneralCodeMotive

open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)

variable {bodySource methodSource : RawTerm}
  (body : CheckedCode host (scope := openedScope domain) (openedErase domain) bodySource)
  (method : Reading host over methodSource)

theorem check_eq_none_iff :
    check domain body method = none ↔
      ¬ ∃ native : BasedRead host scope (binder domain) bodySource methodSource,
        method.displayedCode = methodCode domain body native := by
  constructor
  · intro absent
    rintro ⟨native, displayed⟩
    let ready : Checked domain body method := ⟨native, displayed⟩
    rw [ready.replay] at absent
    cases absent
  · intro rejects
    cases accepted : check domain body method with
    | none => rfl
    | some selected =>
      exact (rejects ⟨selected.native, selected.compatible⟩).elim

variable {domain endpoint body method} in
theorem Checked.readJCall_replays (selected : Checked domain body method)
    (input : PathInput domain endpoint proofSource) (call : selected.JCall endpoint input) :
    selected.readJCall endpoint input = some call := by
  rcases call with ⟨result, accepted⟩
  unfold Checked.readJCall
  rw [Option.attach_eq_some _ ⟨result, accepted⟩]
  rfl

/-- Readback at an arbitrary checked opened body keeps precisely the
    calculation of the checked J kernel at the whole supplied path. -/
theorem read_j_eq_some_iff (input : PathInput domain endpoint proofSource)
    (value : Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource)) :
    readJ domain body method endpoint input = some value ↔
      ∃ (selected : Checked domain body method) (call : selected.JCall endpoint input), value = call.reading := by
  constructor
  · intro found
    obtain ⟨selected, _, accepted⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨call, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨selected, call, rfl⟩
  · rintro ⟨selected, call, rfl⟩
    rw [read_j_replays domain body method endpoint input selected, Checked.readJ]
    rw [selected.readJCall_replays input call]
    rfl

/-- Once a path input is certified, the ordinary kernel succeeds. The
    remaining rejection is precisely the missing opened-motive check. -/
theorem read_j_eq_none_iff (input : PathInput domain endpoint proofSource) :
    readJ domain body method endpoint input = none ↔
      ¬ Nonempty (Checked domain body method) := by
  constructor
  · intro missing
    rintro ⟨selected⟩
    rw [read_j_replays domain body method endpoint input selected] at missing
    have accepts := selected.read_j_accepts endpoint input
    rw [missing] at accepts
    cases accepts
  · intro missing
    unfold readJ
    cases check domain body method with
    | none => rfl
    | some selected => exact (missing ⟨selected⟩).elim

/-- The computation rule returns the entire displayed beta line of the
    same checked arbitrary body and method. -/
theorem read_beta_eq_some_iff
    (value : Reading host over (.codeBeta domainSource bodySource methodSource)) :
    readBeta domain body method = some value ↔
      ∃ selected : Checked domain body method, value = selected.beta := by
  unfold readBeta
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨selected, _, rfl⟩
    exact ⟨selected, rfl⟩
  · rintro ⟨selected, rfl⟩
    exact ⟨selected, selected.replay, rfl⟩

end SignatureKaposiKovacsDisplayedGeneralCodeMotive

namespace SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureKaposiKovacsDisplayedCodeMotiveScope
  (readReflexivePath ReflexivePathMatch read_reflexive_path_eq_some_iff read_reflexive_path_eq_none_iff)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (Checked read_j_eq_some_iff read_beta_eq_some_iff)

variable (readProof : Unit → Option (DeclaredPath (host := host) (over := over) proofSource))

/-- The scoped checker uses the declared cube only after the whole
    checked reflexivity branch has failed. -/
theorem universe_proof_eq_some_iff (input : PathInput domain endpoint proofSource) :
    ((readReflexivePath domain endpoint proofSource).orElse
      fun _ => (readProof ()).bind fun declared => declared.checkInput domain endpoint) = some input ↔
      (∃ selected : ReflexivePathMatch domain endpoint proofSource, input = selected.input) ∨
        (¬ ReflexivePathMatch domain endpoint proofSource ∧
          ∃ declared, readProof () = some declared ∧ declared.checkInput domain endpoint = some input) := by
  cases reflexive : readReflexivePath domain endpoint proofSource with
  | none =>
    have absent := (read_reflexive_path_eq_none_iff domain endpoint).mp reflexive
    simp only [Option.orElse_none, Option.bind_eq_some_iff]
    constructor
    · intro found
      exact .inr ⟨absent, found⟩
    · rintro (⟨selected, _⟩ | ⟨_, found⟩)
      · exact (absent selected).elim
      · exact found
  | some reflexivity =>
    obtain ⟨selected, exactInput⟩ := (read_reflexive_path_eq_some_iff domain endpoint reflexivity).mp reflexive
    simp only [Option.orElse_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact .inl ⟨selected, exactInput⟩
    · rintro (⟨candidate, same⟩ | ⟨absent, _⟩)
      · exact exactInput.trans same.symm
      · exact (absent selected).elim

variable (reader : Reader host over) (readBody : BodyReader host)
  {bodySource methodSource : RawTerm} (method : Reading host over methodSource)

/-- Exact acceptance of the default universe J rule. The checked body
    comes from the actual opened reader and the path is selected in
    reflexivity-first order. -/
theorem universe_elim_eq_some_iff
    (value : Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource)) :
    (universeRules reader readBody).elim domain method endpoint bodySource proofSource readProof = some value ↔
      ∃ (body : CheckedCode host (openedErase domain) bodySource),
        readBody (reader.openCode domain) bodySource = some body ∧
        ∃ (input : PathInput domain endpoint proofSource),
          ((∃ selected : ReflexivePathMatch domain endpoint proofSource, input = selected.input) ∨
            (¬ ReflexivePathMatch domain endpoint proofSource ∧
              ∃ declared, readProof () = some declared ∧ declared.checkInput domain endpoint = some input)) ∧
          ∃ (selected : Checked domain body method) (call : selected.JCall endpoint input), value = call.reading := by
  simp only [universeRules, Option.bind_eq_bind, Option.bind_eq_some_iff, universe_proof_eq_some_iff, read_j_eq_some_iff]

/-- The default universe beta rule reuses the actual opened-motive
    read before executing its whole checked displayed computation. -/
theorem universe_beta_eq_some_iff
    (value : Reading host over (.codeBeta domainSource bodySource methodSource)) :
    (universeRules reader readBody).beta domain method bodySource = some value ↔
      ∃ (body : CheckedCode host (openedErase domain) bodySource),
        readBody (reader.openCode domain) bodySource = some body ∧
        ∃ selected : Checked domain body method, value = selected.beta := by
  simp only [universeRules, Option.bind_eq_bind, Option.bind_eq_some_iff, read_beta_eq_some_iff]

end SignatureKaposiKovacsDisplayedScopedEvaluation

end
end NatCubical.Glue.Sections
