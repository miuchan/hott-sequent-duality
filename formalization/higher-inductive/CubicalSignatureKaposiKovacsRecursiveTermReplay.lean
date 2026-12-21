import CubicalSignatureKaposiKovacsRecursiveBasedReplay
import CubicalSignatureKaposiKovacsPositiveApplicationReplay
import CubicalSignatureKaposiKovacsNativeExternalReplay
import CubicalSignatureKaposiKovacsNativeHistoricalSmallReplay
import CubicalSignatureKaposiKovacsNativeLargeChartReplay
import CubicalSignatureKaposiKovacsSmallHeadCoherence
import CubicalSignatureKaposiKovacsRecursiveSignatureReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveTermReplay

open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureFormedValueReplay (ValueChart)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay MotiveReplay)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsNativeExternalReplay (infinitaryProduct_recheck)
open SignatureKaposiKovacsNativeLargeChartReplay (DomainsReplay largeApply_rechecks)
open SignatureKaposiKovacsNativeSmallReplay (CurrentHeads)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (OriginHeads ComputedHeads FallbackPriority smallCut_rechecks)
open SignatureKaposiKovacsSmallHeadCoherence (ShadowCoherence smallCut_rechecks_coherent)
open SignatureKaposiKovacsPositiveApplicationReplay (positiveApply_rechecks)
open SignatureKaposiKovacsMemberIdentityReplay (memberIdentity_core_rechecks memberRefl_rechecks codeRefl_rechecks)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)

universe u

noncomputable section

private abbrev smallCut {scope : Scope.{u}} (host : Host.{u}) (function : RawTerm)
    (selected : Value scope.total) (token : Nat) : Option (Value scope.total) :=
  (host.smallApplyWithOrigin scope selected token).orElse fun _ => host.smallApplyComputed scope selected token fun _ =>
    RawTerm.readComputedProduct host scope function

abbrev LargeReadLaw (source target : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) :=
  ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
    ∀ {before : Value old.total} {after : Value next.total} {token},
      ValueChart move.rename.change before after →
      ReadAgrees (ValueChart move.rename.change) (source.largeApply old before token) (target.largeApply next after token)

/-- The additional compatibility needed at external applications.
    Large application uses the selected external domain comparison.
    Small application can inspect a written function's product provenance,
    so its exact cut retains the function syntax as well as the value chart. -/
structure ApplicationReads (source target : Host.{u})
    (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) : Prop where
  large : LargeReadLaw source target Admits
  small : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
    ∀ {function : RawTerm} {before : Value old.total} {after : Value next.total} {token},
      RawTerm.elaborate source old function = some before →
      RawTerm.elaborate target next (term move.rename.index function) = some after →
      ValueChart move.rename.change before after →
      ReadAgrees (ValueChart move.rename.change) (smallCut source function before token)
        (smallCut target (term move.rename.index function) after token)

section NativeReads

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}

/-- Generate the small-application replay from its actual head tables,
    product provenance and fallback priority. No target result is supplied. -/
theorem ApplicationReads.ofNative (external : Kernel source target Admits)
    (domains : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → DomainsReplay source move)
    (current : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → CurrentHeads source target move)
    (origin : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → OriginHeads source target move)
    (computed : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → ∀ sourceTerm,
      ComputedHeads source target move sourceTerm (term move.rename.index sourceTerm))
    (priority : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → ∀ sourceTerm token,
      FallbackPriority source target move sourceTerm token) : ApplicationReads source target Admits := {
  large := by
    intro old next move admitted before after token chart
    exact largeApply_rechecks move external admitted (domains move admitted) chart token
  small := by
    intro old next move admitted sourceTerm before after token _ _ chart
    exact smallCut_rechecks external move admitted (current move admitted) (origin move admitted)
      (computed move admitted sourceTerm) (priority move admitted sourceTerm token) chart }

/-- The recursive checker can also use compatible target head tables.
    A newly successful current cut then follows native priority and still
    compares to the whole selected source result. -/
theorem ApplicationReads.ofCoherentNative (external : Kernel source target Admits)
    (domains : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → DomainsReplay source move)
    (current : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → CurrentHeads source target move)
    (origin : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → OriginHeads source target move)
    (computed : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → ∀ sourceTerm,
      ComputedHeads source target move sourceTerm (term move.rename.index sourceTerm))
    (coherent : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base → ∀ sourceTerm token,
      ∀ {after : Value next.total}, RawTerm.elaborate target next (term move.rename.index sourceTerm) = some after →
        ShadowCoherence target next (term move.rename.index sourceTerm) after token) :
    ApplicationReads source target Admits := {
  large := by
    intro old next move admitted before after token chart
    exact largeApply_rechecks move external admitted (domains move admitted) chart token
  small := by
    intro old next move admitted sourceTerm before after token _ checked chart
    exact smallCut_rechecks_coherent external move admitted (current move admitted) (origin move admitted)
      (computed move admitted sourceTerm) (coherent move admitted sourceTerm token checked) chart }

end NativeReads

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay source.identity target.identity) (external : Kernel source target Admits)
  (applications : ApplicationReads source target Admits)

include converts external applications in
/-- Recheck the entire written expression by structural induction. The
    checker itself selects the motive binders and external product domains.
    The induction keeps unreduced historical values as well as core reads. -/
theorem rechecks (written : RawTerm) : ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
    ValueReplay source target move written (term move.rename.index written) := by
  induction written with
  | «variable» index =>
    intro old next move _ value accepted
    exact move.rename.variableRead source target accepted
  | positiveApply fn arg checkedFn checkedArg =>
    intro old next move admitted
    exact positiveApply_rechecks source target move.rename.change converts (checkedFn move admitted) (checkedArg move admitted)
  | memberIdentity code first last checkedCode checkedFirst checkedLast =>
    intro old next move admitted original accepted
    obtain ⟨domain, atDomain, left, right, atLeft, atRight, rfl⟩ :=
      (RawTerm.member_identity_iff source old code first last original).mp accepted
    have oldCode : RawTerm.code source old (.memberIdentity code first last) =
        some (.named (SignatureSurface.Binding.memberMeaning left right).code) :=
      code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩)
    obtain ⟨selected, codeAt, names⟩ :=
      SignatureKaposiKovacsMemberIdentityReplay.memberIdentity_code_rechecks source target move.rename.change converts
        (checkedCode move admitted).code (checkedFirst move admitted).core (checkedLast move admitted).core _ oldCode
    obtain ⟨value, found, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp codeAt)
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (RawTerm.member_identity_iff target next _ _ _ value).mp found
    cases Option.some.inj erased
    exact ⟨_, found, .core (.code names)⟩
  | memberRefl code point checkedCode checkedPoint =>
    intro old next move admitted value accepted
    exact memberRefl_rechecks source target move.rename.change converts
      (checkedCode move admitted).code (checkedPoint move admitted).core accepted
  | memberJ code point motive method endpoint proof checkedCode checkedPoint checkedMotive checkedMethod checkedEnd checkedProof =>
    intro old next move admitted
    exact SignatureKaposiKovacsRecursiveBasedReplay.memberJ source target move converts
      (checkedCode move admitted) (checkedPoint move admitted)
      (MotiveReplay.ofValues source target move fun binder => checkedMotive (move.underMotive binder) admitted)
      (checkedMethod move admitted) (checkedEnd move admitted) (checkedProof move admitted)
  | memberBeta code point motive method checkedCode checkedPoint checkedMotive checkedMethod =>
    intro old next move admitted
    exact SignatureKaposiKovacsRecursiveBasedReplay.memberBeta source target move converts
      (checkedCode move admitted) (checkedPoint move admitted)
      (MotiveReplay.ofValues source target move fun binder => checkedMotive (move.underMotive binder) admitted)
      (checkedMethod move admitted)
  | codeRefl point checkedPoint =>
    intro old next move admitted
    exact codeRefl_rechecks source target move.rename.change (checkedPoint move admitted).code
  | codeJ point motive method endpoint proof checkedPoint checkedMotive checkedMethod checkedEnd checkedProof =>
    intro old next move admitted
    exact SignatureKaposiKovacsRecursiveBasedReplay.codeJ source target move converts (checkedPoint move admitted)
      (MotiveReplay.ofValues source target move fun binder => checkedMotive (move.underMotive binder) admitted)
      (checkedMethod move admitted) (checkedEnd move admitted) (checkedProof move admitted)
  | codeBeta point motive method checkedPoint checkedMotive checkedMethod =>
    intro old next move admitted
    exact SignatureKaposiKovacsRecursiveBasedReplay.codeBeta source target move converts (checkedPoint move admitted)
      (MotiveReplay.ofValues source target move fun binder => checkedMotive (move.underMotive binder) admitted)
      (checkedMethod move admitted)
  | externalApply function token checkedFunction =>
    intro old next move admitted value accepted
    change ∃ moved, RawTerm.elaborate target next (.externalApply (term move.rename.index function) token) = some moved ∧ _
    rw [RawTerm.elaborate] at accepted ⊢
    obtain ⟨before, beforeAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨after, afterAt, chart⟩ := checkedFunction move admitted before beforeAt
    obtain ⟨result, checked, observed⟩ := applications.large move admitted chart value cut
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨after, afterAt, checked⟩, observed⟩
  | infinitaryProduct token body checkedBody =>
    intro old next move admitted
    exact infinitaryProduct_recheck external move admitted fun domainAt =>
      checkedBody (move.underExternal _) (external.underExternal admitted domainAt)
  | infinitaryApply function token checkedFunction =>
    intro old next move admitted value accepted
    change ∃ moved, RawTerm.elaborate target next (.infinitaryApply (term move.rename.index function) token) = some moved ∧ _
    rw [RawTerm.elaborate] at accepted ⊢
    obtain ⟨before, beforeAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨after, afterAt, chart⟩ := checkedFunction move admitted before beforeAt
    obtain ⟨result, checked, observed⟩ := applications.small move admitted beforeAt afterAt chart value cut
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨after, afterAt, checked⟩, observed⟩

include converts external applications in
theorem code_rechecks : SignatureKaposiKovacsRecursiveSignatureReplay.CodeReplay source target Admits := by
  intro old next move admitted written left accepted
  exact (rechecks converts external applications written move admitted).code left accepted

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveTermReplay
