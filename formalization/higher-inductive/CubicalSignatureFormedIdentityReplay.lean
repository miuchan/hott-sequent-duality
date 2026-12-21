import CubicalSignatureFormedValueReplay
import CubicalSignatureLexicalReflexivityRecheck
import CubicalSignatureMemberConversionReplay

namespace NatCubical.Glue.Sections.SignatureFormedIdentityReplay

open SignatureIdentityCompiler (Context MemberIdentity CodeIdentity)
open SignatureSurface
open SignatureLexicalChartReindex (MemberChart)
open SignatureFormedValueReplay (CoreChart)
open SignatureLexicalRecheckAssembly (ReadAgrees identityCode)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity codeReflexivity reflectsMember reflectsCode
  member_code_along member_coordinates_along code_line_along)
open SignatureMemberConversionReplay (ConversionReplay member_replays)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} {change : Map Δ Γ}

/-- The strict identity family of two actual selected endpoints pulls
back with its displayed paths and chosen small Kan structure. -/
theorem memberMeaning_along {oldCode : Map Γ russellUniverse.{u}} {newCode : Map Δ russellUniverse.{u}}
    {first last : MemberAt oldCode} {newFirst newLast : MemberAt newCode}
    (lower : MemberChart change first newFirst) (upper : MemberChart change last newLast) :
    (Binding.memberMeaning first last).substitute change = Binding.memberMeaning newFirst newLast := by
  let old := Binding.memberMeaning first last
  exact MemberIdentity.eq_of_endpoints lower.code_exact.symm
    ((old.substitute_endpoint change false).trans lower.observed.symm)
    ((old.substitute_endpoint change true).trans upper.observed.symm)

theorem memberMeaning_code_along {oldCode : Map Γ russellUniverse.{u}} {newCode : Map Δ russellUniverse.{u}}
    {first last : MemberAt oldCode} {newFirst newLast : MemberAt newCode}
    (lower : MemberChart change first newFirst) (upper : MemberChart change last newLast) :
    (Binding.memberMeaning newFirst newLast).code = change.thenMap (Binding.memberMeaning first last).code :=
  (congrArg MemberIdentity.code (memberMeaning_along lower upper)).symm.trans
    ((Binding.memberMeaning first last).substitute_code change)

/-- Formation uses the converted endpoint that the target host
actually returned. The resulting named small identity is strict. -/
theorem memberIdentity_replay (source target : Host.{u}) (converts : ConversionReplay source target)
    {first last : Synthesized Γ} {newFirst newLast : Synthesized Δ}
    (lower : CoreChart change first newFirst) (upper : CoreChart change last newLast) :
    ReadAgrees (CoreChart change) (identityCode source first last) (identityCode target newFirst newLast) := by
  intro result found
  cases lower with
  | code _ | line _ => cases found
  | @member oldCode newCode first newFirst lower =>
    cases upper with
    | code _ | line _ => cases found
    | @member oldLast newLast last newLast upper =>
      obtain ⟨code, oldRead, rfl⟩ := Option.map_eq_some_iff.mp found
      change ((source.member (expected := oldCode) last).bind fun endpoint =>
        some (Term.named (Binding.memberMeaning first endpoint).code)) = some code at oldRead
      obtain ⟨endpoint, checked, exactCode⟩ := Option.bind_eq_some_iff.mp oldRead
      cases Option.some.inj exactCode
      obtain ⟨newEndpoint, newChecked, compared⟩ := member_replays source target converts change upper lower.code_exact checked
      refine ⟨.code (Term.named (Binding.memberMeaning newFirst newEndpoint).code), ?_,
        .code (memberMeaning_code_along lower compared)⟩
      apply Option.map_eq_some_iff.mpr
      refine ⟨_, ?_, rfl⟩
      change ((target.member (expected := newCode) newLast).bind fun endpoint =>
        some (Term.named (Binding.memberMeaning newFirst endpoint).code)) = _
      rw [newChecked]
      rfl

/-- The actual native reflexivity rule retains the entire degenerate
cube in the small identity or in the large universe path. -/
theorem reflexivity_replay {first : Synthesized Γ} {next : Synthesized Δ}
    (related : CoreChart change first next) :
    ReadAgrees (CoreChart change) (Binding.reflectReflexivity first) (Binding.reflectReflexivity next) := by
  intro result found
  cases related with
  | @code first next named =>
    rw [reflectsCode] at found
    cases Option.some.inj found
    exact ⟨.codePath (CodeIdentity.reflexive next.name) (codeReflexivity next), reflectsCode next,
      .line (code_line_along change first next named)⟩
  | @member oldCode newCode first next chart =>
    rw [reflectsMember] at found
    cases Option.some.inj found
    exact ⟨.member (memberIdentity newCode next).code (memberReflexivity newCode next), reflectsMember newCode next,
      .member ⟨member_code_along change first next chart.code_exact chart.observed,
        member_coordinates_along change first next chart.code_exact chart.observed⟩⟩
  | line _ => cases found

end

end NatCubical.Glue.Sections.SignatureFormedIdentityReplay
