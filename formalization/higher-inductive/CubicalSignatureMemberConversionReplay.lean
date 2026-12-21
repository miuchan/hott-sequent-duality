import CubicalSignaturePositiveApplicationRecheck

namespace NatCubical.Glue.Sections.SignatureMemberConversionReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)

universe u

variable {Γ Δ : Context.{u}}

/-- The target host admits the old successful conversion at the
two actual transported names. -/
def ConversionReplay (source target : Host.{u}) : Prop :=
  ∀ {Γ Δ : Context.{u}} (change : Map Δ Γ) {first expected : Map Γ russellUniverse.{u}}
    {next nextExpected : Map Δ russellUniverse.{u}},
    next = change.thenMap first → nextExpected = change.thenMap expected →
    source.converts first expected → target.converts next nextExpected

theorem ConversionReplay.of_reflexive {source target : Host.{u}}
    (reflexive : ∀ (Γ : Context.{u}) (code : Map Γ russellUniverse.{u}), target.converts code code) :
    ConversionReplay source target := by
  intro Γ Δ change first expected next nextExpected moved movedExpected admitted
  have same := moved.trans ((congrArg change.thenMap (source.sound admitted)).trans movedExpected.symm)
  exact same ▸ reflexive Δ next

/-- Recheck a successful native member conversion at the two renamed
code maps. The selected conversion keeps the full observed member. -/
theorem member_replays (source target : Host.{u}) (converts : ConversionReplay source target) (change : Map Δ Γ)
    {oldCode oldExpected : Map Γ russellUniverse.{u}} {newCode newExpected : Map Δ russellUniverse.{u}}
    {before : MemberAt oldCode} {after : MemberAt newCode} {converted : MemberAt oldExpected}
    (members : MemberChart change before after) (expected : newExpected = change.thenMap oldExpected)
    (oldRead : source.member before = some converted) :
    ∃ next : MemberAt newExpected, target.member after = some next ∧ MemberChart change converted next := by
  obtain ⟨admitted, _⟩ := (source.member_eq_some before converted).mp oldRead
  have replay := converts change members.code_exact expected admitted
  obtain ⟨next, checked⟩ := (target.member_exists after).mpr replay
  exact ⟨next, checked, expected, (observed_conversion target checked).trans
    (members.observed.trans (congrArg change.thenMap (observed_conversion source oldRead).symm))⟩

end NatCubical.Glue.Sections.SignatureMemberConversionReplay
