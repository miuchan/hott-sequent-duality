import CubicalSignatureNativePrefixCheckedBoundaryCech
import CubicalSignatureKaposiKovacsScopedVariableReplay
import CubicalSignatureFormedIdentityReplay

namespace NatCubical.Glue.Sections.SignatureNativeCornerPrimitiveReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart eraseCore_weaken_member)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap scope_variable)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureMemberConversionReplay (ConversionReplay member_replays)

universe u

noncomputable section

variable {host : Host.{u}} {old next : Scope.{u}} (change : Map next.total old.total)

abbrev Reflexive (host : Host.{u}) := ∀ {Γ : Context.{u}} (code : Map Γ russellUniverse.{u}), host.identity.converts code code

/-- Compare the exact decoded member reads of one original source at
    two reached lexical scopes. The complete observations are retained. -/
structure Members (host : Host.{u}) (change : Map next.total old.total) (written : RawTerm) where
  oldCode : Map old.total russellUniverse.{u}
  nextCode : Map next.total russellUniverse.{u}
  first : MemberAt oldCode
  second : MemberAt nextCode
  read : (RawTerm.elaborate host old written).bind Value.eraseCore = some (.member oldCode first)
  reread : (RawTerm.elaborate host next written).bind Value.eraseCore = some (.member nextCode second)
  chart : MemberChart change first second

/-- A read of a universe code records the literal name, not an equivalence. -/
structure Codes (host : Host.{u}) (change : Map next.total old.total) (written : RawTerm) where
  first : Term old.total russellUniverse.{u}
  second : Term next.total russellUniverse.{u}
  read : RawTerm.code host old written = some first
  reread : RawTerm.code host next written = some second
  chart : second.name = change.thenMap first.name

section Locals

variable (host) (old) (face : CofibrantParameterFace Cofibrations.original old.base)

/-- Reopen a code from the original variable without changing its index. -/
def codeVariable (slot : Nat) {code : Term old.total russellUniverse.{u}}
    (read : RawTerm.code host old (.variable slot) = some code) : Codes (old := old) (next := restrictScope old face) host (lexicalMap old face) (.variable slot) := by
  have existence : ∃ shifted : Term (restrictScope old face).total russellUniverse.{u},
      RawTerm.code host (restrictScope old face) (.variable slot) = some shifted ∧ shifted.name = (lexicalMap old face).thenMap code.name := by
    obtain ⟨value, found, actual⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp read)
    obtain ⟨shifted, atCode, chart⟩ := Value.eraseCore_weaken_code (lexicalMap old face) actual
    have nextValue := (scope_variable old face host slot).trans (by rw [found]; rfl)
    exact ⟨shifted, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, nextValue, atCode⟩), chart⟩
  exact ⟨code, Classical.choose existence, (by exact read), (Classical.choose_spec existence).1, (Classical.choose_spec existence).2⟩

/-- The exact selected member at the original variable also rechecks
    at the same slot, over the full pulled lexical argument. -/
def memberVariable (slot : Nat) {type : Map old.total russellUniverse.{u}} {member : MemberAt type}
    (read : (RawTerm.elaborate host old (.variable slot)).bind Value.eraseCore = some (.member type member)) :
    Members (old := old) (next := restrictScope old face) host (lexicalMap old face) (.variable slot) := by
  have existence : ∃ (shifted : Map (restrictScope old face).total russellUniverse.{u}) (value : MemberAt shifted),
      (RawTerm.elaborate host (restrictScope old face) (.variable slot)).bind Value.eraseCore = some (.member shifted value) ∧
        MemberChart (lexicalMap old face) member value := by
    obtain ⟨value, found, actual⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨shifted, after, atMember, chart⟩ := eraseCore_weaken_member (lexicalMap old face) actual
    have nextValue := (scope_variable old face host slot).trans (by rw [found]; rfl)
    exact ⟨shifted, after, Option.bind_eq_some_iff.mpr ⟨_, nextValue, atMember⟩, chart⟩
  let shifted := Classical.choose existence
  let value := Classical.choose (Classical.choose_spec existence)
  let exactRead := Classical.choose_spec (Classical.choose_spec existence)
  exact ⟨type, shifted, member, value, read, exactRead.1, exactRead.2⟩

end Locals

variable {written : RawTerm} (compared : Members host change written)
  (converts : ConversionReplay host.identity host.identity)

include compared converts in
/-- Recheck a reached host conversion at the actual transported code.
    Both independently checked applications still supply their real values. -/
theorem convert {oldType : Term old.total russellUniverse.{u}} {nextType : Term next.total russellUniverse.{u}}
    (type : nextType.name = change.thenMap oldType.name) {accepted : MemberAt oldType.name}
    (found : (RawTerm.elaborate host old written).bind (host.atMember oldType) = some accepted) :
    ∃ nextMember : MemberAt nextType.name,
      (RawTerm.elaborate host next written).bind (host.atMember nextType) = some nextMember ∧
        MemberChart change accepted nextMember := by
  obtain ⟨first, firstRead, selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨oldValue, oldRead, exactSome⟩ := Option.bind_eq_some_iff.mp compared.read
  cases Option.some.inj (oldRead.symm.trans firstRead)
  unfold Host.atMember at selected
  rw [exactSome] at selected
  obtain ⟨shifted, shiftedRead, chart⟩ := member_replays host.identity host.identity converts change compared.chart type selected
  obtain ⟨nextValue, nextAt, erased⟩ := Option.bind_eq_some_iff.mp compared.reread
  refine ⟨shifted, Option.bind_eq_some_iff.mpr ⟨nextValue, nextAt, ?_⟩, chart⟩
  unfold Host.atMember
  rw [erased]
  exact shiftedRead

include converts in
/-- Recheck the actual raw small identity at the same child addresses.
    The rechecked code's literal name is fixed by the transported endpoints. -/
theorem identity_replay {code first last : RawTerm} (domain : Codes host change code)
    (left : Members host change first) (right : Members host change last)
    {before : Term old.total russellUniverse.{u}}
    (beforeRead : RawTerm.code host old (.memberIdentity code first last) = some before) :
    ∃ after : Term next.total russellUniverse.{u},
      RawTerm.code host next (.memberIdentity code first last) = some after ∧
        after.name = change.thenMap before.name := by
  obtain ⟨value, found, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp beforeRead)
  obtain ⟨actual, actualAt, lowerValue, upperValue, firstAt, lastAt, same⟩ :=
    (RawTerm.member_identity_iff host old code first last value).mp found
  have codeSame := Option.some.inj (actualAt.symm.trans domain.read)
  subst actual
  obtain ⟨shiftFirst, firstNew, lower⟩ := convert change left converts domain.chart firstAt
  obtain ⟨shiftLast, lastNew, upper⟩ := convert change right converts domain.chart lastAt
  let candidate := Term.named (SignatureSurface.Binding.memberMeaning shiftFirst shiftLast).code
  have read : RawTerm.code host next (.memberIdentity code first last) = some candidate :=
    code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.member_identity_iff host next _ _ _ _).mpr
      ⟨domain.second, domain.reread, shiftFirst, shiftLast, firstNew, lastNew, rfl⟩, rfl⟩)
  have oldName : (SignatureSurface.Binding.memberMeaning lowerValue upperValue).code = before.name :=
    congrArg Term.name (Synthesized.code.inj (Option.some.inj ((congrArg Value.eraseCore same).symm.trans erased)))
  exact ⟨candidate, read, (memberMeaning_code_along lower upper).trans (congrArg change.thenMap oldName)⟩

include converts in
theorem identity_names {code first last : RawTerm} (domain : Codes host change code)
    (left : Members host change first) (right : Members host change last)
    {before : Term old.total russellUniverse.{u}} {after : Term next.total russellUniverse.{u}}
    (beforeRead : RawTerm.code host old (.memberIdentity code first last) = some before)
    (afterRead : RawTerm.code host next (.memberIdentity code first last) = some after) :
    after.name = change.thenMap before.name := by
  obtain ⟨selected, replay, names⟩ := identity_replay change converts domain left right beforeRead
  exact (congrArg Term.name (Option.some.inj (afterRead.symm.trans replay))).trans names

end
end NatCubical.Glue.Sections.SignatureNativeCornerPrimitiveReplay
