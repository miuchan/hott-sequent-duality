import CubicalSignatureKaposiKovacsScopedVariableReplay
import CubicalSignatureKaposiKovacsDeclarativeFormations
import CubicalSignatureFormedIdentityReplay
import CubicalSignatureLexicalReflexivityRecheck
import CubicalSignatureNativeAlgebraTelescope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsMemberIdentityReplay

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureSurface.Binding (memberMeaning)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureFormedValueReplay (CoreChart ValueChart coreReads respectsWeakening genericArguments)
open SignatureLexicalChartReindex (MemberChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureMemberConversionReplay (ConversionReplay member_replays)
open SignatureFormedIdentityReplay (memberMeaning_along memberMeaning_code_along)
open SignatureKaposiKovacsDeclarativeFormations (memberReflexivity codeReflexivity memberRefl_exact codeRefl_exact)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureKaposiKovacsScopedVariableReplay (Renaming code_iff_erase)
open SignatureBasedSourceReindex (binderOf)
open SignatureFormationRecheck (FormationChart)
open SignatureLocatedSourceReindex (decodedSquare)

universe u

noncomputable section

variable {old next : Scope.{u}} (source target : Host.{u}) (change : Map next.total old.total)

abbrev CoreReplay (written moved : RawTerm) : Prop := ReadAgrees (CoreChart change)
  ((RawTerm.elaborate source old written).bind Value.eraseCore)
  ((RawTerm.elaborate target next moved).bind Value.eraseCore)

abbrev CodeReplay (written moved : RawTerm) : Prop := ∀ first, RawTerm.code source old written = some first →
  ∃ selected, RawTerm.code target next moved = some selected ∧ selected.name = change.thenMap first.name

theorem codeReplay_of_core {written moved : RawTerm} (replay : CoreReplay source target change written moved) :
    CodeReplay source target change written moved := by
  intro first checked
  obtain ⟨_, selected, names⟩ := replay (.code first) (code_iff_erase.mp checked)
  cases names with
  | code name => exact ⟨_, code_iff_erase.mpr selected, name⟩

private theorem coreReplay_of_values {written moved : RawTerm}
    (replay : ReadAgrees (ValueChart change) (RawTerm.elaborate source old written) (RawTerm.elaborate target next moved)) :
    CoreReplay source target change written moved :=
  ReadAgrees.bind replay (fun _ _ chart => coreReads.erase chart)

variable (converts : ConversionReplay source.identity target.identity)

include converts in
/-- Recheck the same endpoint expression at the independently checked target annotation.
    Both actual host conversions are retained, together with the entire selected member chart. -/
theorem checkedMember_rechecks {written moved : RawTerm}
    {firstCode : Term old.total russellUniverse.{u}} {nextCode : Term next.total russellUniverse.{u}}
    {first : MemberAt firstCode.name}
    (parsed : CoreReplay source target change written moved)
    (codes : nextCode.name = change.thenMap firstCode.name)
    (accepted : (RawTerm.elaborate source old written).bind (source.atMember firstCode) = some first) :
    ∃ shifted, (RawTerm.elaborate target next moved).bind (target.atMember nextCode) = some shifted ∧
      MemberChart change first shifted := by
  obtain ⟨value, checked, viewed⟩ := Option.bind_eq_some_iff.mp accepted
  unfold Host.atMember at viewed
  obtain ⟨erased, read, converted⟩ := Option.bind_eq_some_iff.mp viewed
  cases erased with
  | code _ | codePath _ _ => cases converted
  | member _ oldMember =>
    obtain ⟨nextErased, later, chart⟩ := parsed _ (Option.bind_eq_some_iff.mpr ⟨value, checked, read⟩)
    cases chart with
    | member named =>
      obtain ⟨shifted, nextConversion, selected⟩ := member_replays source.identity target.identity converts change named codes converted
      obtain ⟨nextValue, nextRead, nextMember⟩ := Option.bind_eq_some_iff.mp later
      exact ⟨shifted, Option.bind_eq_some_iff.mpr ⟨nextValue, nextRead,
        Option.bind_eq_some_iff.mpr ⟨_, nextMember, nextConversion⟩⟩, selected⟩

include converts in
/-- Recover a checked target identity declaration and both source-selected endpoints.
    The formed identity itself is the original whole identity after substitution. -/
theorem declaration_rechecks {annotation left right newAnnotation newLeft newRight : RawTerm}
    {firstCode : Term old.total russellUniverse.{u}}
    (first : CheckedMemberIdentity source old annotation left right firstCode)
    (domain : CodeReplay source target change annotation newAnnotation)
    (lower : CoreReplay source target change left newLeft) (upper : CoreReplay source target change right newRight) :
    ∃ (nextCode : Term next.total russellUniverse.{u}) (selected : CheckedMemberIdentity target next newAnnotation newLeft newRight nextCode),
      RawTerm.code target next (.memberIdentity newAnnotation newLeft newRight) = some nextCode ∧
      nextCode.name = change.thenMap firstCode.name ∧
      selected.domain.name = change.thenMap first.domain.name ∧
      MemberChart change first.lower selected.lower ∧ MemberChart change first.upper selected.upper ∧
      first.meaning.substitute change = selected.meaning := by
  obtain ⟨annotated, checked, codes⟩ := domain first.domain first.annotationRead
  obtain ⟨left, leftAt, leftChart⟩ := checkedMember_rechecks source target change converts lower codes first.lowerRead
  obtain ⟨right, rightAt, rightChart⟩ := checkedMember_rechecks source target change converts upper codes first.upperRead
  let nextCode : Term next.total russellUniverse.{u} := .named (memberMeaning left right).code
  let selected : CheckedMemberIdentity target next newAnnotation newLeft newRight nextCode :=
    ⟨annotated, checked, left, right, leftAt, rightAt, rfl⟩
  have native := (RawTerm.member_identity_iff target next newAnnotation newLeft newRight (.core (.code nextCode))).mpr
    ⟨annotated, checked, left, right, leftAt, rightAt, rfl⟩
  exact ⟨nextCode, selected, Option.bind_eq_some_iff.mpr ⟨_, native, rfl⟩,
    (memberMeaning_code_along leftChart rightChart).trans (congrArg (fun code => change.thenMap code.name) first.code_exact).symm,
    codes, leftChart, rightChart, memberMeaning_along leftChart rightChart⟩

include converts in
/-- Re-run the whole original raw member identity rule from the actual previously accepted code. -/
theorem memberIdentity_code_rechecks {annotation left right newAnnotation newLeft newRight : RawTerm}
    (domain : CodeReplay source target change annotation newAnnotation)
    (lower : CoreReplay source target change left newLeft) (upper : CoreReplay source target change right newRight) :
    CodeReplay source target change (.memberIdentity annotation left right) (.memberIdentity newAnnotation newLeft newRight) := by
  intro first checked
  let recorded := CheckedMemberIdentity.ofRead checked
  obtain ⟨nextCode, _, selected, name, _⟩ := declaration_rechecks source target change converts recorded domain lower upper
  exact ⟨nextCode, selected, name⟩

include converts in
theorem memberIdentity_core_rechecks {annotation left right newAnnotation newLeft newRight : RawTerm}
    (domain : CodeReplay source target change annotation newAnnotation)
    (lower : CoreReplay source target change left newLeft) (upper : CoreReplay source target change right newRight) :
    CoreReplay source target change (.memberIdentity annotation left right) (.memberIdentity newAnnotation newLeft newRight) := by
  intro first found
  obtain ⟨value, native, erased⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, firstEnd, lastEnd, _, _, rfl⟩ := (RawTerm.member_identity_iff source old annotation left right value).mp native
  cases Option.some.inj erased
  have code : RawTerm.code source old (.memberIdentity annotation left right) = some (.named (memberMeaning firstEnd lastEnd).code) :=
    Option.bind_eq_some_iff.mpr ⟨_, native, rfl⟩
  obtain ⟨shifted, checked, names⟩ := memberIdentity_code_rechecks source target change converts domain lower upper _ code
  exact ⟨.code shifted, code_iff_erase.mp checked, .code names⟩

include converts in
/-- Recheck the raw reflexivity operation and compare its actual complete emitted proof member. -/
theorem memberRefl_rechecks {annotation point newAnnotation newPoint : RawTerm}
    (domain : CodeReplay source target change annotation newAnnotation)
    (member : CoreReplay source target change point newPoint) {first : Value old.total}
    (accepted : RawTerm.elaborate source old (.memberRefl annotation point) = some first) :
    ∃ shifted, RawTerm.elaborate target next (.memberRefl newAnnotation newPoint) = some shifted ∧
      ValueChart change first shifted := by
  obtain ⟨oldCode, oldPoint, annotationAt, pointAt, rfl⟩ := (memberRefl_exact source old).mp accepted
  obtain ⟨nextCode, annotationRead, names⟩ := domain oldCode annotationAt
  obtain ⟨newPoint, pointRead, chart⟩ := checkedMember_rechecks source target change converts member names pointAt
  let proof := memberReflexivity newPoint
  refine ⟨proof, (memberRefl_exact target next).mpr ⟨nextCode, newPoint, annotationRead, pointRead, rfl⟩, .core (.member ?_)⟩
  exact ⟨SignatureLexicalReflexivityRecheck.member_code_along change oldPoint newPoint chart.code_exact chart.observed,
    SignatureLexicalReflexivityRecheck.member_coordinates_along change oldPoint newPoint chart.code_exact chart.observed⟩

/-- The reflexive code proof retains both the entire degenerate line and its signed faces. -/
theorem codeRefl_rechecks {point newPoint : RawTerm} (domain : CodeReplay source target change point newPoint) :
    ReadAgrees (ValueChart change) (RawTerm.elaborate source old (.codeRefl point)) (RawTerm.elaborate target next (.codeRefl newPoint)) := by
  intro first accepted
  obtain ⟨start, read, rfl⟩ := (codeRefl_exact source old).mp accepted
  obtain ⟨endCode, checked, naming⟩ := domain start read
  exact ⟨codeReflexivity endCode, (codeRefl_exact target next).mpr ⟨endCode, checked, rfl⟩,
    .core (.line (SignatureLexicalReflexivityRecheck.code_line_along change start endCode naming))⟩

/-- The large identity formation also rechecks both of its actual source endpoints. -/
theorem codeIdentity_rechecks {first last newFirst newLast : RawTerm} {original : TypeForm old.total}
    (lower : CodeReplay source target change first newFirst) (upper : CodeReplay source target change last newLast)
    (accepted : RawType.elaborate source old (.codeIdentity first last) = some original) :
    ∃ formed, RawType.elaborate target next (.codeIdentity newFirst newLast) = some formed ∧
      Nonempty (FormationChart change original formed) := by
  have typed := (RawType.elaborate_iff source).mp accepted
  cases typed with
  | codeIdentity firstRead lastRead =>
    obtain ⟨_, nextFirst, firstName⟩ := lower _ firstRead
    obtain ⟨_, nextLast, lastName⟩ := upper _ lastRead
    exact ⟨_, (RawType.elaborate_iff target).mpr (.codeIdentity nextFirst nextLast), ⟨.codeIdentity change firstName lastName⟩⟩

/-- The source fragment permits iterated identity codes and reflexivity, with all variable addresses retained. -/
inductive IdentitySyntax : RawTerm → Type
  | localVar (index : Nat) : IdentitySyntax (.variable index)
  | identity {type lower upper : RawTerm} (code : IdentitySyntax type) (first : IdentitySyntax lower) (last : IdentitySyntax upper) :
      IdentitySyntax (.memberIdentity type lower upper)
  | refl {type raw : RawTerm} (code : IdentitySyntax type) (point : IdentitySyntax raw) : IdentitySyntax (.memberRefl type raw)
  | universeRefl {raw : RawTerm} (code : IdentitySyntax raw) : IdentitySyntax (.codeRefl raw)

namespace IdentitySyntax

def renamed (address : Nat → Nat) : {written : RawTerm} → IdentitySyntax written → RawTerm
  | _, .localVar index => .variable (address index)
  | _, .identity code first last => .memberIdentity (renamed address code) (renamed address first) (renamed address last)
  | _, .refl code point => .memberRefl (renamed address code) (renamed address point)
  | _, .universeRefl code => .codeRefl (renamed address code)

variable {written : RawTerm}

include converts in
/-- Every expression in the fragment is rechecked structurally on the original KK checker. -/
theorem rechecks (rename : Renaming old next) (fragment : IdentitySyntax written) :
    CoreReplay source target rename.change written (fragment.renamed rename.index) := by
  induction fragment with
  | localVar _ =>
    intro _ found
    exact rename.coreVariable source target found
  | identity code first last codeRead firstRead lastRead =>
    exact memberIdentity_core_rechecks source target rename.change converts
      (codeReplay_of_core source target rename.change codeRead) firstRead lastRead
  | refl code point codeRead pointRead =>
    exact coreReplay_of_values source target rename.change
      (fun _ => memberRefl_rechecks source target rename.change converts
        (codeReplay_of_core source target rename.change codeRead) pointRead)
  | universeRefl code codeRead =>
    exact coreReplay_of_values source target rename.change
      (codeRefl_rechecks source target rename.change (codeReplay_of_core source target rename.change codeRead))

include converts in
/-- This result applies in the actual opened scope. Both freshly bound addresses
    stay fixed, and every inherited endpoint is re-read at its transported address. -/
theorem rechecks_opened (rename : Renaming old next) (binder : SignatureIdentityCompiler.Binder old.total)
    (fragment : IdentitySyntax written) :
    CoreReplay (old := old.underMotive binder) (next := next.underMotive (binderOf rename.change binder))
      source target (rename.underMotive binder).change written (fragment.renamed (Renaming.underIndex rename.index)) :=
  rechecks source target converts (rename.underMotive binder) fragment

end IdentitySyntax

def decodedIndex (address : Nat → Nat) : Nat → Nat
  | 0 => 0
  | slot + 1 => address slot + 1

/-- The actual decoded binder opens the selected generic member and weakens all inherited
    locals through its Cartesian code square. -/
def decodedRenaming (rename : Renaming old next)
    (first : Term old.total russellUniverse.{u}) (last : Term next.total russellUniverse.{u})
    (named : last.name = rename.change.thenMap first.name) : Renaming (old.decoded first) (next.decoded last) where
  change := (decodedSquare first last named).value
  index := decodedIndex rename.index
  lookup := by
    intro slot value found
    cases slot with
    | zero =>
      have chosen : Value.core (SignatureLargeFormations.genericArgument first) = value := Option.some.inj found
      exact ⟨_, rfl, chosen ▸ genericArguments first last named⟩
    | succ slot =>
      let prior := (Russell.decodeFibrant first.name).family.projection
      let later := (Russell.decodeFibrant last.name).family.projection
      change (old.locals.map (Value.weaken prior))[slot]? = some value at found
      rw [List.getElem?_map] at found
      obtain ⟨oldValue, oldAt, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨nextValue, nextAt, agrees⟩ := rename.lookup oldAt
      refine ⟨nextValue.weaken later, ?_, respectsWeakening (decodedSquare first last named) agrees⟩
      change (next.locals.map (Value.weaken later))[rename.index slot]? = _
      rw [List.getElem?_map, nextAt]
      rfl

include converts in
/-- A previously checked identity opens an actual decoded proof binder in both scopes.
    A further identity expression then rechecks with the new proof and all original endpoints available. -/
theorem decodedIdentity_then_rechecks (rename : Renaming old next)
    {annotation left right writtenBody : RawTerm}
    (type : IdentitySyntax annotation) (first : IdentitySyntax left) (last : IdentitySyntax right)
    (body : IdentitySyntax writtenBody) {original : Term old.total russellUniverse.{u}}
    (formed : RawTerm.code source old (.memberIdentity annotation left right) = some original) :
    ∃ moved,
      RawTerm.code target next (.memberIdentity (type.renamed rename.index) (first.renamed rename.index)
        (last.renamed rename.index)) = some moved ∧
      ∃ named : moved.name = rename.change.thenMap original.name,
        CoreReplay (old := old.decoded original) (next := next.decoded moved) source target
          (decodedRenaming rename original moved named).change writtenBody (body.renamed (decodedIndex rename.index)) := by
  obtain ⟨moved, checked, name⟩ := memberIdentity_code_rechecks source target rename.change converts
    (codeReplay_of_core source target rename.change (type.rechecks source target converts rename))
    (first.rechecks source target converts rename) (last.rechecks source target converts rename) original formed
  exact ⟨moved, checked, name, body.rechecks source target converts (decodedRenaming rename original moved name)⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsMemberIdentityReplay
