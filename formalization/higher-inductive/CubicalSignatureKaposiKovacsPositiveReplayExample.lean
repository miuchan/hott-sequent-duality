import CubicalSignatureKaposiKovacsPositiveApplicationReplay
import CubicalSignatureKaposiKovacsCodeIdentityReplay
import CubicalSignatureNativePositiveProductMotiveExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsPositiveReplayExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (weakenTerm)
open SignatureNativePositiveProductMotiveExample (base host startCode point)
open SignatureKaposiKovacsScopedVariableReplay (Renaming code_iff_erase)
open SignatureKaposiKovacsCodeIdentityReplay (bindRenaming)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalChartReindex (observe_weaken)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsPositiveApplicationReplay (positiveApply_code_rechecks)

noncomputable section

def doubled : Context.{0} where
  At _ := ULift (Nat × Bool)
  restrict site _ := site
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

/-- The two exterior names over each numeral are identified, while
    the selected numeral argument still varies. -/
def change : Map doubled base := ⟨fun site => ⟨site.down.1⟩, fun _ _ => rfl⟩

theorem noninjective : ¬ Function.Injective (@change.apply 0) := by
  intro injective
  have impossible : (⟨(0, false)⟩ : doubled.At 0) = ⟨(0, true)⟩ := injective rfl
  cases congrArg (fun x : doubled.At 0 => x.down.2) impossible

private abbrev retained := Value.core (.member startCode.name point)
private abbrev retainedCode := Value.core (.code startCode)
private abbrev shiftedCode := weakenTerm change startCode

def oldPrefix : Scope.{0} := ⟨base, base, Map.identityMap _, [retained, retainedCode]⟩

def newPrefix : Scope.{0} := ⟨doubled, doubled, Map.identityMap _, oldPrefix.locals.map (Value.weaken change)⟩

private theorem local_chart {slot : Nat} {value : Value oldPrefix.total}
    (found : oldPrefix.locals[slot]? = some value) : ValueChart change value (value.weaken change) := by
  cases slot with
  | zero =>
    have chosen : retained = value := Option.some.inj found
    subst value
    exact .core (.member ⟨rfl, observe_weaken change point⟩)
  | succ older =>
    cases older with
    | zero =>
      have chosen : retainedCode = value := Option.some.inj found
      subst value
      exact .core (.code rfl)
    | succ index =>
      have absent : oldPrefix.locals[index.succ.succ]? = none := rfl
      cases absent.symm.trans found

private def renamePrefix : Renaming oldPrefix newPrefix where
  change := change
  index := id
  lookup found := ⟨_, List.getElem?_map.trans (congrArg (Option.map (Value.weaken change)) found),
    local_chart found⟩

def writtenDeclaration : RawType := .positiveProduct (.variable 1) .typeUniverse

private abbrev oldFunction := TypeForm.inductiveProduct startCode .universeType
private abbrev newFunction := TypeForm.inductiveProduct shiftedCode .universeType

theorem oldDeclaration_checked : RawType.elaborate host oldPrefix writtenDeclaration = some oldFunction := rfl

theorem newDeclaration_checked : RawType.elaborate host newPrefix writtenDeclaration = some newFunction := rfl

private def formation : FormationChart change oldFunction newFunction :=
  .inductiveProduct rfl (.universe _)

abbrev opened := bindRenaming renamePrefix oldFunction newFunction formation

abbrev oldScope := oldPrefix.bind oldFunction
abbrev newScope := newPrefix.bind newFunction

def written : RawTerm := .positiveApply (.variable 0) (.variable 1)

private abbrev oldParameter := (TypeAt.here oldFunction).atCurrent.projection

private def oldArgument : MemberAt (oldParameter.thenMap startCode.name) :=
  SignatureLexical.member oldParameter startCode.name (oldParameter.thenMap point.term.name)
    (fun probe => point.atParameter (oldParameter.apply probe))

theorem accepted :
    ∃ (initial : Term oldScope.total russellUniverse.{0}), RawTerm.code host oldScope written = some initial := by
  obtain ⟨result, initial, cut, erased⟩ := Value.positiveApply_universe host.identity
    oldParameter startCode (Value.boundTerm (TypeAt.here oldFunction)) (Value.boundTerm_over (TypeAt.here oldFunction))
    (argument := .core (.member _ oldArgument)) (read := oldArgument) rfl rfl
  have read := (RawTerm.positive_apply_iff host oldScope (.variable 0) (.variable 1) result).mpr
    ⟨Value.boundVariable (TypeAt.here oldFunction), .core (.member _ oldArgument), rfl, rfl, cut⟩
  exact ⟨initial, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨result, read, erased⟩)⟩

/-- A newly opened native function is re-read with its exact historical
    dependent product chart, and its application rechecks on the two
    moved lexical addresses with the entire output code name. -/
theorem rechecks {initial : Term oldScope.total russellUniverse.{0}}
    (checked : RawTerm.code host oldScope written = some initial) :
    ∃ next, RawTerm.code host newScope written = some next ∧ next.name = opened.change.thenMap initial.name :=
  positiveApply_code_rechecks host host opened.change (ConversionReplay.of_reflexive (fun _ _ => rfl))
    (fun _ => opened.variableRead host host (slot := 0)) (fun _ => opened.variableRead host host (slot := 1))
    initial checked

theorem actual_replay :
    ∃ initial next, RawTerm.code host oldScope written = some initial ∧
      RawTerm.code host newScope written = some next ∧ next.name = opened.change.thenMap initial.name := by
  obtain ⟨initial, checked⟩ := accepted
  obtain ⟨next, accepted, names⟩ := rechecks checked
  exact ⟨initial, next, checked, accepted, names⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsPositiveReplayExample
