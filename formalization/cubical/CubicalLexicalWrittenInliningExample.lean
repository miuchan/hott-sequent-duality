import CubicalLexicalWrittenInlining
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.WrittenCut.InlineExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso convert_section_heq)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open CutSource

private abbrev scope := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default scope

private def toPoint (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def natural (context : Presheaf.{0}) : Small context := fibrantNat.reindex (toPoint context)

private def numeric (context : Presheaf.{0}) (value : Nat) : Section (natural context) :=
  ⟨⟨fun point => ⟨point, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def reading {context : Presheaf.{0}} (here : Telescope context count) (value : Nat) : SurfaceReading here :=
  .ofDecorated (.given (.given (natural context)) (numeric context value))

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName := fun {context} {_} _ _ => some ⟨natural context, .given (natural context)⟩
    termName := fun here _ => some (reading here (if here.dimensionCount = 0 then 0 else 7))
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev written : WrittenCut 0 0 := .dimensionCut .bottom (.name 1)
private abbrev annotation : Expr .formation 0 0 := .name 0
private abbrev change := SubstitutionContext.singleDimension declarations .bottom
private abbrev before : CutSource scope declarations := .cut change (.name 1)
private abbrev after : CutSource scope declarations := .name 1

private def opened : SurfaceReading scope.dimension := reading scope.dimension 7
private def pulled : SurfaceReading scope := opened.pull scope change.geometry.map
private def fresh : SurfaceReading scope := reading scope 0

private theorem oldAt : Derives host before pulled :=
  .cut (.name rfl)

private theorem freshAt : Derives host after fresh :=
  .name rfl

private theorem commonCarrier : pulled.type = natural terminal := by
  change (fibrantNat.reindex (toPoint _)).reindex change.geometry.map = fibrantNat.reindex (toPoint terminal)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private abbrev common : Lexical.TypeReading terminal := ⟨⟨natural terminal, .given (natural terminal)⟩, none⟩

private theorem commonAt : Forms host scope declarations annotation common := .typeName rfl

private def left : SurfaceAt scope common.expected.form :=
  ⟨_, .convert common.expected.form (eqIso commonCarrier) pulled.term, rfl⟩

private def right : SurfaceAt scope common.expected.form :=
  ⟨_, .convert common.expected.form (FibrantIso.identity _) fresh.term, rfl⟩

private theorem conversionAt {first next : Small terminal} (origin : Derivation terminal first)
    (target : Derivation terminal next) (same : first = next) :
    host.lexical.conversions.query origin target = some (eqIso same) := by
  classical
  change (if exact : first = next then some (eqIso exact) else none) = _
  exact dite_eq_left same

private def prepared : PreparedEquality host annotation before after :=
  ⟨common, commonAt, pulled, fresh, oldAt, freshAt, left, right,
    (pulled.coerce_exact _ _ _).mpr ⟨_, conversionAt _ _ commonCarrier, rfl⟩,
    (fresh.coerce_exact _ _ _).mpr ⟨_, conversionAt _ _ rfl, rfl⟩⟩

private theorem valuesDiffer : left.member ≠ right.member := by
  intro same
  have observed : (left.member.member.apply (d := 0) ()).2 = (right.member.member.apply (d := 0) ()).2 :=
    congrArg (fun (value : Section (natural terminal)) => (value.member.apply (d := 0) ()).2) same
  have compared : HEq (left.member.member.apply (d := 0) ()) (pulled.member.member.apply (d := 0) ()) :=
    convert_section_heq commonCarrier pulled.member ()
  have values : left.member.member.apply (d := 0) () = pulled.member.member.apply (d := 0) () :=
    eq_of_heq compared
  have first : (left.member.member.apply (d := 0) ()).2 = (7 : Nat) :=
    congrArg (fun (point : (natural terminal).family.total.At 0) => point.2) values
  have second : (right.member.member.apply (d := 0) ()).2 = (0 : Nat) := rfl
  exact Nat.noConfusion (first.symm.trans (observed.trans second))

private def sites : FiniteGenerators terminal := FiniteGenerators.terminal

@[instance_reducible] private def tests (expected : Lexical.TypeReading terminal)
    (checked : Forms host scope declarations annotation expected) : GeneratorFibreTests sites expected.expected.type := by
  have same := Option.some.inj (commonAt.accepts.symm.trans checked.accepts)
  subst expected
  exact fun _ _ => Nat.decEq

/-- Rechecking the inlined dimension cut does not confuse two different
Nat sections, even though both the source and its proposal typecheck. -/
theorem differently_scoped_name_refuses_inline :
    (inlineCuts written).val = .name 1 ∧
    check host scope declarations written = some pulled ∧
    check host scope declarations (inlineCuts written).val = some fresh ∧
    compareWritten host scope declarations annotation written (inlineCuts written).val sites tests = some false ∧
    inlineChecked host scope declarations annotation written sites tests = none := by
  have lowerBefore : lower host scope declarations written = some before := rfl
  have lowerAfter : lower host scope declarations (inlineCuts written).val = some after := rfl
  have different : ¬ ContextualEquality host (.ascribeBuilt annotation before) (.ascribeBuilt annotation after) :=
    fun equal => valuesDiffer (prepared.contextual_iff.mp equal)
  have noYes : compareWritten host scope declarations annotation written (inlineCuts written).val sites tests ≠ some true := by
    intro verdict
    obtain ⟨_, _, sourceAt, targetAt, _, _, equal⟩ :=
      (compareWritten_exact written (inlineCuts written).val sites tests).mp verdict
    rw [lowerBefore] at sourceAt
    rw [lowerAfter] at targetAt
    cases Option.some.inj sourceAt
    cases Option.some.inj targetAt
    exact different equal
  have result : compareWritten host scope declarations annotation written (inlineCuts written).val sites tests =
      some false := by
    have present : (compareWritten host scope declarations annotation written (inlineCuts written).val sites tests).isSome = true := by
      simp only [compareWritten, lowerBefore, lowerAfter, prepareEquality_exact prepared, Option.map_some]
      rfl
    cases actual : compareWritten host scope declarations annotation written (inlineCuts written).val sites tests with
    | none => simp [actual] at present
    | some answer =>
      cases answer
      · rfl
      · exact (noYes actual).elim
  exact ⟨rfl, (check_iff _ _).mpr ⟨before, lowerBefore, oldAt⟩,
    (check_iff _ _).mpr ⟨after, lowerAfter, freshAt⟩, result,
    congrArg (fun verdict : Option Bool => match verdict with
      | some true => some (inlineCuts written)
      | _ => none) result⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.WrittenCut.InlineExample
