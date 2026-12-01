import CubicalParameterGeneralBetaSearch
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.BetaOverlapExample

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)
open PathConfluenceObstruction (registry eqIso coerce_eq)
open ParameterRaw

private abbrev scope := Telescope.empty terminal
private abbrev domain := fibrantNat
private abbrev codomain : Small domain.family.total := fibrantNat.reindex domain.family.projection
private def head : Derivation terminal domain := .given domain
private def tail : Derivation domain.family.total codomain := .given codomain

private def number (value : Nat) : Section domain :=
  ⟨⟨fun site => ⟨site, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def bodyValue : Section codomain :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def body : ParameterRaw (.term scope domain) := .given tail bodyValue
private def arg : ParameterRaw scope := .given head (number 3)

private def choice : ParameterSelectedArgument registry head arg :=
  ⟨Typed.given head (number 3), ⟨convert (FibrantIso.identity _) (number 3),
    .convert head _ (.supplied head (number 3))⟩,
    .given head (number 3), coerce_eq (.given head (number 3)) head rfl⟩

private def checkedBody : ParameterSelectedArgument registry tail body :=
  ⟨Typed.given tail bodyValue, ⟨convert (FibrantIso.identity _) bodyValue,
    .convert tail _ (.supplied tail bodyValue)⟩,
    .given tail bodyValue, coerce_eq (.given tail bodyValue) tail rfl⟩

private theorem identity :
    registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity (domain.pi codomain)) := by
  classical
  change (if same : domain.pi codomain = domain.pi codomain then some (eqIso same) else none) = _
  rw [dite_eq_left rfl]
  rfl

private def redex : ParameterRaw scope := .apply head tail (.lambda head (.ascribe tail body)) arg

theorem accepted : ∃ typed, redex.infer registry = some typed := by
  let ascribed : Typed (.term scope domain) := ⟨codomain, checkedBody.checked⟩
  have bodyRead : ParameterElaborates registry (.ascribe tail body) ascribed :=
    .ascribe tail checkedBody.read checkedBody.chosen
  let function := Typed.lambda head ascribed
  have fnFits := coerce_eq function (.pi head tail) (rfl : function.type = domain.pi codomain)
  exact ⟨_, (ParameterRaw.infer_iff _ _ _).mpr
    (.apply head tail (.lambda head bodyRead) choice.read fnFits choice.chosen)⟩

private def stuck : ParameterRaw scope :=
  .apply head tail (.lambda head (.given tail checkedBody.checked.member)) arg

private abbrev supplied : ParameterRaw scope :=
  .given (.pull tail choice.checked.member.member) (checkedBody.checked.member.pull choice.checked.member.member)

private theorem body_ascription : IntroductionStep registry (.ascribe tail body) (.given tail checkedBody.checked.member) :=
  .root (.inl (.inl (.leaf (.ascribed tail bodyValue tail checkedBody))))

private theorem toStuck : IntroductionStep registry redex stuck :=
  .applyFn head tail arg (.lambda head body_ascription)

private theorem toSupplied : IntroductionSteps registry redex supplied := by
  refine .more (.root (.inl (.inl (.ordinary (.beta head tail body arg choice identity))))) ?_
  refine .more (.substitute scope _ body_ascription) ?_
  exact .single (.root (.inl (.inl (.leaf (.given scope _ tail checkedBody.checked.member)))))

private theorem lambda_terminal :
    Terminal (introductionRule registry) (.lambda (scope := scope) head (.given tail checkedBody.checked.member)) := by
  intro _ step
  cases step with
  | lambda _ moved => exact introduction_given_terminal registry _ _ _ moved
  | root top =>
    rcases top with ((principal | admin) | introMove)
    · cases principal <;> rename_i impossible <;> cases impossible
    · cases admin
    · cases introMove

private theorem stuck_terminal : Terminal (introductionRule registry) stuck := by
  intro _ step
  cases step with
  | applyFn _ _ _ inside => exact lambda_terminal _ inside
  | applyArg _ _ _ inside => exact introduction_given_terminal registry _ _ _ inside
  | root top =>
    rcases top with ((principal | admin) | introMove)
    · cases principal <;> rename_i impossible <;> cases impossible
    · cases admin
    · cases introMove

/-- Reducing the body annotation removed a literal old beta pattern
even though the actual body formation was unchanged. The extended
beta restores a common reduct with the original beta branch. -/
theorem beta_disappears_and_is_restored :
    IntroductionStep registry redex stuck ∧ IntroductionSteps registry redex supplied ∧
      ¬ReductionJoin (IntroductionStep registry) stuck supplied ∧
      LambdaSteps registry stuck supplied := by
  refine ⟨toStuck, toSupplied, ?_, ?_⟩
  · rintro ⟨common, fromStuck, fromSupplied⟩
    have first := ReductionPath.eq_of_normal stuck_terminal fromStuck
    have second := ReductionPath.eq_of_normal (introduction_given_terminal registry _ _) fromSupplied
    have impossible : stuck = supplied := first.trans second.symm
    cases impossible
  · let ready : CheckedLambdaBody registry tail (.given (scope := .term scope domain)
          tail checkedBody.checked.member) :=
      ⟨_, .given tail checkedBody.checked.member, rfl⟩
    exact .more (.root (.inr (.beta head tail _ arg ready choice identity)))
      (.single (.root (.inl (.inl (.inl (.leaf (.given scope _ tail checkedBody.checked.member)))))))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.BetaOverlapExample
