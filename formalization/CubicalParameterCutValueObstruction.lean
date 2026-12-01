import CubicalParameterSuppliedEliminators
import CubicalParameterPathExtensions

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

/-- A term cut on a bare terminal introduction remains blocked.
The available substitution roots require a supplied term or variable,
and the supplied-eliminator heads do not remove this cut. -/
theorem substituted_introduction_terminal {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {body : ParameterRaw scope}
    (shaped : body.isIntroduction = true) (stopped : Terminal (suppliedEliminatorRule registry) body)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    Terminal (suppliedEliminatorRule registry) (.substitute newScope cut body) := by
  intro _ moved
  cases moved with
  | substitute _ _ inner =>
    exact stopped _ inner
  | root first =>
    rcases first with ((((principal | administrative) | introduction) | beta) | supplied)
    · cases principal <;> rename_i step <;> cases step <;> cases shaped
    · cases administrative
    · cases introduction
    · cases beta
    · cases supplied with
      | computed impossible _ => cases impossible

namespace CutValueExample

open PresheafNat (terminal fibrantNat)

private abbrev scope := Telescope.empty terminal
private abbrev codomain : Small fibrantNat.family.total := fibrantNat.reindex fibrantNat.family.projection
private def value : Section codomain :=
  ⟨⟨fun point => ⟨point, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def introduction : ParameterRaw scope := .lambda (.given fibrantNat) (.given (.given codomain) value)
private def cut : Code terminal scope (Map.identityMap terminal) := Code.factor scope (Map.identityMap terminal)
def blocked : ParameterRaw scope := .substitute scope cut introduction
def registry : Conversions := ⟨fun _ _ => none⟩

private theorem intro_terminal : Terminal (suppliedEliminatorRule registry) introduction := by
  intro _ moved
  cases moved with
  | lambda _ inside =>
    exact supplied_terminal registry (.given codomain) value _ inside
  | root head =>
    rcases head with ((((principal | administrative) | introduction) | beta) | supplied)
    · cases principal <;> rename_i step <;> cases step
    · cases administrative
    · cases introduction
    · cases beta
    · cases supplied with
      | computed shaped _ => cases shaped

/-- Even an accepted identity cut on a closed lambda can be a
terminal nonvalue for the supplied-eliminator relation. -/
theorem accepted_cut_has_no_value :
    (∃ input, blocked.infer registry = some input) ∧
    Terminal (suppliedEliminatorRule registry) blocked ∧
    ¬ ReachesValueUnder (suppliedEliminatorRule registry) blocked := by
  have accepted : ParameterElaborates registry blocked
      (Typed.substitute scope cut (Typed.lambda (.given fibrantNat) (Typed.given (.given codomain) value))) :=
    .substitute scope cut (.lambda (.given fibrantNat) (.given (.given codomain) value))
  have stopped := substituted_introduction_terminal rfl intro_terminal scope cut
  refine ⟨⟨_, (infer_iff _ _ _).mpr accepted⟩, stopped, ?_⟩
  rintro ⟨_, trace, ready⟩
  cases trace with
  | refl => exact ready.elim id Bool.noConfusion
  | more step _ => exact stopped _ step

end CutValueExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
