import CubicalParameterAdministrativeReduction
import CubicalParameterPrincipalSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

abbrev IsoEquality :=
  ∀ {context : Presheaf.{0}} {before after : Small.{0} context} (first next : FibrantIso before after),
    Decidable (first = next)

structure AdministrativeDecisions (registry : Conversions) where
  principal : PrincipalDecisions registry
  isoEqual : IsoEquality

private def withSelection {α : Type u} (choice : Option α) : Option {value : α // choice = some value} :=
  match choice with
  | none => none
  | some value => some ⟨value, rfl⟩

private theorem withSelection_found {α : Type u} {choice : Option α} {value : α} (selected : choice = some value) :
    withSelection choice = some ⟨value, selected⟩ := by
  cases selected
  rfl

/-- Infer the actual body and perform the three queries used in the
fusion rule. The direct conversion must be the checked composite. -/
def chooseAscriptionFusion {context : Presheaf.{0}} {scope : Telescope context count}
    {middle after : Small context} (registry : Conversions) (compare : IsoEquality)
    (middleForm : Derivation context middle) (finalForm : Derivation context after) (body : ParameterRaw scope) :
    Option {target : ParameterRaw scope //
      AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm body)) target} :=
  (withSelection (body.infer registry)).bind fun read =>
    (withSelection (registry.query read.val.checked.derivation.formation middleForm)).bind fun first =>
      (withSelection (registry.query middleForm finalForm)).bind fun second =>
        (withSelection (registry.query read.val.checked.derivation.formation finalForm)).bind fun direct =>
          letI := compare direct.val (first.val.thenIso second.val)
          if same : direct.val = first.val.thenIso second.val then
            some ⟨_, .fuseAscriptions middleForm finalForm body read.val (ParameterRaw.infer_sound read.property)
              first.val second.val first.property second.property (direct.property.trans (congrArg some same))⟩
          else none

private theorem chooseAscriptionFusion_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {middle after : Small context} (registry : Conversions) (compare : IsoEquality)
    (middleForm : Derivation context middle) (finalForm : Derivation context after)
    (body target : ParameterRaw scope)
    (move : AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm body)) target) :
    chooseAscriptionFusion registry compare middleForm finalForm body = some ⟨target, move⟩ := by
  cases move with
  | fuseAscriptions _ _ _ read checked first second middleFits finalFits directFits =>
    have inferred := (ParameterRaw.infer_iff registry body read).mpr checked
    simp only [chooseAscriptionFusion, withSelection_found inferred, Option.bind_some,
      withSelection_found middleFits, withSelection_found finalFits, withSelection_found directFits, dite_eq_left True.intro]

theorem chooseAscriptionFusion_exact {context : Presheaf.{0}} {scope : Telescope context count}
    {middle after : Small context} (registry : Conversions) (compare : IsoEquality)
    (middleForm : Derivation context middle) (finalForm : Derivation context after)
    (body target : ParameterRaw scope) :
    (chooseAscriptionFusion registry compare middleForm finalForm body).map Subtype.val = some target ↔
      AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm body)) target := by
  constructor
  · intro selected
    obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact found.property
  · intro reached
    rw [chooseAscriptionFusion_complete registry compare middleForm finalForm body target reached, Option.map_some]

theorem chooseAscriptionFusion_none_iff {context : Presheaf.{0}} {scope : Telescope context count}
    {middle after : Small context} (registry : Conversions) (compare : IsoEquality)
    (middleForm : Derivation context middle) (finalForm : Derivation context after) (body : ParameterRaw scope) :
    chooseAscriptionFusion registry compare middleForm finalForm body = none ↔
      ∀ target, ¬ AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm body)) target := by
  constructor
  · intro missing target move
    exact (Option.some_ne_none _)
      ((chooseAscriptionFusion_complete registry compare middleForm finalForm body target move).symm.trans missing)
  · intro noMove
    cases found : chooseAscriptionFusion registry compare middleForm finalForm body with
    | none => rfl
    | some step => exact (noMove step.val step.property).elim

namespace AdministrativeDecisions

variable {registry : Conversions}

private def choose (decisions : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    Option {target : ParameterRaw scope // AdministrativeRootStep registry term target} :=
  match term with
  | .ascribe form (.variable _ index) => chooseAscribedVariable registry form index
  | .ascribe finalForm (.ascribe middleForm body) =>
    chooseAscriptionFusion registry decisions.isoEqual middleForm finalForm body
  | _ => none

private theorem choose_complete (decisions : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope}
    (move : AdministrativeRootStep registry first next) :
    decisions.choose first = some ⟨next, move⟩ := by
  cases move with
  | ascribedVariable form index picked =>
    simp only [choose, chooseAscribedVariable, picked.select_complete, Option.map_some]
  | fuseAscriptions middleForm finalForm body read checked first second middleFits finalFits directFits =>
    exact chooseAscriptionFusion_complete registry decisions.isoEqual middleForm finalForm body _ _

/-- A complete node selector for the extended relation. The original
principal rules have their existing search priority. -/
def rootSelector (decisions : AdministrativeDecisions registry) : RootSelector (administrativeRule registry) where
  next term :=
    ((decisions.principal.rootSelector.next term).map fun hit => ⟨hit.val, Or.inl hit.property⟩).orElse fun _ =>
      (decisions.choose term).map fun hit => ⟨hit.val, Or.inr hit.property⟩
  exhausted term absent target move := by
    cases ordinary : decisions.principal.rootSelector.next term with
    | some hit => simp [ordinary, Option.orElse] at absent
    | none =>
      have noAdministrative : decisions.choose term = none := by
        simpa only [ordinary, Option.map_none, Option.orElse, Option.map_eq_none_iff] using absent
      rcases move with old | new
      · exact decisions.principal.rootSelector.exhausted term ordinary target old
      · exact (Option.some_ne_none _) ((decisions.choose_complete new).symm.trans noAdministrative)

def normalize (decisions : AdministrativeDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} (term : ParameterRaw scope) :
    FinishedReduction (administrativeRule registry) term :=
  let selector := decisions.rootSelector
  normalizeWith (administrative_decreases registry) selector.locate
    (fun term missing => (selector.locate_none_iff term).mp missing) term

theorem normalize_recheck (decisions : AdministrativeDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} {term : ParameterRaw scope} {input : Typed scope}
    (accepted : term.infer registry = some input) :
    Terminal (administrativeRule registry) (decisions.normalize term).normal ∧
      ∃ output, (decisions.normalize term).normal.infer registry = some output ∧
        input.inferredMember = output.inferredMember :=
  ⟨(decisions.normalize term).terminal, (decisions.normalize term).path.recheck (administrative_preserves registry) accepted⟩

end AdministrativeDecisions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
