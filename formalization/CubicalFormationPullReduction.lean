import CubicalFormationCompiler
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.FormationCompiler

open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

/-- Fuse adjacent structural pulls in any formation premise. Each
move retains the literal fibrant type at its target context. -/
inductive PullFusion :
    {context : Presheaf.{0}} → {type : Small context} →
      Derivation context type → Derivation context type → Prop
  | root {old middle new : Presheaf.{0}} {type : Small old} (body : Derivation old type)
      (first : Map middle old) (next : Map new middle) :
      PullFusion (.pull (.pull body first) next) (body.fusedPull first next)
  | underPull {old new : Presheaf.{0}} {type : Small old} {before after : Derivation old type}
      (change : Map new old) (step : PullFusion before after) :
      PullFusion (.pull before change) (.pull after change)
  | piDomain {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      {before after : Derivation context domain} (tail : Derivation domain.family.total codomain)
      (step : PullFusion before after) : PullFusion (.pi before tail) (.pi after tail)
  | piBody {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      (head : Derivation context domain) {before after : Derivation domain.family.total codomain}
      (step : PullFusion before after) : PullFusion (.pi head before) (.pi head after)
  | sigmaDomain {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      {before after : Derivation context domain} (tail : Derivation domain.family.total codomain)
      (step : PullFusion before after) : PullFusion (.sigma before tail) (.sigma after tail)
  | sigmaBody {context : Presheaf.{0}} {domain : Small context} {codomain : Small domain.family.total}
      (head : Derivation context domain) {before after : Derivation domain.family.total codomain}
      (step : PullFusion before after) : PullFusion (.sigma head before) (.sigma head after)
  | pathFamily {context base : Presheaf.{0}} {type : Small context}
      {before after : Derivation context type} (line : PathLine base type.family.projection)
      (step : PullFusion before after) : PullFusion (.path before line) (.path after line)
  | glueBase {context : Presheaf.{0}} {input : DisplayedGlueInput context}
      {before after : Derivation context input.base} (part : Derivation input.face.context input.part)
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
      (step : PullFusion before after) : PullFusion (.glue before part extension) (.glue after part extension)
  | gluePart {context : Presheaf.{0}} {input : DisplayedGlueInput context}
      (base : Derivation context input.base) {before after : Derivation input.face.context input.part}
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
      (step : PullFusion before after) : PullFusion (.glue base before extension) (.glue base after extension)

namespace PullFusion

variable {context : Presheaf.{0}} {type : Small context}
variable {before after : Derivation context type}

theorem decreases (step : PullFusion before after) : after.size < before.size := by
  induction step <;> simp only [Derivation.size, Derivation.fusedPull_size] <;> omega

theorem stronglyNormalizing (context : Presheaf.{0}) (type : Small context) :
    WellFounded (fun next first : Derivation context type => PullFusion first next) :=
  Subrelation.wf (fun move => decreases move) (measure Derivation.size).wf

theorem prepare_eq (step : PullFusion before after) : before.prepare = after.prepare := by
  induction step with
  | root body first next => exact (body.prepare_fusedPull first next).symm
  | _ => simp only [Derivation.prepare, *]

private theorem preparePulled (body : Derivation context type) (ready : body.separated)
    {new : Presheaf.{0}} (map : Map new context) :
    ReductionPath PullFusion (.pull body map) (Derivation.pull body map).prepare := by
  cases body with
  | pull before change =>
    rw [before.prepare_pull_separated_pull change map ready.2 ready.1]
    exact .single (.root before change map)
  | _ =>
    rw [Derivation.prepare_pull_of_separated_nonpull _ map ready rfl]
    exact .refl _

theorem reachesPrepared (form : Derivation context type) : ReductionPath PullFusion form form.prepare := by
  induction form with
  | given _ | universeTerm _ => exact .refl _
  | pi first next firstPath nextPath =>
    exact (firstPath.lift (next := PullFusion) (fun domain => Derivation.pi domain next)
      (fun step => .single (.piDomain next step))).trans
      (nextPath.lift (next := PullFusion) (Derivation.pi first.prepare)
        (fun step => .single (.piBody first.prepare step)))
  | sigma first next firstPath nextPath =>
    exact (firstPath.lift (next := PullFusion) (fun domain => Derivation.sigma domain next)
      (fun step => .single (.sigmaDomain next step))).trans
      (nextPath.lift (next := PullFusion) (Derivation.sigma first.prepare)
        (fun step => .single (.sigmaBody first.prepare step)))
  | path family data path =>
    exact path.lift (next := PullFusion) (fun form => Derivation.path form data)
      (fun step => .single (.pathFamily data step))
  | glue base part extension basePath partPath =>
    exact (basePath.lift (next := PullFusion) (fun form => Derivation.glue form part extension)
      (fun step => .single (.glueBase part extension step))).trans
      (partPath.lift (next := PullFusion) (fun form => Derivation.glue base.prepare form extension)
        (fun step => .single (.gluePart base.prepare extension step)))
  | pull body change path =>
    have finish := preparePulled body.prepare (Derivation.prepare_separated body) change
    rw [Derivation.prepare_pull_prepare] at finish
    exact (path.lift (next := PullFusion) (fun form => Derivation.pull form change)
      (fun step => .single (.underPull change step))).trans finish

theorem prepared_terminal (form : Derivation context type) :
    ∀ next, ¬ PullFusion form.prepare next := by
  intro next move
  have smaller := move.decreases
  have preserves := move.prepare_eq
  rw [Derivation.prepare_idempotent] at preserves
  have bound := next.prepare_size
  rw [← preserves] at bound
  omega

theorem terminal_iff_separated (form : Derivation context type) :
    (∀ next, ¬ PullFusion form next) ↔ form.separated := by
  constructor
  · intro terminal
    have path := reachesPrepared form
    have same : form.prepare = form := by
      generalize form.prepare = final at path ⊢
      cases path with
      | refl => rfl
      | more step _ => exact (terminal _ step).elim
    exact same ▸ form.prepare_separated
  · intro ready
    simpa only [form.prepare_of_separated ready] using prepared_terminal form

theorem path_prepare_eq (path : ReductionPath PullFusion before after) : before.prepare = after.prepare := by
  induction path with
  | refl => rfl
  | more step _ next => exact step.prepare_eq.trans next

theorem confluent {source left right : Derivation context type}
    (first : ReductionPath PullFusion source left) (next : ReductionPath PullFusion source right) :
    ReductionJoin PullFusion left right := by
  have same := (path_prepare_eq first).symm.trans (path_prepare_eq next)
  exact ⟨left.prepare, reachesPrepared left, same.symm ▸ reachesPrepared right⟩

theorem join_iff_prepared_eq :
    ReductionJoin PullFusion before after ↔ before.prepare = after.prepare := by
  constructor
  · rintro ⟨_, left, right⟩
    exact (path_prepare_eq left).trans (path_prepare_eq right).symm
  · intro same
    exact ⟨before.prepare, reachesPrepared before, same.symm ▸ reachesPrepared after⟩

end PullFusion

end NatCubical.Glue.Sections.FormationCompiler
