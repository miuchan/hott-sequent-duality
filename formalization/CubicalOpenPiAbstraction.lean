import CubicalFaithfulNatElimination
import CubicalOpenSystemUnrestrictedMixed
import CubicalFaithfulFusionQuotient

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language)

private theorem rename_equivalent (language : Language) (code : language.Code d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    language.denote (language.rename code first) = language.denote (language.rename code next) := by
  rw [language.rename_denote, language.rename_denote]
  exact language.family.congruent _ same

private theorem extent_equivalent (guard : Dimension d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    Extent.formula (guard.subst first) = Extent.formula (guard.subst next) := by
  rw [← Extent.formula_pull, ← Extent.formula_pull]
  apply Extent.ext_holds
  intro f probe
  exact (Extent.formula guard).congruent (same.after probe)

mutual

/-- Equivalent exterior substitutions retain all observations in a
fresh target environment, including independently supplied binders. -/
theorem OpenExpr.reindex_equivalent : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → {first next : CubeSub d e} → CubeEquivalent first next →
    (term.reindex first).Same (term.reindex next)
  | _, _, _, _, .closed term, first, next, same => OpenExpr.Same.closed (fun probe =>
      (term.inferAt_after_reindex first probe).trans
        ((term.inferAt_equivalent (same.after probe)).trans (term.inferAt_after_reindex next probe).symm))
  | _, _, _, _, .var name, _, _, _ => OpenExpr.Same.refl (.var name)
  | _, _, _, _, .unary rule child, _, _, same => OpenExpr.Same.unary rule (child.reindex_equivalent same)
  | _, _, _, _, .binary rule left right, _, _, same =>
    OpenExpr.Same.binary rule (left.reindex_equivalent same) (right.reindex_equivalent same)
  | _, family, _, _, .compose base cap wall, _, _, same =>
    OpenExpr.Same.compose (rename_equivalent family.context base same.lift)
      (cap.reindex_equivalent same) (wall.reindex_equivalent same)
  | _, family, _, _, .system base branches, _, _, same =>
    OpenExpr.Same.system (rename_equivalent family.context base same) (branches.reindex_equivalent same)
  | _, _, _, _, .cut arg body, _, _, same =>
    OpenExpr.Same.cut (arg.reindex_equivalent same) (body.reindex_equivalent same)

theorem OpenLines.reindex_equivalent : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (wall : OpenLines Γ family d) → {first next : CubeSub d e} → CubeEquivalent first next →
    (wall.reindex first).Same (wall.reindex next)
  | _, _, _, _, .nil, _, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, .cons guard line rest, _, _, same =>
    OpenLines.Same.cons (extent_equivalent guard same) (line.reindex_equivalent same.lift)
      (rest.reindex_equivalent same)

theorem OpenPoints.reindex_equivalent : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → {first next : CubeSub d e} → CubeEquivalent first next →
    (points.reindex first).Same (points.reindex next)
  | _, _, _, _, .nil, _, _, _ => fun _ {_} _ => .some .nil
  | _, _, _, _, .cons guard body rest, _, _, same =>
    OpenPoints.Same.cons (extent_equivalent guard same) (body.reindex_equivalent same)
      (rest.reindex_equivalent same)

end

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

namespace NatCubical.Glue.Sections.OpenPiAbstraction

open BoundSides (CubeSub)
open ComposedKanInference (Binary Family PiPresentation Term Unary)
open ComposedKanInference.NestedSystems (CheckedTerm Expr certify)
open ComposedKanInference.NestedSystems.OpenPrograms (Environment OpenExpr certify_code related_members)
open OpenDependentResult (Motive)
open ComposedKanInference.NativeNat (family zero)
open ReadyCuts (Process)

variable {domain : Family} {motive : Motive domain} {Γ : List Family} {d e f : Nat}

/-- A written binder carries an ordinary recursive body and its
actual base. It is independent of any ambient dictionary of function codes. -/
structure Source (motive : Motive domain) (Γ : List Family) (d : Nat) where
  site : domain.context.Code d
  body : OpenExpr (domain :: Γ) motive.family d

namespace Source

variable (source : Source motive Γ d)

abbrev Fits (sub : CubeSub d e) (arg : domain.At e) : Prop :=
  domain.type.family.projection.apply arg = domain.context.family.restrict (domain.context.denote source.site) sub

def bind (_source : Source motive Γ d) (env : Environment Γ d) (sub : CubeSub d e) (argument : domain.Code e) : Environment (domain :: Γ) e :=
  Environment.extend (env.reindex sub) (.ordinary (.given argument))

def inferBody (env : Environment Γ d) (sub : CubeSub d e) (argument : domain.Code e) : Option (motive.family.Code e) :=
  (source.body.reindex sub).inferAt (source.bind env sub argument) CubeSub.identity

private theorem given_read (arg : domain.Code e) (sub : CubeSub e f) :
    ((.ordinary (.given arg) : Expr domain e).inferAt sub).map domain.codes.denote =
      some (domain.restrict (domain.codes.denote arg) sub) :=
  congrArg some (domain.codes.rename_denote arg sub)

theorem inferBody_recode (env : Environment Γ d) (sub : CubeSub d e) {first next : domain.Code e}
    (same : domain.codes.denote first = domain.codes.denote next) :
    (source.inferBody env sub first).map motive.codes.denote =
      (source.inferBody env sub next).map motive.codes.denote := by
  refine (source.body.reindex sub).inferAt_environment (left := source.bind env sub first)
    (right := source.bind env sub next) ?_ CubeSub.identity
  intro family name f probe
  cases name with
  | here =>
    change ((.ordinary (.given first) : Expr domain e).inferAt probe).map domain.codes.denote =
      ((.ordinary (.given next) : Expr domain e).inferAt probe).map domain.codes.denote
    rw [given_read, given_read, same]
  | there _ => rfl

private theorem environment_composite (env : Environment Γ d) (sub : CubeSub d e) (next : CubeSub e f)
    (argument : domain.Code e) :
    Environment.Along (source.bind env sub argument)
      (source.bind env (sub.thenDo next) (domain.codes.rename argument next)) next := by
  intro family name g probe
  cases name with
  | here =>
    change ((.ordinary (.given (domain.codes.rename argument next)) : Expr domain f).inferAt probe).map _ =
      ((.ordinary (.given argument) : Expr domain e).inferAt (next.thenDo probe)).map _
    rw [given_read, given_read, domain.codes.rename_denote]
    exact congrArg some (domain.type.family.total.compose _ _ _)
  | there prior =>
    change (((env prior).reindex (sub.thenDo next)).inferAt probe).map family.codes.denote =
      (((env prior).reindex sub).inferAt (next.thenDo probe)).map family.codes.denote
    rw [Expr.inferAt_after_reindex, Expr.inferAt_after_reindex, cube_compose]

private theorem inferBody_after (env : Environment Γ d) (sub : CubeSub d e) (next : CubeSub e f)
    (argument : domain.Code e) :
    (source.inferBody env (sub.thenDo next) (domain.codes.rename argument next)).map motive.codes.denote =
      ((source.body.reindex sub).inferAt (source.bind env sub argument) next).map motive.codes.denote := by
  let extended : Environment (domain :: Γ) f := source.bind env (sub.thenDo next) (domain.codes.rename argument next)
  have twice := (source.body.reindex_compose sub next).observe extended (CubeSub.identity : CubeSub f f)
  have after : (((source.body.reindex sub).reindex next).inferAt extended CubeSub.identity).map motive.codes.denote =
      ((source.body.reindex sub).inferAt (source.bind env sub argument) (next.thenDo CubeSub.identity)).map
        motive.codes.denote := by
    simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using
      related_members ((source.body.reindex sub).instantiate_after_reindex
        (CubeSub.identity : CubeSub f f) (source.environment_composite env sub next argument))
  rw [cube_right_identity] at after
  exact twice.symm.trans after

theorem inferBody_pull (env : Environment Γ d) (sub : CubeSub d e) (next : CubeSub e f)
    {argument : domain.Code e} {result : motive.family.Code e}
    (accepted : source.inferBody env sub argument = some result) :
    (source.inferBody env (sub.thenDo next) (domain.codes.rename argument next)).map motive.codes.denote =
      some (motive.family.restrict (motive.codes.denote result) next) := by
  obtain ⟨candidate, read, exactMember⟩ :=
    (source.body.reindex sub).inferAt_stable (source.bind env sub argument) CubeSub.identity next accepted
  rw [cube_left_identity] at read
  rw [source.inferBody_after, read, Option.map_some, exactMember]

theorem inferBody_equivalent (env : Environment Γ d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) (argument : domain.Code e) :
    (source.inferBody env first argument).map motive.codes.denote =
      (source.inferBody env next argument).map motive.codes.denote := by
  have environments : Environment.Same (source.bind env first argument) (source.bind env next argument) := by
    intro family name f probe
    cases name with
    | here => rfl
    | there prior =>
      change (((env prior).reindex first).inferAt probe).map family.codes.denote =
        (((env prior).reindex next).inferAt probe).map family.codes.denote
      rw [Expr.inferAt_after_reindex, Expr.inferAt_after_reindex]
      exact (env prior).inferAt_equivalent (same.after probe)
  exact ((source.body.reindex first).inferAt_environment environments CubeSub.identity).trans
    ((source.body.reindex_equivalent same).observe (source.bind env next argument) CubeSub.identity)

/-- This is the premise of dependent introduction on coded arguments.
The output must lie over the value actually assigned to the bound variable. -/
def Typed (env : Environment Γ d) : Prop :=
  ∀ {e} (sub : CubeSub d e) (argument : domain.Code e),
    source.Fits sub (domain.codes.denote argument) →
      ∃ result, source.inferBody env sub argument = some result ∧
        motive.type.family.projection.apply (motive.codes.denote result) = domain.codes.denote argument

abbrev Covered (domain : Family) : Prop :=
  ∀ {e} (actual : domain.At e), ∃ code : domain.Code e, domain.codes.denote code = actual

def onCode (typed : source.Typed env) (sub : CubeSub d e) (argument : domain.Code e)
    (fits : source.Fits sub (domain.codes.denote argument)) : motive.family.Code e :=
  (source.inferBody env sub argument).get (Option.isSome_iff_exists.mpr (by
    obtain ⟨result, accepted, _⟩ := typed sub argument fits
    exact ⟨result, accepted⟩))

theorem onCode_infer (typed : source.Typed env) (sub : CubeSub d e) (argument : domain.Code e)
    (fits : source.Fits sub (domain.codes.denote argument)) :
    source.inferBody env sub argument = some (source.onCode typed sub argument fits) :=
  (Option.some_get _).symm

theorem onCode_index (typed : source.Typed env) (sub : CubeSub d e) (argument : domain.Code e)
    (fits : source.Fits sub (domain.codes.denote argument)) :
    motive.type.family.projection.apply (motive.codes.denote (source.onCode typed sub argument fits)) =
      domain.codes.denote argument := by
  obtain ⟨result, accepted, index⟩ := typed sub argument fits
  exact (congrArg (fun code => motive.type.family.projection.apply (motive.codes.denote code))
    (Option.some.inj ((source.onCode_infer typed sub argument fits).symm.trans accepted))).trans index

private noncomputable def evaluation (covered : Covered domain) (typed : source.Typed env)
    (sub : CubeSub d e) (argument : domain.At e) (fits : source.Fits sub argument) : motive.family.At e :=
  let selected := Classical.choose (covered argument)
  let same := Classical.choose_spec (covered argument)
  motive.codes.denote (source.onCode typed sub selected (same.symm ▸ fits))

private theorem evaluate_written (covered : Covered domain) (typed : source.Typed env)
    (sub : CubeSub d e) (argument : domain.At e) (fits : source.Fits sub argument)
    (code : domain.Code e) (same : domain.codes.denote code = argument)
    {out : motive.family.Code e} (written : source.inferBody env sub code = some out) :
    source.evaluation covered typed sub argument fits = motive.codes.denote out := by
  let selected := Classical.choose (covered argument)
  let exactMember := Classical.choose_spec (covered argument)
  have operandEq : domain.codes.denote selected = domain.codes.denote code := exactMember.trans same.symm
  have bodies := source.inferBody_recode env sub operandEq
  rw [source.onCode_infer typed sub selected (exactMember.symm ▸ fits), written, Option.map_some, Option.map_some] at bodies
  exact Option.some.inj bodies

/-- Interpret the written binder as a full dependent-product section
when the domain language covers the actual arguments. The runtime
application below still uses only the supplied argument code. -/
noncomputable def semanticSection (covered : Covered domain) (typed : source.Typed env) :
    DependentProduct.Section domain.type.family.projection motive.type.family.projection
      (domain.context.denote source.site) where
  apply := source.evaluation covered typed
  atArgument sub arg fits := by
    let code := Classical.choose (covered arg)
    let same := Classical.choose_spec (covered arg)
    exact (source.onCode_index typed sub code (same.symm ▸ fits)).trans same
  natural pre arg atArg next atNext := by
    let code := Classical.choose (covered arg)
    let same := Classical.choose_spec (covered arg)
    let accepted := source.onCode_infer typed pre code (same.symm ▸ atArg)
    let renamed := domain.codes.rename code next
    let renameEq := (domain.codes.rename_denote code next).trans (congrArg (fun value => domain.restrict value next) same)
    let found := source.onCode_infer typed (pre.thenDo next) renamed (renameEq.symm ▸ atNext)
    have pulled := source.inferBody_pull env pre next accepted
    rw [found, Option.map_some] at pulled
    exact (source.evaluate_written covered typed (pre.thenDo next) _ atNext renamed renameEq found).trans
      (Option.some.inj pulled) |>.symm
  congruent same arg atFirst atNext := by
    let code := Classical.choose (covered arg)
    let exactMember := Classical.choose_spec (covered arg)
    have eq := source.inferBody_equivalent env same code
    rw [source.onCode_infer typed _ code (exactMember.symm ▸ atFirst),
      source.onCode_infer typed _ code (exactMember.symm ▸ atNext), Option.map_some, Option.map_some] at eq
    exact Option.some.inj eq

noncomputable def member (covered : Covered domain) (typed : source.Typed env) :
    (domain.type.pi motive.type).family.total.At d :=
  ⟨domain.context.denote source.site, source.semanticSection covered typed⟩

theorem beta (covered : Covered domain) (typed : source.Typed env)
    (sub : CubeSub d e) (arg : domain.Code e) (fits : source.Fits sub (domain.codes.denote arg))
    {result : motive.family.Code e} (accepted : source.inferBody env sub arg = some result) :
    (source.member covered typed).2.apply sub (domain.codes.denote arg) fits = motive.codes.denote result :=
  source.evaluate_written covered typed sub _ fits arg rfl accepted

private abbrev ContextToken := ComposedKanInference.NativeNat.family domain.context

private def guard : Binary domain (ContextToken (domain := domain)) domain where
  valid argument token := domain.type.family.projection.apply argument = token.1
  check argument token := domain.context.equal (domain.codes.encode argument) token.1
  check_iff argument token := by
    change domain.context.equal (domain.codes.encode argument) token.1 = true ↔
      domain.type.family.projection.apply (domain.codes.denote argument) = domain.context.denote token.1
    rw [domain.context.equal_iff, domain.codes.sound]
  evaluate argument _ _ := argument
  code argument _ _ := argument
  sound _ _ _ := rfl
  valid_restrict {_ _ argument _} ready sub :=
    (domain.type.family.projection.natural argument sub).symm.trans
      (congrArg (fun site => domain.context.family.restrict site sub) ready)
  natural _ _ := rfl

private def guardArg (argument : OpenExpr Γ domain d) : OpenExpr Γ domain d :=
  .binary guard argument (.closed (.ordinary (.given (zero (context := domain.context) source.site))))

/-- A call first checks the binder's fibre, then executes the ordinary
principal cut. The inserted context token only witnesses the base. -/
def application (argument : OpenExpr Γ domain d) : OpenExpr Γ motive.family d :=
  .cut (source.guardArg argument) source.body

private theorem guard_infer (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.guardArg argument).inferAt env sub =
      (argument.inferAt env sub).filter
        (fun code => domain.context.equal (domain.codes.encode code) (domain.context.rename source.site sub)) := by
  unfold guardArg OpenExpr.inferAt Expr.inferAt
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases seen : (argument.instantiate env).elaborate sub with
  | none => rfl
  | some child =>
    let token : (ContextToken (domain := domain)).Code e := (domain.context.rename source.site sub, 0)
    change ((certify (.given (family := ContextToken) token)).bind
      (fun read => certify (.binary guard child.program read.program))).map CheckedTerm.code =
      (some child.code).filter _
    rw [certify_code (show (Term.given (family := ContextToken) token).inferCode = some token from rfl)]
    simp only [Option.bind_some, Option.filter_some]
    let body : Term domain e := .binary guard child.program (.given token)
    have code : body.inferCode =
        if domain.context.equal (domain.codes.encode child.code) (domain.context.rename source.site sub)
          then some child.code else none := by
      simp only [body, Term.inferCode, child.accepted, Option.bind_eq_bind, Option.bind_some]
      change (if fit : domain.context.equal (domain.codes.encode child.code) (domain.context.rename source.site sub) = true
          then some child.code else none) =
        (if domain.context.equal (domain.codes.encode child.code) (domain.context.rename source.site sub)
          then some child.code else none)
      split <;> rfl
    change (certify body).map CheckedTerm.code = _
    cases passes : domain.context.equal (domain.codes.encode child.code) (domain.context.rename source.site sub)
    · have rejected : body.inferCode = none := by rw [code, passes]; rfl
      have lost : certify body = none := by
        unfold certify
        split
        · rfl
        · rename_i reached present
          rw [rejected] at present
          contradiction
      rw [lost]
      rfl
    · have accepted : body.inferCode = some child.code := by rw [code, passes]; rfl
      rw [certify_code accepted]
      rfl

theorem argument_check (sub : CubeSub d e) (arg : domain.Code e) :
    domain.context.equal (domain.codes.encode arg) (domain.context.rename source.site sub) = true ↔
      source.Fits sub (domain.codes.denote arg) := by
  rw [domain.context.equal_iff, domain.codes.sound, domain.context.rename_denote]

/-- The actual declaration of the bound variable comes from the
checked argument. Its signed restrictions supply the body environment. -/
theorem application_infer (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    ((source.application argument).inferAt env sub).map motive.codes.denote =
      (((argument.inferAt env sub).filter
        (fun code => domain.context.equal (domain.codes.encode code) (domain.context.rename source.site sub))).bind
          (source.inferBody env sub)).map motive.codes.denote := by
  rw [application, OpenExpr.cut_infer, ← source.guard_infer]
  cases read : (source.guardArg argument).inferAt env sub with
  | none => rfl
  | some code =>
    let extended : Environment (domain :: Γ) d := Environment.extend env ((source.guardArg argument).instantiate env)
    have links : Environment.Along extended (source.bind env sub code) sub := by
      intro family name f probe
      cases name with
      | here =>
        obtain ⟨fresh, found, exactArg⟩ := (source.guardArg argument).inferAt_stable env sub probe read
        change ((.ordinary (.given code) : Expr domain e).inferAt probe).map domain.codes.denote =
          ((source.guardArg argument).inferAt env (sub.thenDo probe)).map domain.codes.denote
        rw [given_read, found, Option.map_some, exactArg]
      | there prior => exact env.along_reindex sub prior probe
    have same : (source.inferBody env sub code).map motive.codes.denote =
        (source.body.inferAt extended (sub.thenDo CubeSub.identity)).map motive.codes.denote := by
      simpa only [inferBody, OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using
        related_members (source.body.instantiate_after_reindex CubeSub.identity links)
    rw [cube_right_identity] at same
    exact same.symm

theorem application_rejected (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e)
    (outside : ∀ code, argument.inferAt env sub = some code → ¬ source.Fits sub (domain.codes.denote code)) :
    ((source.application argument).execution env sub).run = none := by
  rw [Process.run_exact, OpenExpr.execution_exact, source.application_infer]
  cases seen : argument.inferAt env sub with
  | none => rfl
  | some code =>
    have reject := fun ok => outside code seen ((source.argument_check sub code).mp ok)
    rw [Option.filter_some, ite_eq_right reject]
    rfl

theorem application_beta (covered : Covered domain) (typed : source.Typed env)
    (argument : OpenExpr Γ domain d) (sub : CubeSub d e) {code : domain.Code e}
    (observed : argument.inferAt env sub = some code) (fits : source.Fits sub (domain.codes.denote code)) :
    ((source.application argument).execution env sub).run =
      some ((source.member covered typed).2.apply sub (domain.codes.denote code) fits) := by
  rw [Process.run_exact, OpenExpr.execution_exact, source.application_infer, observed, Option.filter_some,
    ite_eq_left ((source.argument_check sub code).mpr fits), Option.bind_some]
  have read := source.onCode_infer typed sub code fits
  rw [source.beta covered typed sub code fits read, read]
  rfl

def reindex (sub : CubeSub d e) : Source motive Γ e :=
  ⟨domain.context.rename source.site sub, source.body.reindex sub⟩

theorem inferBody_reindex (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    (argument : domain.Code f) :
    ((source.reindex sub).inferBody (env.reindex sub) probe argument).map motive.codes.denote =
      (source.inferBody env (sub.thenDo probe) argument).map motive.codes.denote := by
  let target : Environment (domain :: Γ) f := source.bind env (sub.thenDo probe) argument
  have links : Environment.Same ((source.reindex sub).bind (env.reindex sub) probe argument) target := by
    intro family name g next
    cases name with
    | here => rfl
    | there prior =>
      change ((((env prior).reindex sub).reindex probe).inferAt next).map family.codes.denote =
        (((env prior).reindex (sub.thenDo probe)).inferAt next).map family.codes.denote
      rw [Expr.inferAt_after_reindex, Expr.inferAt_after_reindex, Expr.inferAt_after_reindex, cube_compose]
  exact (((source.body.reindex sub).reindex probe).inferAt_environment links CubeSub.identity).trans
    ((source.body.reindex_compose sub probe).observe target CubeSub.identity)

private theorem site_restrict (sub : CubeSub d e) :
    domain.context.denote (source.reindex sub).site =
      domain.context.family.restrict (domain.context.denote source.site) sub :=
  domain.context.rename_denote source.site sub

theorem typed_reindex (typed : source.Typed env) (sub : CubeSub d e) :
    (source.reindex sub).Typed (env.reindex sub) := by
  intro f probe arg fits
  have over : source.Fits (sub.thenDo probe) (domain.codes.denote arg) := by
    have doRestriction := (congrArg (fun parameter => domain.context.family.restrict parameter probe)
      (source.site_restrict sub)).trans (domain.context.family.compose _ _ _)
    exact fits.trans doRestriction
  obtain ⟨result, found, overArg⟩ := typed (sub.thenDo probe) arg over
  have reads := source.inferBody_reindex env sub probe arg
  rw [found, Option.map_some] at reads
  obtain ⟨candidate, read, same⟩ := Option.map_eq_some_iff.mp reads
  exact ⟨candidate, read, (congrArg motive.type.family.projection.apply same).trans overArg⟩

/-- Introduction is strictly natural as a semantic dependent member.
The recomputed typing premise is derived by the ordinary source
reindexing theorem at each actual generalized argument. -/
theorem member_reindex (covered : Covered domain) (typed : source.Typed env) (sub : CubeSub d e) :
    (domain.type.pi motive.type).family.total.restrict (source.member covered typed) sub =
      (source.reindex sub).member covered (source.typed_reindex typed sub) := by
  have same := (source.site_restrict sub).symm
  apply Sigma.ext same
  apply DependentProduct.Section.dependent_ext same
  intro f probe actual oldFit nextFit
  let moved := source.reindex sub
  let chosen := Classical.choose (covered actual)
  let named := Classical.choose_spec (covered actual)
  let movedTyped : moved.Typed (env.reindex sub) := source.typed_reindex typed sub
  have now : moved.Fits probe (domain.codes.denote chosen) := named.symm ▸ nextFit
  let result := moved.onCode movedTyped probe chosen now
  have found : moved.inferBody (env.reindex sub) probe chosen = some result :=
    moved.onCode_infer movedTyped probe chosen now
  have comparisons := source.inferBody_reindex env sub probe chosen
  rw [found, Option.map_some] at comparisons
  obtain ⟨previous, oldRead, sameValue⟩ := Option.map_eq_some_iff.mp comparisons.symm
  have before : source.Fits (sub.thenDo probe) actual :=
    oldFit.trans (domain.context.family.compose _ _ _)
  exact (source.evaluate_written covered typed (sub.thenDo probe) actual before chosen named oldRead).trans
    (sameValue.trans (moved.evaluate_written covered movedTyped probe actual nextFit chosen named found).symm)

theorem application_reindex (argument : OpenExpr Γ domain d) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    (((source.reindex sub).application (argument.reindex sub)).execution (env.reindex sub) probe).run =
      ((source.application argument).execution env (sub.thenDo probe)).run := by
  exact (source.application argument).execution_reindex env sub probe

theorem application_normal (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    let term := (FaithfulCodeQuotient.SourceQuotient.present (source.application argument)).normalizeWithFusion
    (term.inferAt env sub).map (FaithfulCodeQuotient.family motive.family).codes.denote =
      ((source.application argument).execution env sub).run := by
  dsimp only
  rw [FaithfulCodeQuotient.SourceQuotient.normalizeWithFusion_inferAt,
    FaithfulCodeQuotient.SourceQuotient.inferAt_present, Process.run_exact, OpenExpr.execution_exact]
  exact Option.map_map _ _ _

/-- A family-changing ordinary rule over the argument automatically
supplies the dependent-introduction premise. -/
def ofUnary (site : domain.context.Code d) (rule : Unary domain motive.family) : Source motive Γ d :=
  ⟨site, .unary rule (.var .here)⟩

theorem ofUnary_typed (site : domain.context.Code d) (rule : Unary domain motive.family)
    (over : ∀ {e} (arg : domain.At e), motive.type.family.projection.apply (rule.value.apply arg) = arg)
    (env : Environment Γ d) : (ofUnary site rule).Typed env := by
  intro e sub arg _
  let input := domain.codes.rename arg (CubeSub.identity : CubeSub e e)
  refine ⟨rule.code input, ?_, ?_⟩
  · change (OpenExpr.unary rule (.var .here)).inferAt
        ((ofUnary site rule : Source motive Γ d).bind env sub arg) CubeSub.identity = _
    rw [OpenExpr.inferAt_unary]
    rfl
  · exact (congrArg motive.type.family.projection.apply (rule.sound input)).trans
      ((over _).trans ((domain.codes.rename_denote arg CubeSub.identity).trans (domain.type.family.total.identity _)))

end Source

namespace NatExample

open AnnotatedJudgementCheck (terminalLanguage)
open ComposedKanInference.NativeNat (successor)

private abbrev naturals := ComposedKanInference.NativeNat.family terminalLanguage
private abbrev payloads := ComposedKanInference.NativeNat.family naturals.codes.language

private abbrev target : Motive naturals :=
  ⟨payloads.type, payloads.formation, payloads.codes, payloads.kernel⟩

private abbrev liftSuccessor : Unary naturals target.family where
  value := ⟨fun x => ⟨x, x.2 + 1⟩, fun _ _ => rfl⟩
  code x := (x, x.2 + 1)
  sound _ := rfl

private abbrev introduce (d : Nat) : Source target [] d :=
  Source.ofUnary () liftSuccessor

private def empty : Environment [] d := fun {_} name => nomatch name

theorem extends_infinite_body (n : Nat) (sub : CubeSub d e) :
    ((introduce d).application (.unary (successor terminalLanguage)
      (.closed (.ordinary (.given ((), n)))))).inferAt empty sub = some (((), n+1), n+2) := rfl

theorem generalized_infinite_beta (sub : CubeSub d e) (n : Nat) :
    let typed : (introduce d).Typed (empty : Environment [] d) :=
      Source.ofUnary_typed (Γ := []) (d := d) () liftSuccessor (fun _ => rfl) empty
    let covered : Source.Covered naturals := fun member => ⟨((), member.2), Sigma.ext (Unit.ext _ _) HEq.rfl⟩
    ((introduce d).member covered typed).2.apply sub (⟨(), n⟩ : naturals.At e) (Unit.ext _ _) =
      target.codes.denote (((), n), n+1) := by
  dsimp only
  refine (introduce d).beta (env := empty) _ _ sub ((), n) (Unit.ext _ _) (result := (((), n), n+1)) ?_
  rfl

section Obstruction

open RecursiveKanJudgements (Codes Kernel)

private abbrev productType := naturals.type.pi target.type

private def constantZero : productType.family.total.At d :=
  ⟨(), {
    apply := fun _ arg _ => ⟨arg, 0⟩
    atArgument := fun _ _ _ => rfl
    natural := fun _ _ _ _ _ => rfl
    congruent := fun _ _ _ _ => rfl }⟩

private theorem constantZero_restrict (sub : CubeSub d e) :
    productType.family.total.restrict (constantZero (d := d)) sub = (constantZero (d := e)) := by
  apply Sigma.ext (Unit.ext _ _)
  exact DependentProduct.Section.dependent_ext (Unit.ext _ _) (fun _ _ _ _ => rfl)

private def onlyZero : Codes terminalLanguage productType where
  Code _ := Unit
  denote _ := constantZero
  rename _ _ := ()
  rename_denote _ sub := (constantZero_restrict sub).symm
  equal _ _ := true
  equal_iff _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  encode _ := ()
  sound _ := rfl

private theorem composeConstantZero (box : Box productType.family.projection d)
    (allowed : Cofibrations.original.allows box.extent) (cap : box.cap = constantZero) :
    (constantZero (d := d)) = productType.kan.compose box allowed := by
  let chosen := productType.kan.compose box allowed
  have site : (constantZero (d := d)).1 = chosen.1 := Unit.ext _ _
  apply Sigma.ext site
  apply DependentProduct.Section.dependent_ext site
  intro e sub arg atLeft atRight
  have sameIndex : arg = (chosen.2.apply sub arg atRight).1 :=
    (chosen.2.atArgument sub arg atRight).symm
  apply Sigma.ext sameIndex
  apply heq_of_eq
  let localBox := box.pull sub
  let inBox : naturals.type.family.projection.apply arg = localBox.upper := Unit.ext _ _
  let line := DependentProduct.argumentLine naturals.type.kan localBox arg inBox
  let lineAt := naturals.type.kan.lineBackwardFill_at localBox.parameter arg inBox
  let lower := naturals.restrict line (CubeSub.close false)
  have atLower : naturals.type.family.projection.apply lower = localBox.cap.1 := Unit.ext _ _
  change 0 = (DependentProduct.evaluate localBox.cap lower atLower).2
  have exactCap : localBox.cap = constantZero :=
    (congrArg (fun member => productType.family.total.restrict member sub) cap).trans (constantZero_restrict sub)
  exact (congrArg Sigma.snd (DependentProduct.evaluate_eq exactCap rfl atLower (Unit.ext _ _))).symm

private def onlyZeroKernel : Kernel onlyZero where
  result _ _ := ()
  result_exact raw valid := by
    let checked := raw.certify onlyZero.projection ((raw.check_iff _).mpr valid)
    exact composeConstantZero checked.box checked.allowed checked.cap_exact

/-- This legal effective presentation contains one product code,
has a sound native application rule, and supports all its Kan boxes. -/
def incompletePresentation : PiPresentation naturals where
  codomain := target.type
  formation := target.formation
  outputs := target.codes
  outputKernel := target.kernel
  functions := onlyZero
  functionKernel := onlyZeroKernel
  application _ arg _ := (arg, 0)
  application_sound _ _ _ := rfl

/-- Even over an argument language covering the entire infinite domain,
arbitrary registered product presentations need not reify a typed body.
The two semantic functions are separated by their application at zero. -/
theorem no_function_code_for_successor (d : Nat) :
    let typed : (introduce d).Typed (empty : Environment [] d) :=
      Source.ofUnary_typed (Γ := []) (d := d) () liftSuccessor (fun _ => rfl) empty
    let covered : Source.Covered naturals := fun member => ⟨((), member.2), Sigma.ext (Unit.ext _ _) HEq.rfl⟩
    ¬ ∃ code : incompletePresentation.functions.Code d,
      incompletePresentation.functions.denote code = (introduce d).member covered typed := by
  dsimp only
  rintro ⟨candidate, same⟩
  change constantZero = _ at same
  have observed := DependentProduct.evaluate_eq same (rfl : (⟨(), 0⟩ : naturals.At d) = _)
    (Unit.ext _ _) (Unit.ext _ _)
  let here : CubeSub d d := CubeSub.identity
  have body := generalized_infinite_beta here 0
  change (⟨(⟨(), 0⟩ : naturals.At d), 0⟩ : target.family.At d) =
    ((introduce d).member _ _).2.apply here ⟨(), 0⟩ _ at observed
  rw [body] at observed
  exact Nat.zero_ne_one (congrArg Sigma.snd observed)

end Obstruction

end NatExample

namespace SignedExample

open AnnotatedJudgementCheck (intervalLanguage)
open BoundSides (Dimension)

private abbrev inputs := ComposedKanInference.NativeNat.family intervalLanguage
private abbrev payloads := ComposedKanInference.NativeNat.family inputs.codes.language

private abbrev target : Motive inputs :=
  ⟨payloads.type, payloads.formation, payloads.codes, payloads.kernel⟩

private def keepIndex : Unary inputs target.family where
  value := ⟨fun x => ⟨x, x.2+1⟩, fun _ _ => rfl⟩
  code x := (x, x.2+1)
  sound _ := rfl

private def positive : Dimension 1 := .literal 0 true
private def negative : Dimension 1 := .literal 0 false
private def reversal : CubeSub 1 1 := fun i => .literal i false

private def body : Source target [] 1 := Source.ofUnary positive keepIndex

private def empty : Environment [] d := fun {_} name => nomatch name
private def operand (site : Dimension 1) : OpenExpr [] inputs 1 := .closed (.ordinary (.given (site, 5)))

theorem wrong_signed_fibre_rejected :
    ((body.application (operand negative)).inferAt empty CubeSub.identity) = none := rfl

theorem actual_fibre_after_reversal :
    let moved := body.reindex reversal
    let reversedArg := (operand positive).reindex reversal
    ((moved.application reversedArg).inferAt empty CubeSub.identity) = some ((negative, 5), 6) := rfl

end SignedExample

end NatCubical.Glue.Sections.OpenPiAbstraction
