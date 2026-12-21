import CubicalOpenDependentTelescope

namespace NatCubical.Glue.Sections.FiniteOpenDependentTelescope

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems (CheckedTerm Expr)
open ComposedKanInference.NestedSystems.OpenPrograms
  (OpenExpr Environment canonicalSchedule related_members)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (capture capture_infer graph)
open OpenDependentResult (Motive Result pairAt pairAt_iff pair_data land)
open ReadyCuts (Process)

/-- A finite dependent telescope. Each next motive is formed over the
whole current value, and each body can read all older ordinary variables. -/
inductive Plan : List Family → Family → Nat → Nat → Type 1
  | done {Γ : List Family} {domain : Family} {d : Nat} : Plan Γ domain d 0
  | next {Γ : List Family} {domain : Family} {d n : Nat}
      (motive : Motive domain) (body : OpenExpr (domain :: Γ) motive.family d)
      (tail : Plan (domain :: Γ) motive.family d n) : Plan Γ domain d (n+1)

/-- The trace of each stage is indexed by the actual previous member,
rather than by its syntax, a grade, or a chosen representative code. -/
inductive Trace : {Γ : List Family} → {domain : Family} → {d n : Nat} →
    Plan Γ domain d n → (e : Nat) → domain.At e → Type 1
  | done {Γ : List Family} {domain : Family} {d e : Nat} {argument : domain.At e} :
      Trace (.done (Γ := Γ) (d := d)) e argument
  | next {Γ : List Family} {domain : Family} {d n e : Nat} {argument : domain.At e}
      {motive : Motive domain} {body : OpenExpr (domain :: Γ) motive.family d}
      {tail : Plan (domain :: Γ) motive.family d n}
      (result : Result motive e) (connected : result.argument.val = argument)
      (rest : Trace tail e result.project) : Trace (.next motive body tail) e argument

structure Output {Γ : List Family} {domain : Family} {d n : Nat} (plan : Plan Γ domain d n) (e : Nat) where
  code : domain.Code e
  stored : Motive.Stored code
  tail : Trace plan e stored.val

def checkedResult {domain : Family} {motive : Motive domain} (result : Result motive e) :
    CheckedTerm motive.family e :=
  ⟨.known ⟨result.payload, .ready (.atom ⟨result.project, result.back⟩)⟩, result.payload, rfl⟩

def storedResult {domain : Family} {motive : Motive domain} (result : Result motive e) :
    Motive.Stored (checkedResult result).code :=
  ⟨result.project, result.back⟩

def attach {domain : Family} (motive : Motive domain)
    (arg : CheckedTerm domain e) (stored : Motive.Stored arg.code) (body : CheckedTerm motive.family e) :
    Process.{0,0} (Option {result : Result motive e // result.argument.val = stored.val}) :=
  if accepted : (pairAt motive arg stored body).isSome = true then
    let code := (pairAt motive arg stored body).get accepted
    let read := pair_data motive arg stored body (Option.some_get accepted).symm
    .visit (graph body) fun value => .done (some ⟨land motive arg stored body code read.1 read.2 value, rfl⟩)
  else .done none

/-- Lower each successive body only after the actual previous read.
The stored value in the environment has no copy of its old graph. -/
def executeAfter : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    (plan : Plan Γ domain d n) → CubeSub d e → Environment Γ e →
    (arg : CheckedTerm domain e) → (stored : Motive.Stored arg.code) →
    Process.{1,0} (Option (Trace plan e stored.val))
  | _, _, _, _, _, .done, _, _, _, _ => .done (some .done)
  | Γ, domain, _, _, e, .next motive body tail, sub, env, arg, stored =>
    let extended : Environment (domain :: Γ) e := Environment.extend env (capture arg stored)
    (body.process sub extended).checkedBind fun checked =>
      (attach motive arg stored checked).checkedBind fun result =>
        (executeAfter tail sub extended (checkedResult result.val) (storedResult result.val)).checkedBind fun rest =>
          .done (some (.next result.val result.property rest))

def execute {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{1,0} (Option (Output plan e)) :=
  let current : Environment Γ e := Environment.reindex env sub
  (argument.process sub current).checkedBind fun checked =>
    .visit (graph checked) fun stored =>
      (executeAfter plan sub current checked stored).checkedBind fun tail =>
        .done (some ⟨checked.code, stored, tail⟩)

def Values : {Γ : List Family} → {domain : Family} → {d n : Nat} → Plan Γ domain d n → Nat → Type
  | _, _, _, _, .done, _ => Unit
  | _, _, _, _, .next motive _ tail, e => motive.family.At e × Values tail e

def Trace.read : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    {plan : Plan Γ domain d n} → {value : domain.At e} → Trace plan e value → Values plan e
  | _, _, _, _, _, _, _, .done => ()
  | _, _, _, _, _, _, _, .next result _ tail => (result.project, read tail)

def Output.read {Γ : List Family} {domain : Family} {d n e : Nat} {plan : Plan Γ domain d n}
    (result : Output plan e) : domain.At e × Values plan e :=
  (result.stored.val, result.tail.read)

private def indexTest {domain : Family} (motive : Motive domain) (arg : domain.Code e)
    (next : motive.family.Code e) : Bool :=
  domain.codes.language.equal (motive.codes.encode next) arg

private theorem indexTest_iff {domain : Family} (motive : Motive domain) (arg : domain.Code e)
    (next : motive.family.Code e) :
    indexTest motive arg next = true ↔
      motive.type.family.projection.apply (motive.codes.denote next) = domain.codes.denote arg := by
  rw [indexTest, domain.codes.language.equal_iff, motive.codes.sound]

/-- The literal nested substitutions and the fibre check at each
successive binder. -/
def principalAfter : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    (plan : Plan Γ domain d n) → Expr domain d → Environment Γ d → CubeSub d e →
    domain.Code e → Option (Values plan e)
  | _, _, _, _, _, .done, _, _, _, _ => some ()
  | Γ, domain, d, _, _, .next motive body tail, arg, env, sub, code => do
    let extended : Environment (domain :: Γ) d := Environment.extend env arg
    let next := body.instantiate extended
    let written ← next.inferAt sub
    if indexTest motive code written then
      (principalAfter tail next extended sub written).map fun values => (motive.codes.denote written, values)
    else none

def principal {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (domain.At e × Values plan e) := do
  let code ← argument.inferAt env sub
  (principalAfter plan (argument.instantiate env) env sub code).map fun values => (domain.codes.denote code, values)


private theorem attach_read {domain : Family} (motive : Motive domain) (arg : CheckedTerm domain e)
    (stored : Motive.Stored arg.code) (body : CheckedTerm motive.family e) :
    (attach motive arg stored body).result.map (fun value => value.val.payload) =
      if indexTest motive arg.code body.code then some body.code else none := by
  unfold attach
  by_cases ok : (pairAt motive arg stored body).isSome = true
  · have atName : indexTest motive arg.code body.code = true := (indexTest_iff motive _ _).mpr
      (((pairAt_iff motive arg stored body).mp ok).trans stored.property)
    rw [dite_eq_left ok, ite_eq_left atName]
    rfl
  · have missing : indexTest motive arg.code body.code ≠ true := fun passes => ok
      ((pairAt_iff motive arg stored body).mpr
        (((indexTest_iff motive _ _).mp passes).trans stored.property.symm))
    rw [dite_eq_right ok, ite_eq_right missing]
    rfl

private theorem extend_along {Γ : List Family} {domain : Family} (arg : Expr domain d)
    (old : Environment Γ d) (new : Environment Γ e) (sub : CubeSub d e)
    (along : Environment.Along old new sub) (checked : CheckedTerm domain e) (stored : Motive.Stored checked.code)
    (written : domain.Code e) (found : arg.inferAt sub = some written)
    (same : domain.codes.denote checked.code = domain.codes.denote written) :
    Environment.Along (Environment.extend old arg) (Environment.extend new (capture checked stored)) sub := by
  intro family name f probe
  cases name with
  | here =>
    obtain ⟨restricted, accepted, meaning⟩ := arg.inferAt_stable sub probe found
    change ((capture checked stored).inferAt probe).map domain.codes.denote =
      (arg.inferAt (sub.thenDo probe)).map domain.codes.denote
    rw [capture_infer, accepted, Option.map_some, Option.map_some, domain.codes.rename_denote, meaning, same]
  | there prior => exact along prior probe

private theorem observed {Γ : List Family} {family : Family} (body : OpenExpr Γ family d)
    (old : Environment Γ d) (new : Environment Γ e) (sub : CubeSub d e)
    (along : Environment.Along old new sub) :
    ((body.process sub new).result.map (fun result => family.codes.denote result.code)) =
      ((body.instantiate old).inferAt sub).map family.codes.denote := by
  rw [body.process_exact]
  simpa only [Expr.inferAt, Option.map_map, Function.comp_def] using
    related_members (body.evaluate_exact canonicalSchedule sub along)

private theorem index_congr {domain : Family} (motive : Motive domain)
    {a a' : domain.Code e} {b b' : motive.family.Code e}
    (first : domain.codes.denote a = domain.codes.denote a')
    (last : motive.codes.denote b = motive.codes.denote b') :
    indexTest motive a b = indexTest motive a' b' := by
  apply Bool.eq_iff_iff.mpr
  rw [indexTest_iff, indexTest_iff, first, last]

/-- Fusion for any number of actual value-selected dependent cuts. -/
theorem executeAfter_beta : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    (plan : Plan Γ domain d n) → (arg : Expr domain d) → (old : Environment Γ d) → (new : Environment Γ e) →
    (sub : CubeSub d e) → Environment.Along old new sub →
    (checked : CheckedTerm domain e) → (stored : Motive.Stored checked.code) →
    (written : domain.Code e) → arg.inferAt sub = some written →
    domain.codes.denote checked.code = domain.codes.denote written →
    (executeAfter plan sub new checked stored).result.map Trace.read = principalAfter plan arg old sub written
  | _, _, _, _, _, .done, _, _, _, _, _, _, _, _, _, _ => rfl
  | Γ, domain, d, n+1, e, .next motive body plan, arg, old, new, sub,
      along, checked, stored, written, accepted, same => by
    let oldEnv : Environment (domain :: Γ) d := Environment.extend old arg
    let nextEnv : Environment (domain :: Γ) e := Environment.extend new (capture checked stored)
    let expression := body.instantiate oldEnv
    have alongBody : Environment.Along oldEnv nextEnv sub :=
      extend_along arg old new sub along checked stored written accepted same
    have read := observed body oldEnv nextEnv sub alongBody
    rw [executeAfter, Process.result_checkedBind, principalAfter]
    change Option.map Trace.read ((body.process sub nextEnv).result.bind _) =
      (expression.inferAt sub).bind _
    cases left : (body.process sub nextEnv).result with
    | none =>
      rw [left] at read
      cases right : expression.inferAt sub with
      | none => rfl
      | some => rw [right] at read; contradiction
    | some first =>
      rw [left] at read
      cases right : expression.inferAt sub with
      | none => rw [right] at read; contradiction
      | some code =>
        rw [right] at read
        have meaning := Option.some.inj read
        have translates := index_congr motive same meaning
        have landed := attach_read motive checked stored first
        rw [translates] at landed
        change ((attach motive checked stored first).checkedBind _).result.map
          (fun output : Trace (.next motive body plan) e stored.val => output.read) =
          if indexTest motive written code then
            (principalAfter plan expression oldEnv sub code).map (fun values => (motive.codes.denote code, values))
          else none
        rw [Process.result_checkedBind]
        cases completed : (attach motive checked stored first).result with
        | none =>
          rw [completed] at landed
          by_cases fits : indexTest motive written code = true
          · rw [ite_eq_left fits] at landed; contradiction
          · rw [ite_eq_right fits]; rfl
        | some result =>
          rw [completed] at landed
          have fits : indexTest motive written code = true := by
            by_cases agreed : indexTest motive written code = true
            · exact agreed
            · rw [ite_eq_right agreed] at landed; contradiction
          rw [ite_eq_left fits] at landed ⊢
          have payload : result.val.payload = first.code := Option.some.inj landed
          have agrees : motive.codes.denote result.val.payload = motive.codes.denote code :=
            (congrArg motive.codes.denote payload).trans meaning
          have sameBranch := executeAfter_beta plan expression oldEnv nextEnv sub alongBody
            (checkedResult result.val) (storedResult result.val) code right agrees
          rw [Option.bind_some, Process.result_checkedBind, ← sameBranch]
          have selected : result.val.project = motive.codes.denote code := result.val.back.trans agrees
          rw [← selected]
          cases (executeAfter plan sub nextEnv (checkedResult result.val) (storedResult result.val)).result <;> rfl

theorem beta {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    (execute plan argument env sub).run.map Output.read = principal plan argument env sub := by
  have read : ((argument.process sub (Environment.reindex env sub)).result.map
      (fun value => domain.codes.denote value.code)) = (argument.inferAt env sub).map domain.codes.denote := by
    simpa only [OpenExpr.inferAt] using observed argument env (Environment.reindex env sub) sub
      (Environment.along_reindex env sub)
  rw [Process.run_exact, execute, Process.result_checkedBind]
  unfold principal
  change Option.map Output.read ((argument.process sub (Environment.reindex env sub)).result.bind _) =
    (argument.inferAt env sub).bind _
  cases lowered : (argument.process sub (Environment.reindex env sub)).result with
  | none =>
    rw [lowered] at read
    cases written : argument.inferAt env sub with
    | none => rfl
    | some => rw [written] at read; contradiction
  | some checked =>
    rw [lowered] at read
    cases written : argument.inferAt env sub with
    | none => rw [written] at read; contradiction
    | some code =>
      rw [written] at read
      let stored := (graph checked).canonical
      have same := Option.some.inj read
      change ((executeAfter plan sub (Environment.reindex env sub) checked stored).checkedBind _).result.map
        Output.read = _
      rw [Process.result_checkedBind, Option.bind_some]
      rw [← executeAfter_beta plan (argument.instantiate env) env (Environment.reindex env sub) sub
        (Environment.along_reindex env sub) checked stored code written same]
      have root := stored.property.trans same
      rw [← root]
      cases (executeAfter plan sub (Environment.reindex env sub) checked stored).result <;> rfl


def restrictValues : {Γ : List Family} → {domain : Family} → {d n e f : Nat} →
    (plan : Plan Γ domain d n) → CubeSub e f → Values plan e → Values plan f
  | _, _, _, _, _, _, .done, _, value => value
  | _, _, _, _, _, _, .next motive _ tail, sub, value =>
    (motive.family.restrict value.1 sub, restrictValues tail sub value.2)

private theorem movedIndex {domain : Family} (motive : Motive domain)
    {src : domain.Code e} {src' : domain.Code f} {next : motive.family.Code e} {next' : motive.family.Code f}
    (sub : CubeSub e f) (atArgument : indexTest motive src next = true)
    (head : domain.codes.denote src' = domain.restrict (domain.codes.denote src) sub)
    (tail : motive.codes.denote next' = motive.family.restrict (motive.codes.denote next) sub) :
    indexTest motive src' next' = true := by
  apply (indexTest_iff motive _ _).mpr
  exact (congrArg motive.type.family.projection.apply tail).trans
    ((motive.type.family.projection.natural (motive.codes.denote next) sub).symm.trans
      ((congrArg (fun value => domain.restrict value sub) ((indexTest_iff motive _ _).mp atArgument)).trans head.symm))

private theorem principalAfter_recheck : {Γ : List Family} → {domain : Family} → {d n e f : Nat} →
    (plan : Plan Γ domain d n) → (arg : Expr domain d) → (env : Environment Γ d) →
    (sub : CubeSub d e) → (probe : CubeSub e f) → (written : domain.Code e) → (new : domain.Code f) →
    domain.codes.denote new = domain.restrict (domain.codes.denote written) probe →
    {values : Values plan e} → principalAfter plan arg env sub written = some values →
    principalAfter plan arg env (sub.thenDo probe) new = some (restrictValues plan probe values)
  | _, _, _, _, _, _, .done, _, _, _, _, _, _, _, values, found => by cases values; rfl
  | Γ, domain, d, _, e, f, .next motive body tail, arg, env, sub, probe, written, new, agree, values, found => by
    let extended : Environment (domain :: Γ) d := Environment.extend env arg
    let expression := body.instantiate extended
    rw [principalAfter] at found ⊢
    change ((expression.inferAt sub).bind (fun code => if indexTest motive written code then
      (principalAfter tail expression extended sub code).map (fun value => (motive.codes.denote code, value))
        else none)) = some values at found
    obtain ⟨b, readB, remainder⟩ := Option.bind_eq_some_iff.mp found
    have atB : indexTest motive written b = true := by
      by_cases tested : indexTest motive written b = true
      · exact tested
      · simp [tested] at remainder
    rw [ite_eq_left atB] at remainder
    obtain ⟨tailValues, tailRead, rfl⟩ := Option.map_eq_some_iff.mp remainder
    obtain ⟨b', readNext, meaning⟩ := expression.inferAt_stable sub probe readB
    have index := movedIndex motive probe atB agree meaning
    have pulledTail := principalAfter_recheck tail expression extended sub probe b b' meaning tailRead
    change ((expression.inferAt (sub.thenDo probe)).bind (fun code => if indexTest motive new code then
      (principalAfter tail expression extended (sub.thenDo probe) code).map (fun value => (motive.codes.denote code, value))
        else none)) = some _
    rw [readNext, Option.bind_some, ite_eq_left index, pulledTail]
    exact congrArg some (Prod.ext meaning rfl)

theorem principal_recheck {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {found : domain.At e × Values plan e} (read : principal plan argument env sub = some found) :
    principal plan argument env (sub.thenDo probe) =
      some (domain.restrict found.1 probe, restrictValues plan probe found.2) := by
  unfold principal at read ⊢
  obtain ⟨code, old, result⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨body, ready, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨new, accepted, meaning⟩ := argument.inferAt_stable env sub probe old
  have after := principalAfter_recheck plan (argument.instantiate env) env sub probe code new meaning ready
  simp only [accepted, Option.bind_eq_bind, Option.bind_some, after, Option.map_some]
  exact congrArg some (Prod.ext meaning rfl)

/-- The whole named Russell type at every stage, in order. -/
def Trace.codes : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    {plan : Plan Γ domain d n} → {argument : domain.At e} → Trace plan e argument → List (RussellCode.{0} e)
  | _, _, _, _, _, _, _, .done => []
  | _, _, _, _, _, _, _, @Trace.next _ _ _ _ _ _ motive _ _ result _ rest =>
    (motive.selected result.argument).type :: rest.codes

private theorem moveType {domain : Family} (motive : Motive domain)
    {a : domain.Code e} {b : domain.Code f}
    (first : Motive.Stored a) (next : Motive.Stored b) (sub : CubeSub e f)
    (same : next.val = domain.restrict first.val sub) :
    (motive.selected first).type.reindex (cubeMap sub) = (motive.selected next).type := by
  change (motive.type.reindex (nameMap first.val)).reindex (cubeMap sub) =
    motive.type.reindex (nameMap next.val)
  exact (motive.type.reindex_compose (nameMap first.val) (cubeMap sub)).trans
    ((congrArg motive.type.reindex (nameMap_restrict first.val sub).symm).trans
      (congrArg motive.type.classify.apply same.symm))

theorem codes_restrict : {Γ : List Family} → {domain : Family} → {d n e f : Nat} →
    (plan : Plan Γ domain d n) → {first : domain.At e} → {next : domain.At f} →
    (sub : CubeSub e f) → next = domain.restrict first sub →
    (old : Trace plan e first) → (new : Trace plan f next) →
    new.read = restrictValues plan sub old.read →
    new.codes = old.codes.map (fun code => code.reindex (cubeMap sub))
  | _, _, _, _, _, _, .done, _, _, _, _, old, new, _ => by cases old; cases new; rfl
  | _, domain, _, _, e, f, .next motive body plan, _, _, sub, same, old, new, data => by
    cases old with
    | next first firstAt oldTail =>
      cases new with
      | next last lastAt newTail =>
        have args := lastAt.trans (same.trans (congrArg (fun value => domain.restrict value sub) firstAt.symm))
        have outer := moveType motive first.argument last.argument sub args
        have member : last.project = motive.family.restrict first.project sub := congrArg Prod.fst data
        have values : newTail.read = restrictValues plan sub oldTail.read := congrArg Prod.snd data
        have inner := codes_restrict plan sub member oldTail newTail values
        exact (congrArg (fun code : RussellCode.{0} f => code :: newTail.codes) outer.symm).trans
          (congrArg ((motive.selected first.argument).type.reindex (cubeMap sub) :: ·) inner)

/-- Rechecking restricts the actual root, all projected members, and
all whole selected codes, regardless of the length of the open plan. -/
theorem recheck {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {first : Output plan e} (found : (execute plan argument env sub).run = some first) :
    ∃ next : Output plan f, (execute plan argument env (sub.thenDo probe)).run = some next ∧
      next.stored.val = domain.restrict first.stored.val probe ∧
      next.tail.read = restrictValues plan probe first.tail.read ∧
      next.tail.codes = first.tail.codes.map (fun code => code.reindex (cubeMap probe)) := by
  have before := beta plan argument env sub
  rw [found] at before
  have reading : principal plan argument env sub = some first.read := before.symm
  have after := (beta plan argument env (sub.thenDo probe)).trans (principal_recheck plan argument env sub probe reading)
  obtain ⟨next, checked, same⟩ := Option.map_eq_some_iff.mp after
  have sameRoot : next.stored.val = domain.restrict first.stored.val probe := congrArg Prod.fst same
  have sameValues : next.tail.read = restrictValues plan probe first.tail.read := congrArg Prod.snd same
  exact ⟨next, checked, sameRoot, sameValues, codes_restrict plan probe sameRoot first.tail next.tail sameValues⟩

theorem terminal_read {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e)
    {state : Process.State.{1,0} (Option (Output plan e))}
    (steps : Process.Steps (.prepare (execute plan argument env sub)) state)
    (terminal : Process.Terminal state) :
    ∃ output, state = .finished output ∧ output.map Output.read = principal plan argument env sub :=
  ⟨_, Process.terminal_output steps terminal, beta plan argument env sub⟩


section TwoStage

variable {domain : Family} (middle : Motive domain) (last : Motive middle.family)

/-- The earlier two-cut syntax is a two-step spine of the general
telescope, with its original open bodies and motives. -/
def ofTwo (program : OpenDependentTelescope.Program middle last Γ d) : Plan Γ domain d 2 :=
  .next middle program.first.body (.next last program.next .done)

def flattenTwo (program : OpenDependentTelescope.Program middle last Γ d)
    (read : domain.At e × Values (ofTwo middle last program) e) : OpenDependentTelescope.Reading middle last e :=
  (read.1, read.2.1, read.2.2.1)

private theorem principal_two (program : OpenDependentTelescope.Program middle last Γ d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (principal (ofTwo middle last program) program.first.argument env sub).map (flattenTwo middle last program) =
      OpenDependentTelescope.principal middle last program env sub := by
  let firstEnv : Environment (domain :: Γ) d := OpenDependentResult.bodyEnvironment middle program.first env
  let nextEnv : Environment (middle.family :: domain :: Γ) d :=
    Environment.extend firstEnv (program.first.body.instantiate firstEnv)
  unfold principal OpenDependentTelescope.principal
  cases readA : program.first.argument.inferAt env sub with
  | none => rfl
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some, ofTwo, principalAfter]
    cases readB : program.first.body.inferAt firstEnv sub with
    | none =>
      change ((program.first.body.instantiate firstEnv).inferAt sub) = none at readB
      erw [readB]
      rfl
    | some b =>
      change _ = if indexTest middle a b then
        (program.next.inferAt nextEnv sub).bind (fun c => if indexTest last b c then
          some (domain.codes.denote a, middle.codes.denote b, last.codes.denote c) else none)
      else none
      by_cases first : indexTest middle a b = true
      · cases readC : program.next.inferAt nextEnv sub with
        | none =>
          change ((program.next.instantiate nextEnv).inferAt sub) = none at readC
          have claim : (program.first.body.instantiate firstEnv).inferAt sub = some b := readB
          erw [claim, Option.bind_some, ite_eq_left first, readC]
          erw [ite_eq_left first]
          rfl
        | some c =>
          have leftEq : (program.first.body.instantiate firstEnv).inferAt sub = some b := readB
          have rightEq : (program.next.instantiate nextEnv).inferAt sub = some c := readC
          erw [leftEq, Option.bind_some, ite_eq_left first, rightEq, Option.bind_some]
          erw [ite_eq_left first, Option.bind_some]
          by_cases lastIndexed : indexTest last b c = true <;> simp [lastIndexed] <;> rfl
      · have leftEq : (program.first.body.instantiate firstEnv).inferAt sub = some b := readB
        erw [leftEq, Option.bind_some, ite_eq_right first]
        erw [ite_eq_right first]
        rfl

theorem two_stage_agrees (program : OpenDependentTelescope.Program middle last Γ d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    ((execute (ofTwo middle last program) program.first.argument env sub).run.map Output.read).map
      (flattenTwo middle last program) =
      (OpenDependentTelescope.execute middle last program env sub).run.map
        (OpenDependentTelescope.Output.read middle last) := by
  rw [beta, OpenDependentTelescope.beta]
  exact principal_two middle last program env sub

end TwoStage

end NatCubical.Glue.Sections.FiniteOpenDependentTelescope
