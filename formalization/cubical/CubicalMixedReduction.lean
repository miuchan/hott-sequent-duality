import CubicalBetaNormalization

namespace NatCubical.SimpleFunctions

open BoundSides (Profile)

theorem prepareUniform_idempotent (code : BoundSides.Expr n d) (typed : BoundSides.Typed code) :
    BoundSides.prepareUniform (BoundSides.prepareUniform code) = BoundSides.prepareUniform code := by
  have pruned := (BoundSides.pruneInconsistent_sound [] typed).typed.right
  have live := BoundSides.live_prune code
  have agrees := BoundSides.AllRowsAgree.of_typed_live pruned live
  have fixed : BoundSides.pruneInconsistent (BoundSides.prepareUniform code) =
      BoundSides.prepareUniform code := by
    unfold BoundSides.prepareUniform
    rw [← BoundSides.evaluateUniform_pruneInconsistent agrees, BoundSides.pruneInconsistent_eq_of_live live]
  change BoundSides.evaluateUniform (BoundSides.pruneInconsistent (BoundSides.prepareUniform code)) = _
  rw [fixed]
  exact (BoundSides.prepareUniform_ready code typed).uniform_fixed

abbrev PayloadMap :=
  ∀ {n d}, (code : BoundSides.Expr n d) → BoundSides.Typed code →
    { result : BoundSides.Expr n d // BoundSides.Typed result }

/-- Transform the checked native payloads, preserving every ordinary
    constructor, including each input position of a native operation. -/
def Term.mapPayload (transform : PayloadMap) : Term Γ d A → Term Γ d A
  | .var name => .var name
  | .lam body => .lam (Term.mapPayload transform body)
  | .app f a => .app (Term.mapPayload transform f) (Term.mapPayload transform a)
  | .natOp code typed args =>
    let result := transform code typed
    .natOp result.val result.property (fun i => Term.mapPayload transform (args i))

private def preparePayload : PayloadMap :=
  fun code typed => ⟨BoundSides.prepareUniform code, (BoundSides.prepareUniform_sound code typed []).typed.right⟩

private def erasePayload : PayloadMap :=
  fun _ _ => ⟨.zero, .zero⟩

def Term.normalizePayloads (term : Term Γ d A) : Term Γ d A :=
  term.mapPayload preparePayload

def Term.erasePayloads (term : Term Γ d A) : Term Γ d A :=
  term.mapPayload erasePayload

theorem Term.mapPayload_rename (term : Term Γ d A) (transform : PayloadMap) (names : Renaming Γ Δ) :
    (term.rename names).mapPayload transform = (term.mapPayload transform).rename names := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih => simp only [Term.rename, Term.mapPayload, ih]
  | app f a fIH aIH => simp only [Term.rename, Term.mapPayload, fIH, aIH]
  | natOp code typed arguments ih => simp only [Term.rename, Term.mapPayload, ih]

private theorem Environment.mapPayload_lift (env : Environment Γ Δ d) (transform : PayloadMap) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).mapPayload transform) =
      (Environment.lift (fun {_} name => (env name).mapPayload transform) : Environment (A :: Γ) (A :: Δ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (env old).mapPayload_rename transform Var.there

theorem Term.mapPayload_subst (term : Term Γ d A) (transform : PayloadMap) (env : Environment Γ Δ d) :
    (term.subst env).mapPayload transform =
      (term.mapPayload transform).subst (fun {_} name => (env name).mapPayload transform) := by
  induction term generalizing Δ with
  | var name => rfl
  | @lam binder _ _ _ body ih =>
    simp only [Term.subst, Term.mapPayload, ih]
    rw [Environment.mapPayload_lift (A := binder) env transform]
  | app f a fIH aIH => simp only [Term.subst, Term.mapPayload, fIH, aIH]
  | natOp code typed arguments ih => simp only [Term.subst, Term.mapPayload, ih]

private theorem Environment.mapPayload_single (argument : Term Γ d A) (transform : PayloadMap) :
    (fun {T} (name : Var (A :: Γ) T) => (Environment.single argument name).mapPayload transform) =
      (Environment.single (argument.mapPayload transform) : Environment (A :: Γ) Γ d) := by
  funext T name
  cases name <;> rfl

theorem mapPayload_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) (transform : PayloadMap) :
    (beta body argument).mapPayload transform =
      beta (body.mapPayload transform) (argument.mapPayload transform) := by
  simp only [beta, Term.mapPayload_subst, Environment.mapPayload_single]

theorem normalizePayloads_beta (body : Term (A :: Γ) d B) (argument : Term Γ d A) :
    (beta body argument).normalizePayloads = beta body.normalizePayloads argument.normalizePayloads :=
  mapPayload_beta body argument preparePayload

theorem map_updateNatArg (args : Fin n → Term Γ d .nat) (index : Fin n) (result : Term Γ d .nat)
    (f : Term Γ d .nat → Term Δ e .nat) :
    (fun i => f (updateNatArg args index result i)) =
      updateNatArg (fun i => f (args i)) index (f result) := by
  funext i
  by_cases atSlot : i = index <;> simp [updateNatArg, atSlot]

theorem BetaStep.mapPayload {left right : Term Γ d A} (step : BetaStep left right)
    (transform : PayloadMap) : BetaStep (left.mapPayload transform) (right.mapPayload transform) := by
  induction step with
  | head body argument =>
    simp only [Term.mapPayload, mapPayload_beta]
    exact .head _ _
  | lam _ ih => exact .lam ih
  | appFun _ ih => exact .appFun ih
  | appArg _ ih => exact .appArg ih
  | natArg code typed index step ih =>
    simp only [Term.mapPayload, map_updateNatArg]
    exact .natArg _ _ index ih

/-- A genuine change of a checked native payload. Ordinary arguments
    keep their arity and may themselves be reduced in context. -/
inductive NativeStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | payload (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      (args : Fin n → Term Γ d .nat) (changes : code ≠ BoundSides.prepareUniform code) :
      NativeStep (.natOp code typed args)
        (.natOp (preparePayload code typed).val (preparePayload code typed).property args)
  | lam {left right : Term (A :: Γ) d B} :
      NativeStep left right → NativeStep (.lam left) (.lam right)
  | appFun {left right : Term Γ d (.arrow A B)} {argument : Term Γ d A} :
      NativeStep left right → NativeStep (.app left argument) (.app right argument)
  | appArg {function : Term Γ d (.arrow A B)} {left right : Term Γ d A} :
      NativeStep left right → NativeStep (.app function left) (.app function right)
  | natArg (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      {args : Fin n → Term Γ d .nat} (index : Fin n) {result : Term Γ d .nat} :
      NativeStep (args index) result →
      NativeStep (.natOp code typed args) (.natOp code typed (updateNatArg args index result))

theorem NativeStep.subst {left right : Term Γ d A} (step : NativeStep left right) (env : Environment Γ Δ d) :
    NativeStep (left.subst env) (right.subst env) := by
  induction step generalizing Δ with
  | payload code typed args changes => exact .payload code typed _ changes
  | lam _ ih => exact .lam (ih env.lift)
  | appFun _ ih => exact .appFun (ih env)
  | appArg _ ih => exact .appArg (ih env)
  | natArg code typed index reduced ih =>
    simp only [Term.subst, map_updateNatArg]
    exact .natArg code typed index (ih env)

theorem nativePayload_sound (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → ClosedNat d) (chart : Profile d) :
    BoundSides.Eqn chart (instantiateNat code typed args).code
      (instantiateNat (preparePayload code typed).val (preparePayload code typed).property args).code :=
  (BoundSides.prepareUniform_sound code typed chart).replaceTerms _ (fun i => (args i).typed)

private theorem updateNatArg_same (args : Fin n → Term Γ d .nat) (index : Fin n) :
    updateNatArg args index (args index) = args := by
  funext i
  by_cases selected : i = index
  · subst i; simp [updateNatArg]
  · simp [updateNatArg, selected]

/-- A payload transformation identifying every code with its prepared code
    is unchanged by any native step, including in an ordinary context. -/
theorem NativeStep.mapPayload_eq {left right : Term Γ d A} (step : NativeStep left right)
    (transform : PayloadMap)
    (fixed : ∀ {n d} (code : BoundSides.Expr n d) (typed : BoundSides.Typed code),
      transform code typed = transform (preparePayload code typed).val (preparePayload code typed).property) :
    left.mapPayload transform = right.mapPayload transform := by
  induction step with
  | @payload n d Γ code typed args _ =>
    simp only [Term.mapPayload]
    let build (result : { term : BoundSides.Expr n d // BoundSides.Typed term }) :=
      Term.natOp result.val result.property (fun i => (args i).mapPayload transform)
    exact congrArg build (fixed code typed)
  | lam _ ih => exact congrArg Term.lam ih
  | appFun _ ih => exact congrArg (fun f => Term.app f _) ih
  | appArg _ ih => exact congrArg (Term.app _) ih
  | natArg code typed index _ ih =>
    simp only [Term.mapPayload, map_updateNatArg]
    rw [← ih, updateNatArg_same]

theorem NativeStep.erased_eq {left right : Term Γ d A} (step : NativeStep left right) :
    left.erasePayloads = right.erasePayloads :=
  step.mapPayload_eq erasePayload (fun _ _ => rfl)

theorem NativeStep.normalizedPayloads_eq {left right : Term Γ d A} (step : NativeStep left right) :
    left.normalizePayloads = right.normalizePayloads :=
  step.mapPayload_eq preparePayload (fun code typed =>
    Subtype.ext (prepareUniform_idempotent code typed).symm)

private def slotSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, values => values 0 + slotSum (fun i : Fin n => values i.succ)

private theorem slotSum_update {n : Nat} (values : Fin n → Nat) (index : Fin n) (value : Nat) :
    slotSum (fun i => if i = index then value else values i) + values index =
      slotSum values + value := by
  induction n with
  | zero => exact Fin.elim0 index
  | succ n ih =>
    refine Fin.cases ?_ (fun older => ?_) index
    · have tail : (fun i : Fin n => if i.succ = 0 then value else values i.succ) =
          (fun i => values i.succ) := by
        funext i
        simp [Fin.succ_ne_zero]
      simp only [slotSum, ite_true, tail]
      omega
    · have first : (if (0 : Fin (n+1)) = older.succ then value else values 0) = values 0 := by
        simp [Ne.symm (Fin.succ_ne_zero older)]
      have tail : (fun i : Fin n => if i.succ = older.succ then value else values i.succ) =
          (fun i => if i = older then value else values i.succ) := by
        funext i
        simp
      simp only [slotSum, first, tail]
      have rest := ih (fun i => values i.succ) older
      omega

private def payloadWeight (code : BoundSides.Expr n d) : Nat :=
  if code = BoundSides.prepareUniform code then 0 else 1

/-- Count each native payload that would change under uniform
    preparation, including in every ordinary subterm. -/
def nativeWeight : Term Γ d A → Nat
  | .var _ => 0
  | .lam body => nativeWeight body
  | .app function argument => nativeWeight function + nativeWeight argument
  | .natOp code _ args => payloadWeight code + slotSum (fun i => nativeWeight (args i))

theorem NativeStep.weight_decreases {left right : Term Γ d A} (step : NativeStep left right) :
    nativeWeight right < nativeWeight left := by
  induction step with
  | payload code typed args changes =>
    change payloadWeight (BoundSides.prepareUniform code) + slotSum (fun i => nativeWeight (args i)) <
      payloadWeight code + slotSum (fun i => nativeWeight (args i))
    simp [payloadWeight, prepareUniform_idempotent code typed, changes]
  | lam move ih => exact ih
  | appFun move ih => exact Nat.add_lt_add_right ih _
  | appArg move ih => exact Nat.add_lt_add_left ih _
  | @natArg n d Γ code typed args index result move ih =>
    change payloadWeight code + slotSum (fun i => nativeWeight (updateNatArg args index result i)) <
      payloadWeight code + slotSum (fun i => nativeWeight (args i))
    have updated : (fun i => nativeWeight (updateNatArg args index result i)) =
        (fun i => if i = index then nativeWeight result else nativeWeight (args i)) := by
      funext i
      by_cases chosen : i = index <;> simp [updateNatArg, chosen]
    rw [updated]
    have delta := slotSum_update (fun i => nativeWeight (args i)) index (nativeWeight result)
    omega

/-- Either ordinary beta or an arity-preserving native payload step. -/
inductive MixedStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | beta : BetaStep left right → MixedStep left right
  | native : NativeStep left right → MixedStep left right

def mixedMeasure (term : Term Γ d A) : Nat × Nat :=
  (betaMeasure term.erasePayloads, nativeWeight term)

theorem MixedStep.measure_decreases {left right : Term Γ d A} (step : MixedStep left right) :
    Prod.Lex Nat.lt Nat.lt (mixedMeasure right) (mixedMeasure left) := by
  apply Prod.lex_def.mpr
  cases step with
  | beta reduced => exact .inl (reduced.mapPayload erasePayload).measure_decreases
  | native reduced =>
    exact .inr ⟨congrArg betaMeasure reduced.erased_eq.symm, reduced.weight_decreases⟩

/-- Every interleaving of ordinary beta and the arity-preserving
    native payload rule terminates, also in open term contexts. -/
theorem mixedStep_wellFounded (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun reduct term : Term Γ d A => MixedStep term reduct) :=
  Subrelation.wf (fun step => step.measure_decreases)
    (InvImage.wf mixedMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

/-- A payload map cannot create a beta redex. Every mapped beta step
    lifts to the same ordinary position in the original syntax. -/
theorem BetaStep.mapPayload_preimage (term : Term Γ d A) (transform : PayloadMap)
    {result : Term Γ d A} (step : BetaStep (term.mapPayload transform) result) :
    ∃ original, BetaStep term original ∧ original.mapPayload transform = result := by
  induction term with
  | var name =>
    change BetaStep (.var name) result at step
    cases step
  | lam body ih =>
    change BetaStep (.lam (body.mapPayload transform)) result at step
    cases step with
    | lam inner =>
      obtain ⟨next, moved, same⟩ := ih inner
      exact ⟨.lam next, .lam moved, congrArg Term.lam same⟩
  | app function argument functionIH argumentIH =>
    change BetaStep (.app (function.mapPayload transform) (argument.mapPayload transform)) result at step
    generalize mapped : function.mapPayload transform = head at step
    cases step with
    | head body argument' =>
      cases function with
      | var name => cases mapped
      | app fn arg => cases mapped
      | lam original =>
        have bodyEq : original.mapPayload transform = body := Term.lam.inj mapped
        exact ⟨beta original argument, .head original argument,
          (mapPayload_beta original argument transform).trans (congrArg (fun b => beta b _) bodyEq)⟩
    | appFun changing =>
      rw [← mapped] at changing
      obtain ⟨next, moved, same⟩ := functionIH changing
      exact ⟨.app next argument, .appFun moved, congrArg (fun f => Term.app f _) same⟩
    | appArg changing =>
      obtain ⟨next, moved, same⟩ := argumentIH changing
      refine ⟨.app function next, .appArg moved, ?_⟩
      simp only [Term.mapPayload, mapped, same]
  | natOp code typed args ih =>
    change BetaStep (.natOp (transform code typed).val (transform code typed).property
      (fun i => (args i).mapPayload transform)) result at step
    cases step with
    | natArg _ _ index inner =>
      obtain ⟨next, moved, same⟩ := ih index inner
      refine ⟨.natOp code typed (updateNatArg args index next), .natArg code typed index moved, ?_⟩
      simp only [Term.mapPayload, map_updateNatArg, same]

theorem BetaNormal.mapPayload {term : Term Γ d A} (normal : BetaNormal term) (transform : PayloadMap) :
    BetaNormal (term.mapPayload transform) := by
  intro result moved
  obtain ⟨original, v, _⟩ := moved.mapPayload_preimage term transform
  exact normal original v

theorem normalizeBeta_mapPayload (term : Term Γ d A) (transform : PayloadMap) :
    (normalizeBeta (term.mapPayload transform)).result = (normalizeBeta term).result.mapPayload transform :=
  normalizeBeta_unique
    ((normalizeBeta term).reached.lift (Term.mapPayload transform)
      (fun step => ReductionPath.single (step.mapPayload transform)))
    ((normalizeBeta term).normal.mapPayload transform)

abbrev NativeSteps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath NativeStep

private theorem nativeSteps_update (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → Term Γ d .nat) (index : Fin n) {value : Term Γ d .nat}
    (path : NativeSteps (args index) value) :
    NativeSteps (.natOp code typed args) (.natOp code typed (updateNatArg args index value)) := by
  have moved := path.lift (fun term => Term.natOp code typed (updateNatArg args index term)) (by
    intro first last one
    apply ReductionPath.single
    have context := NativeStep.natArg code typed (args := updateNatArg args index first) index
      (by simpa [updateNatArg] using one)
    have updated : updateNatArg (updateNatArg args index first) index last =
        updateNatArg args index last := by
      funext j
      by_cases choice : j = index <;> simp [updateNatArg, choice]
    rw [updated] at context
    exact context)
  rw [updateNatArg_same] at moved
  exact moved

private theorem nativeSteps_arguments (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    {left right : Fin n → Term Γ d .nat} (moves : ∀ i, NativeSteps (left i) (right i)) :
    NativeSteps (.natOp code typed left) (.natOp code typed right) := by
  have reduceOver (todo : List (Fin n)) (current : Fin n → Term Γ d .nat)
      (needed : ∀ i, NativeSteps (current i) (right i))
      (fixed : ∀ i ∉ todo, current i = right i) :
      NativeSteps (.natOp code typed current) (.natOp code typed right) := by
    induction todo generalizing current with
    | nil =>
      have agreed : current = right := funext (fun i => fixed i (by simp))
      rw [agreed]
      exact .refl _
    | cons index tail ih =>
      let changed := updateNatArg current index (right index)
      refine (nativeSteps_update code typed current index (needed index)).trans (ih changed ?_ ?_)
      · intro i
        by_cases choice : i = index
        · subst i
          simpa [changed, updateNatArg] using ReductionPath.refl (right index)
        · simpa [changed, updateNatArg, choice] using needed i
      · intro i outside
        by_cases choice : i = index
        · subst i; simp [changed, updateNatArg]
        · simpa [changed, updateNatArg, choice] using
            fixed i (fun member => (List.mem_cons.mp member).elim choice outside)
  exact reduceOver (List.finRange n) left moves (fun i outside => (outside (List.mem_finRange i)).elim)

theorem Term.normalizePayloads_reached (term : Term Γ d A) : NativeSteps term term.normalizePayloads := by
  induction term with
  | var name => exact .refl _
  | lam body ih =>
    exact ih.lift Term.lam (fun move => ReductionPath.single (.lam move))
  | app fn arg fIH aIH =>
    exact (fIH.lift (fun f => Term.app f arg) (fun move => ReductionPath.single (.appFun move))).trans
      (aIH.lift (Term.app fn.normalizePayloads) (fun move => ReductionPath.single (.appArg move)))
  | @natOp n d _ code typed args ih =>
    have inputPaths := nativeSteps_arguments code typed ih
    by_cases changes : code ≠ BoundSides.prepareUniform code
    · exact inputPaths.trans (.single (.payload code typed (fun i => (args i).normalizePayloads) changes))
    · have same : (⟨code, typed⟩ : {b : BoundSides.Expr n d // BoundSides.Typed b}) = preparePayload code typed :=
        Subtype.ext (Classical.not_not.mp changes)
      let rebuild (p : {b : BoundSides.Expr n d // BoundSides.Typed b}) :=
        Term.natOp p.val p.property (fun i => (args i).normalizePayloads)
      change NativeSteps (.natOp code typed args) (rebuild (preparePayload code typed))
      rw [← congrArg rebuild same]
      exact inputPaths

private theorem slotSum_zero (n : Nat) : slotSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [slotSum, ih, Nat.add_zero]

theorem Term.normalizePayloads_weight (term : Term Γ d A) :
    nativeWeight term.normalizePayloads = 0 := by
  induction term with
  | var name => rfl
  | lam body ih => exact ih
  | app fn arg fIH aIH =>
    change nativeWeight fn.normalizePayloads + nativeWeight arg.normalizePayloads = 0
    rw [fIH,aIH]
  | @natOp n d _ code typed args ih =>
    change payloadWeight (BoundSides.prepareUniform code) +
      slotSum (fun i => nativeWeight (args i).normalizePayloads) = 0
    rw [funext ih, slotSum_zero]
    simp [payloadWeight, prepareUniform_idempotent code typed]

abbrev MixedSteps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath MixedStep

/-- Normalize ordinary beta, then prepare every remaining native payload. -/
def normalizeMixed (term : Term Γ d A) : Term Γ d A :=
  (normalizeBeta term).result.normalizePayloads

theorem normalizeMixed_reached (term : Term Γ d A) : MixedSteps term (normalizeMixed term) :=
  ((normalizeBeta term).reached.lift id (fun move => ReductionPath.single (.beta move))).trans
    ((normalizeBeta term).result.normalizePayloads_reached.lift id (fun move => ReductionPath.single (.native move)))

theorem normalizeMixed_no_step (term : Term Γ d A) (result : Term Γ d A) :
    ¬MixedStep (normalizeMixed term) result := by
  intro move
  cases move with
  | beta step => exact ((normalizeBeta term).normal.mapPayload preparePayload) _ step
  | native step =>
    have smaller := step.weight_decreases
    have zero := (normalizeBeta term).result.normalizePayloads_weight
    change nativeWeight result < nativeWeight ((normalizeBeta term).result.normalizePayloads) at smaller
    omega

theorem MixedStep.normalizeMixed_eq {left right : Term Γ d A} (step : MixedStep left right) :
    normalizeMixed left = normalizeMixed right := by
  cases step with
  | beta reduced =>
    unfold normalizeMixed
    have same : BetaSteps left right := ReductionPath.single reduced
    rw [same.normalForms_eq]
  | native reduced =>
    change (normalizeBeta left).result.mapPayload preparePayload =
      (normalizeBeta right).result.mapPayload preparePayload
    rw [← normalizeBeta_mapPayload, ← normalizeBeta_mapPayload]
    exact congrArg (fun term => (normalizeBeta term).result) reduced.normalizedPayloads_eq

theorem MixedSteps.normalizeMixed_eq {left right : Term Γ d A} (path : MixedSteps left right) :
    normalizeMixed left = normalizeMixed right := by
  induction path with
  | refl => rfl
  | more move rest ih => exact move.normalizeMixed_eq.trans ih

/-- Every mixed peak joins at the phased normal form. This theorem is for
    ordinary beta and arity-preserving uniform payload preparation. -/
theorem MixedSteps.confluent {source left right : Term Γ d A}
    (first : MixedSteps source left) (second : MixedSteps source right) :
    ∃ joined, MixedSteps left joined ∧ MixedSteps right joined := by
  have common := first.normalizeMixed_eq.symm.trans second.normalizeMixed_eq
  refine ⟨normalizeMixed left, normalizeMixed_reached left, ?_⟩
  rw [common]
  exact normalizeMixed_reached right

private def prunePayload : PayloadMap :=
  fun code typed => ⟨BoundSides.pruneInconsistent code, (BoundSides.pruneInconsistent_sound [] typed).typed.right⟩

def Term.prunePayloads (term : Term Γ d A) : Term Γ d A :=
  term.mapPayload prunePayload

/-- After cubic reindexing a prepared payload only needs deletion of
    newly contradictory rows. This law holds at every ordinary binder. -/
theorem Term.normalizePayloads_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    (term.reindex sub).normalizePayloads = (term.normalizePayloads.reindex sub).prunePayloads := by
  induction term generalizing e with
  | var name => rfl
  | lam body ih => exact congrArg Term.lam (ih sub)
  | app f a fIH aIH =>
    change Term.app (f.reindex sub).normalizePayloads (a.reindex sub).normalizePayloads =
      Term.app (f.normalizePayloads.reindex sub).prunePayloads (a.normalizePayloads.reindex sub).prunePayloads
    rw [fIH sub, aIH sub]
  | @natOp n _ Γ code typed args ih =>
    let earlier := preparePayload code typed
    let actual := preparePayload (BoundSides.substituteCube sub code) (typed.substituteCube sub)
    let target := prunePayload (BoundSides.substituteCube sub earlier.val) (earlier.property.substituteCube sub)
    have payloads : actual = target := Subtype.ext (BoundSides.prepareUniform_substituteCube code typed sub)
    let targetArgs := fun i => ((args i).normalizePayloads.reindex sub).prunePayloads
    have inputs : (fun i => ((args i).reindex sub).normalizePayloads) = targetArgs :=
      funext (fun i => ih i sub)
    let build (p : {c : BoundSides.Expr n e // BoundSides.Typed c}) : Term Γ e .nat :=
      .natOp p.val p.property targetArgs
    change Term.natOp actual.val actual.property (fun i => ((args i).reindex sub).normalizePayloads) =
      build target
    rw [inputs]
    exact congrArg build payloads

theorem normalizeMixed_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    normalizeMixed (term.reindex sub) = ((normalizeMixed term).reindex sub).prunePayloads := by
  unfold normalizeMixed
  rw [normalizeBeta_reindex]
  exact (normalizeBeta term).result.normalizePayloads_reindex sub

/-- Reindexing both ends of a mixed path still gives joinable terms.
    Literal native steps can change after row pruning under the cube map. -/
theorem MixedSteps.reindex_joinable {left right : Term Γ d A} (path : MixedSteps left right)
    (sub : BoundSides.CubeSub d e) :
    ∃ joined, MixedSteps (left.reindex sub) joined ∧ MixedSteps (right.reindex sub) joined := by
  have common : normalizeMixed (left.reindex sub) = normalizeMixed (right.reindex sub) := by
    rw [normalizeMixed_reindex, normalizeMixed_reindex, path.normalizeMixed_eq]
  exact ⟨normalizeMixed (left.reindex sub), normalizeMixed_reached _, common.symm ▸ normalizeMixed_reached _⟩

section Examples

private def successorPayload : BoundSides.Expr 1 1 :=
  .box (.succ (.var 0)) (.cons [(0, true)] (.succ (.var 0)) .empty)

private theorem successorPayload_typed : BoundSides.Typed successorPayload :=
  BoundSides.Typed.singletonBox [(0, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def ambient : Term [.nat, .nat] 1 .nat := .var (.there .here)

private def arguments (_ : Fin 1) : Term [.nat, .nat] 1 .nat :=
  .app (.lam (.var .here)) ambient

private def underLambda : Term [.nat] 1 (.arrow .nat .nat) :=
  .lam (.natOp successorPayload successorPayload_typed arguments)

private def betaFirst : Term [.nat] 1 (.arrow .nat .nat) :=
  .lam (.natOp successorPayload successorPayload_typed (updateNatArg arguments 0 ambient))

private def nativeFirst : Term [.nat] 1 (.arrow .nat .nat) :=
  .lam (.natOp (preparePayload successorPayload successorPayload_typed).val
    (preparePayload successorPayload successorPayload_typed).property arguments)

-- A beta redex in the native argument and an unprepared payload may
-- be reduced in either order under the enclosing lambda.
example : ∃ joined, MixedSteps betaFirst joined ∧ MixedSteps nativeFirst joined := by
  have betaEdge : MixedStep underLambda betaFirst :=
    .beta (.lam (.natArg successorPayload successorPayload_typed 0 (.head (.var .here) ambient)))
  have nativeEdge : MixedStep underLambda nativeFirst :=
    .native (.lam (.payload successorPayload successorPayload_typed arguments (by decide)))
  exact MixedSteps.confluent (ReductionPath.single betaEdge) (ReductionPath.single nativeEdge)

private def hasPreparedAmbient : Term [.nat] 1 (.arrow .nat .nat) → Bool
  | .lam (.natOp (.succ (.box _ _)) _ args) => (List.finRange _).all fun i =>
    match args i with
    | .var (.there .here) => true
    | _ => false
  | _ => false

#guard hasPreparedAmbient (normalizeMixed underLambda)

end Examples

end NatCubical.SimpleFunctions
