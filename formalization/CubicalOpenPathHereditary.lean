import CubicalGuardedHigherRecursion
import CubicalSymbolicNatSubstitution

namespace NatCubical.HigherRecursion

open BoundSides (CubeSub Dimension)

theorem Term.reindex_compose (term : Term Γ d A) (first : CubeSub d e) (next : CubeSub e f) :
    (term.reindex first).reindex next = term.reindex (first.thenDo next) := by
  induction term generalizing e f with
  | var _ | zero => rfl
  | lam body ih => simp only [Term.reindex, ih]
  | app function argument fIH aIH => simp only [Term.reindex, fIH, aIH]
  | pair left right lIH rIH => simp only [Term.reindex, lIH, rIH]
  | first value ih | second value ih | succ value ih => simp only [Term.reindex, ih]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [Term.reindex, inputIH, zeroIH, methodIH]
  | annotated code checked args ih =>
    simp only [Term.reindex, ih, Glue.Sections.RecursiveAnnotatedNat.Term.reindex_compose]

namespace Guarded

open Glue.Sections (Extent GeneratedGuard CubeEquivalent)
open Glue.Sections.FibreAxes (specialize)

namespace Program

theorem read_reindex_exact (p : Program Γ d A) (sub : CubeSub d e) (later : CubeSub e f) :
    (p.reindex sub).read later = p.read (sub.thenDo later) := by
  simp only [read, pick_reindex, Term.reindex_compose]

theorem read_succ (p : Program Γ d .nat) (sub : CubeSub d e) :
    (p.map Term.succ).read sub = .succ (p.read sub) := by
  simp only [read, pick_map, Term.reindex]

end Program

/-- The substituted ordinary variables may themselves be guarded path
applications. Their guard choices are taken at the same exterior cube. -/
abbrev ProgramEnvironment (Γ Δ : List Ty) (d : Nat) :=
  ∀ {A}, Var Γ A → Program Δ d A

namespace ProgramEnvironment

def read (env : ProgramEnvironment Γ Δ d) (sub : CubeSub d e) : Environment Γ Δ e :=
  fun {_} name => (env name).read sub

def lift (env : ProgramEnvironment Γ Δ d) : ProgramEnvironment (A :: Γ) (A :: Δ) d :=
  fun {_} name => match name with
    | .here => .pure (.var .here)
    | .there old => (env old).map Term.weaken

@[simp] theorem lift_read (env : ProgramEnvironment Γ Δ d) (sub : CubeSub d e) :
    (fun {T} (name : Var (A :: Γ) T) => read (lift env) sub name) =
      (Environment.lift (read env sub) : Environment (A :: Γ) (A :: Δ) e) := by
  funext type name
  cases name with
  | here => rfl
  | there old =>
    simp only [lift, read, Program.read, Program.pick_map, Term.weaken, Term.rename_reindex, Environment.lift]

def single (argument : Program Γ d A) : ProgramEnvironment (A :: Γ) Γ d :=
  fun {_} name => match name with
    | .here => argument
    | .there old => .pure (.var old)

@[simp] theorem single_read (argument : Program Γ d A) (sub : CubeSub d e) :
    (fun {T} (name : Var (A :: Γ) T) => read (single argument) sub name) =
      (Environment.single (argument.read sub) : Environment (A :: Γ) Γ e) := by
  funext type name
  cases name <;> rfl

def reindex (env : ProgramEnvironment Γ Δ d) (sub : CubeSub d e) : ProgramEnvironment Γ Δ e :=
  fun {_} name => (env name).reindex sub

theorem read_reindex (env : ProgramEnvironment Γ Δ d) (first : CubeSub d e) (next : CubeSub e f) :
    (fun {T} (name : Var Γ T) => read (reindex env first) next name) =
      (read env (first.thenDo next) : Environment Γ Δ f) := by
  funext type name
  exact (env name).read_reindex_exact first next

end ProgramEnvironment

namespace Program

/-- Read all the guarded inputs of a finite constructor before rebuilding it. -/
private def collect : {n : Nat} → (Fin n → Program Γ d .nat) →
    ((Fin n → Term Γ d .nat) → Program Γ d A) → Program Γ d A
  | 0, _, continuation => continuation Fin.elim0
  | n+1, entries, continuation =>
    (entries 0).bind fun first =>
      collect (fun j : Fin n => entries j.succ) fun rest =>
        continuation (Fin.cases first rest)

private theorem pick_collect {n : Nat} (entries : Fin n → Program Γ d .nat)
    (continuation : (Fin n → Term Γ d .nat) → Program Γ d A) (sub : CubeSub d e) :
    (collect entries continuation).pick sub =
      (continuation (fun j => (entries j).pick sub)).pick sub := by
  induction n with
  | zero =>
    unfold collect
    congr 2
    funext impossible
    exact Fin.elim0 impossible
  | succ n ih =>
    rw [collect, pick_bind, ih]
    congr 2
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

/-- Substitute arbitrary guarded expressions into ordinary syntax. At
ordinary binders the new variable remains neutral. -/
def substituteTerm (env : ProgramEnvironment Γ Δ d) : Term Γ d A → Program Δ d A
  | .var name => env name
  | .lam body => (substituteTerm env.lift body).lam
  | .app function argument => (substituteTerm env function).app (substituteTerm env argument)
  | .pair left right => (substituteTerm env left).pair (substituteTerm env right)
  | .first value => (substituteTerm env value).first
  | .second value => (substituteTerm env value).second
  | .zero => .pure .zero
  | .succ predecessor => (substituteTerm env predecessor).map Term.succ
  | .eliminate input atZero method =>
    (substituteTerm env input).eliminate (substituteTerm env atZero) (substituteTerm env method)
  | .annotated code checked args =>
    collect (fun i => substituteTerm env (args i)) fun values => .pure (.annotated code checked values)

theorem substituteTerm_read (env : ProgramEnvironment Γ Δ d) (term : Term Γ d A) (sub : CubeSub d e) :
    (substituteTerm env term).read sub = (term.reindex sub).subst (env.read sub) := by
  induction term generalizing Δ with
  | var name => rfl
  | lam body ih => simp only [substituteTerm, read_lam, ih, ProgramEnvironment.lift_read, Term.reindex, Term.subst]
  | app function argument fIH aIH => simp only [substituteTerm, read_app, fIH, aIH, Term.reindex, Term.subst]
  | pair left right lIH rIH => simp only [substituteTerm, read_pair, lIH, rIH, Term.reindex, Term.subst]
  | first value ih => simp only [substituteTerm, read_first, ih, Term.reindex, Term.subst]
  | second value ih => simp only [substituteTerm, read_second, ih, Term.reindex, Term.subst]
  | zero => rfl
  | succ predecessor ih => simp only [substituteTerm, read_succ, ih, Term.reindex, Term.subst]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [substituteTerm, read_eliminate, inputIH, zeroIH, methodIH, Term.reindex, Term.subst]
  | annotated code checked args ih =>
    simp only [substituteTerm, read, pick_collect, pick, Term.reindex, Term.subst]
    congr 1
    funext j
    exact ih j env sub

def substPrograms (env : ProgramEnvironment Γ Δ d) (p : Program Γ d A) : Program Δ d A :=
  p.bind (substituteTerm env)

theorem read_substPrograms (env : ProgramEnvironment Γ Δ d) (p : Program Γ d A) (sub : CubeSub d e) :
    (p.substPrograms env).read sub = (p.read sub).subst (env.read sub) := by
  rw [substPrograms, read, pick_bind]
  exact substituteTerm_read env (p.pick sub) sub

theorem check_substPrograms {mask : Dimension d} {first next : Program Γ d A}
    (same : check mask first next = true) (env : ProgramEnvironment Γ Δ d) :
    check mask (first.substPrograms env) (next.substPrograms env) = true := by
  apply (check_iff _ _ _).mpr
  intro e sub active
  rw [read_substPrograms, read_substPrograms]
  exact .subst _ ((check_iff mask first next).mp same sub active)

/-- Ordinary substitution under a path binder and specialization at a
dimension expression commute at each generalized cube, including
when the ordinary substituted arguments contain guarded paths. -/
theorem read_pathBeta_substPrograms (line : Program Γ (d+1) A) (position : Dimension d)
    (env : ProgramEnvironment Γ Δ d) (sub : CubeSub d e) :
    ((line.substPrograms (env.reindex CubeSub.weaken)).pathBeta position).read sub =
      ((line.pathBeta position).substPrograms env).read sub := by
  simp only [pathBeta]
  rw [read_reindex_exact, read_substPrograms, read_substPrograms,
    ProgramEnvironment.read_reindex, ← Glue.Sections.cube_compose,
    Glue.Sections.FibreAxes.weaken_specialize, Glue.Sections.cube_left_identity, read_reindex_exact]

/-- The two path-boundary certificates survive arbitrary guarded
ordinary substitution into the line and its endpoints. -/
theorem checkEndpoints_substPrograms {line : Program Γ (d+1) A} {lower upper : Program Γ d A}
    (accepted : checkEndpoints line lower upper = true) (env : ProgramEnvironment Γ Δ d) :
    checkEndpoints (line.substPrograms (env.reindex CubeSub.weaken))
      (lower.substPrograms env) (upper.substPrograms env) = true := by
  have atSide (side : Bool) (endpoint : Program Γ d A)
      (agrees : check .top (line.reindex (CubeSub.close side)) endpoint = true) :
      check .top ((line.substPrograms (env.reindex CubeSub.weaken)).reindex (CubeSub.close side))
        (endpoint.substPrograms env) = true := by
    have supplied := check_substPrograms agrees env
    apply (check_iff ..).mpr
    intro e sub active
    have transport :
        ((line.substPrograms (env.reindex CubeSub.weaken)).reindex (CubeSub.close side)).read sub =
          ((line.reindex (CubeSub.close side)).substPrograms env).read sub := by
      cases side
      · exact read_pathBeta_substPrograms line .bottom env sub
      · exact read_pathBeta_substPrograms line .top env sub
    rw [transport]
    exact (check_iff ..).mp supplied sub active
  obtain ⟨atZero, atOne⟩ := Bool.and_eq_true_iff.mp accepted
  exact Bool.and_eq_true_iff.mpr ⟨atSide false lower atZero, atSide true upper atOne⟩

/-- A literal ordinary cut through a guarded argument, independent of
the scheduling order of path endpoints and the ordinary lambda. -/
def cut (body : Program (A :: Γ) d B) (argument : Program Γ d A) : Program Γ d B :=
  body.substPrograms (ProgramEnvironment.single argument)

theorem read_cut (body : Program (A :: Γ) d B) (argument : Program Γ d A) (sub : CubeSub d e) :
    (body.cut argument).read sub = HigherRecursion.beta (body.read sub) (argument.read sub) := by
  rw [cut, read_substPrograms, ProgramEnvironment.single_read]
  rfl

theorem check_ordinaryBeta (body : Program (A :: Γ) d B) (argument : Program Γ d A)
    (mask : Dimension d) : check mask (body.lam.app argument) (body.cut argument) = true := by
  apply (check_iff _ _ _).mpr
  intro e sub active
  rw [read_app, read_lam, read_cut]
  exact .step (.inl (.beta _ _))

end Program

namespace OpenPath

/-- An ordinary open term may contain a path application, including
beneath a lambda or as the substituted argument of an ordinary cut.
The checked path line binds its own dimension independently of the
ordinary variable telescope. -/
inductive Expression : List Ty → Nat → Ty → Type where
  | leaf : Program Γ d A → Expression Γ d A
  | lambda : Expression (A :: Γ) d B → Expression Γ d (.arrow A B)
  | apply : Expression Γ d (.arrow A B) → Expression Γ d A → Expression Γ d B
  | cut : Expression (A :: Γ) d B → Expression Γ d A → Expression Γ d B
  | pair : Expression Γ d A → Expression Γ d B → Expression Γ d (.product A B)
  | first : Expression Γ d (.product A B) → Expression Γ d A
  | second : Expression Γ d (.product A B) → Expression Γ d B
  | eliminate : Expression Γ d .nat → Expression Γ d A →
      Expression Γ d (.arrow .nat (.arrow A A)) → Expression Γ d A
  | pathAt : Expression Γ (d+1) A → Expression Γ d A → Expression Γ d A →
      Dimension d → Expression Γ d A

namespace Expression

/-- The hereditary reading always specializes the body. Acceptance
validates the alternatives that a scheduler can read at either end. -/
def readback : Expression Γ d A → Program Γ d A
  | .leaf value => value
  | .lambda body => body.readback.lam
  | .apply function argument => function.readback.app argument.readback
  | .cut body argument => body.readback.cut argument.readback
  | .pair left right => left.readback.pair right.readback
  | .first value => value.readback.first
  | .second value => value.readback.second
  | .eliminate input atZero method =>
    input.readback.eliminate atZero.readback method.readback
  | .pathAt line _ _ position => line.readback.pathBeta position

def EndpointAgreement (line : Program Γ (d+1) A) (lower upper : Program Γ d A) : Prop :=
  ∀ side {e} (sub : CubeSub d e),
    ExtensionalConversion ((line.reindex (CubeSub.close side)).read sub)
      ((if side then upper else lower).read sub)

theorem checkEndpoints_iff (line : Program Γ (d+1) A) (lower upper : Program Γ d A) :
    Program.checkEndpoints line lower upper = true ↔ EndpointAgreement line lower upper := by
  unfold Program.checkEndpoints EndpointAgreement
  rw [Bool.and_eq_true, Program.check_iff, Program.check_iff]
  constructor
  · rintro ⟨zero, one⟩ side e sub
    cases side
    · exact zero sub rfl
    · exact one sub rfl
  · intro same
    exact ⟨fun sub _ => same false sub, fun sub _ => same true sub⟩

def Valid : Expression Γ d A → Prop
  | .leaf _ => True
  | .lambda body => body.Valid
  | .apply function argument => function.Valid ∧ argument.Valid
  | .cut body argument => body.Valid ∧ argument.Valid
  | .pair left right => left.Valid ∧ right.Valid
  | .first value => value.Valid
  | .second value => value.Valid
  | .eliminate input atZero method => input.Valid ∧ atZero.Valid ∧ method.Valid
  | .pathAt line lower upper _ =>
    line.Valid ∧ lower.Valid ∧ upper.Valid ∧ EndpointAgreement line.readback lower.readback upper.readback

def check : Expression Γ d A → Bool
  | .leaf _ => true
  | .lambda body => body.check
  | .apply function argument => function.check && argument.check
  | .cut body argument => body.check && argument.check
  | .pair left right => left.check && right.check
  | .first value => value.check
  | .second value => value.check
  | .eliminate input atZero method => input.check && (atZero.check && method.check)
  | .pathAt line lower upper _ =>
    line.check && (lower.check && (upper.check &&
      Program.checkEndpoints line.readback lower.readback upper.readback))

theorem check_iff (term : Expression Γ d A) : term.check = true ↔ term.Valid := by
  induction term with
  | leaf _ => simp [check, Valid]
  | lambda _ ih | first _ ih | second _ ih => exact ih
  | apply _ _ fIH aIH | cut _ _ fIH aIH | pair _ _ fIH aIH =>
    simp only [check, Valid, Bool.and_eq_true, fIH, aIH]
  | eliminate _ _ _ nIH zIH mIH => simp only [check, Valid, Bool.and_eq_true, nIH, zIH, mIH]
  | pathAt _ _ _ _ lineIH lowerIH upperIH =>
    simp only [check, Valid, Bool.and_eq_true, lineIH, lowerIH, upperIH, checkEndpoints_iff]

def compile (term : Expression Γ d A) : Option (Program Γ d A) :=
  if term.check then some term.readback else none

theorem compile_accepted (term : Expression Γ d A) : term.compile.isSome = true ↔ term.Valid := by
  by_cases accepted : term.check = true <;> simp [compile, accepted, ← term.check_iff]

theorem compile_result (term : Expression Γ d A) (valid : term.Valid) :
    term.compile = some term.readback := by
  rw [compile, term.check_iff.mpr valid]
  rfl

def reindex (sub : CubeSub d e) : Expression Γ d A → Expression Γ e A
  | .leaf value => .leaf (value.reindex sub)
  | .lambda body => .lambda (body.reindex sub)
  | .apply function argument => .apply (function.reindex sub) (argument.reindex sub)
  | .cut body argument => .cut (body.reindex sub) (argument.reindex sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .first value => .first (value.reindex sub)
  | .second value => .second (value.reindex sub)
  | .eliminate input atZero method =>
    .eliminate (input.reindex sub) (atZero.reindex sub) (method.reindex sub)
  | .pathAt line lower upper position =>
    .pathAt (line.reindex sub.lift) (lower.reindex sub) (upper.reindex sub) (position.subst sub)

theorem readback_reindex (term : Expression Γ d A) (sub : CubeSub d e) (later : CubeSub e f) :
    (term.reindex sub).readback.read later = term.readback.read (sub.thenDo later) := by
  induction term generalizing e f with
  | leaf value => exact value.read_reindex_exact sub later
  | lambda body ih => simp only [reindex, readback, Program.read_lam, ih]
  | apply function argument fIH aIH => simp only [reindex, readback, Program.read_app, fIH, aIH]
  | cut body argument bIH aIH => simp only [reindex, readback, Program.read_cut, bIH, aIH]
  | pair left right lIH rIH => simp only [reindex, readback, Program.read_pair, lIH, rIH]
  | first pair ih => simp only [reindex, readback, Program.read_first, ih]
  | second pair ih => simp only [reindex, readback, Program.read_second, ih]
  | eliminate input atZero method nIH zIH mIH =>
    simp only [reindex, readback, Program.read_eliminate, nIH, zIH, mIH]
  | pathAt line lower upper position lineIH lowerIH upperIH =>
    simp only [reindex, readback, Program.pathBeta, Program.read_reindex_exact, lineIH]
    rw [← Glue.Sections.cube_compose, ← Glue.Sections.PathLine.Member.specialize_restrict,
      Glue.Sections.cube_compose]

theorem valid_reindex (term : Expression Γ d A) (sub : CubeSub d e) (valid : term.Valid) :
    (term.reindex sub).Valid := by
  induction term generalizing e with
  | leaf value => exact True.intro
  | lambda _ ih | first _ ih | second _ ih => exact ih sub valid
  | apply _ _ fIH aIH | cut _ _ fIH aIH | pair _ _ fIH aIH =>
    exact ⟨fIH sub valid.1, aIH sub valid.2⟩
  | eliminate _ _ _ nIH zIH mIH =>
    exact ⟨nIH sub valid.1, zIH sub valid.2.1, mIH sub valid.2.2⟩
  | pathAt line lower upper position lineIH lowerIH upperIH =>
    refine ⟨lineIH sub.lift valid.1, lowerIH sub valid.2.1, upperIH sub valid.2.2.1, ?_⟩
    intro side f later
    have boundary := valid.2.2.2 side (sub.thenDo later)
    have specialize :
        sub.lift.thenDo ((CubeSub.close side).thenDo later) =
          (CubeSub.close side).thenDo (sub.thenDo later) := by
      rw [← Glue.Sections.cube_compose, CubeSub.lift_close, Glue.Sections.cube_compose]
    rw [Program.read_reindex_exact] at boundary
    cases side
    · simpa only [Bool.false_eq_true, ↓reduceIte, Program.read_reindex_exact, readback_reindex,
        specialize] using boundary
    · simpa only [Bool.true_eq, ↓reduceIte, Program.read_reindex_exact, readback_reindex,
        specialize] using boundary

theorem compile_reindex (term : Expression Γ d A) (sub : CubeSub d e) (valid : term.Valid) :
    ∃ program, (term.reindex sub).compile = some program ∧
      ∀ {f} (later : CubeSub e f), program.read later = term.readback.read (sub.thenDo later) :=
  ⟨(term.reindex sub).readback, (term.reindex sub).compile_result (term.valid_reindex sub valid),
    term.readback_reindex sub⟩

/-- Compilation checks both written annotations and proves that neither
can change beta even if an enclosing ordinary operation uses the result. -/
theorem pathAt_priority (line : Expression Γ (d+1) A) (lower upper : Expression Γ d A)
    (position : Dimension d) (valid : (Expression.pathAt line lower upper position).Valid) :
    Program.check .top
      (Program.endpointFallback position lower.readback upper.readback
        (Expression.pathAt line lower upper position).readback)
      ((Expression.pathAt line lower upper position).readback) = true :=
  Program.endpointPriority_check line.readback lower.readback upper.readback
    ((checkEndpoints_iff ..).mpr valid.2.2.2) position

theorem pathAt_endpoint (line : Expression Γ (d+1) A) (lower upper : Expression Γ d A)
    (position : Dimension d) (valid : (Expression.pathAt line lower upper position).Valid)
    (side : Bool) (sub : CubeSub d e)
    (active : (Glue.Sections.GuardedReadback.endpointGuard position side).extent.holds sub) :
    ExtensionalConversion ((Expression.pathAt line lower upper position).readback.read sub)
      ((if side then upper.readback else lower.readback).read sub) := by
  apply Program.pathBeta_onEndpoint _ _ side _ _ _ active
  apply (Program.check_iff ..).mpr
  intro f later _
  exact valid.2.2.2 side later

def compare (mask : Dimension d) (first next : Expression Γ d A) : Bool :=
  first.check && (next.check && Program.check mask first.readback next.readback)

theorem compare_iff (mask : Dimension d) (first next : Expression Γ d A) :
    compare mask first next = true ↔ first.Valid ∧ next.Valid ∧
      ∀ {e} (sub : CubeSub d e), (Extent.formula mask).holds sub →
        ExtensionalConversion (first.readback.read sub) (next.readback.read sub) := by
  simp only [compare, Bool.and_eq_true, check_iff, Program.check_iff]

/-- The ordinary beta step can contract a path-valued argument without
hiding any failed endpoint checks in its discarded branches. -/
theorem ordinaryBeta (mask : Dimension d) (body : Expression (A :: Γ) d B)
    (argument : Expression Γ d A) (valid : (Expression.apply (.lambda body) argument).Valid) :
    compare mask (.apply (.lambda body) argument) (.cut body argument) = true := by
  apply (compare_iff ..).mpr
  refine ⟨valid, valid, ?_⟩
  intro e sub active
  exact (Program.check_iff ..).mp
    (Program.check_ordinaryBeta body.readback argument.readback mask) sub active

end Expression

namespace Examples

open Glue.Sections.GuardedReadback (endpointGuard)

private def number (value : Nat) : Term Γ d .nat := Term.zero.addOffset value

private def supplied (term : Term Γ d A) : Expression Γ d A := .leaf (.pure term)

private def endpointLine (zero one : Term Γ 2 A) : Expression Γ 2 A :=
  .leaf (.choose (endpointGuard (.literal 0 true) false) (.pure zero) (.pure one))

private def coordinate : Dimension 1 := .literal 0 true

private def body : Expression [.nat] 1 .nat :=
  .pathAt (endpointLine (.var .here) (.succ (.var .here)))
    (supplied (.var .here)) (supplied (.succ (.var .here))) coordinate

private def argument (endpointZero : Nat) : Expression [] 1 .nat :=
  .pathAt (endpointLine (number 2) (number 3))
    (supplied (number endpointZero)) (supplied (number 3)) coordinate

private def applied : Expression [] 1 .nat := .apply (.lambda body) (argument 2)

private def contracted : Expression [] 1 .nat := .cut body (argument 2)

private def readEndpoint (term : Expression [] 1 .nat) (side : Bool) : Code :=
  ((term.reindex (CubeSub.close side)).readback.read CubeSub.identity).normalizeWithEta.result.print

#guard applied.compile.isSome
#guard contracted.compile.isSome
#guard readEndpoint applied false == (number (Γ := []) (d := 0) 2).print
#guard readEndpoint contracted false == (number (Γ := []) (d := 0) 2).print
#guard readEndpoint applied true == (number (Γ := []) (d := 0) 4).print
#guard readEndpoint contracted true == (number (Γ := []) (d := 0) 4).print
#guard !((Expression.cut (supplied (.zero : Term [.nat] 1 .nat)) (argument 99)).compile).isSome

end Examples

end OpenPath
end Guarded
end NatCubical.HigherRecursion
