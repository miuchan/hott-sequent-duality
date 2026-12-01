import CubicalMixedPaths

namespace NatCubical.DependentVectors.PathCuts

open BoundSides (Dimension)
open SimpleFunctions (Ty ReductionPath)

section

variable {Γ : List Ty} {d : Nat} {lineContext : LocalContext Γ (d+1)}
  {family : Family Γ (d+1)}
variable {boundary : PathBoundary lineContext family}

/-- A path may be introduced by an actual checked abstraction, read
    from a path hypothesis, or supplied by an explicit ordinary cut. -/
inductive PathTerm (boundary : PathBoundary lineContext family) : Nat → Type
  | hyp (slot : Fin n) : PathTerm boundary n
  | abs (path : DependentPath boundary) : PathTerm boundary n
  | cut (argument : PathTerm boundary n) (body : PathTerm boundary (n+1)) : PathTerm boundary n

inductive PathHead (boundary : PathBoundary lineContext family) (n : Nat) where
  | hyp (slot : Fin n)
  | abs (path : DependentPath boundary)

def PathHead.eval (head : PathHead boundary n) (paths : Fin n → DependentPath boundary) :
    DependentPath boundary :=
  match head with
  | .hyp slot => paths slot
  | .abs path => path

def PathTerm.eval (term : PathTerm boundary n) (paths : Fin n → DependentPath boundary) :
    DependentPath boundary :=
  match term with
  | .hyp slot => paths slot
  | .abs path => path
  | .cut argument body => body.eval (Fin.cases (argument.eval paths) paths)

/-- Hereditary ordinary replacement. Cut arguments are resolved to
    heads before the continuation reads the extended environment. -/
def PathTerm.eliminate (term : PathTerm boundary n) (env : Fin n → PathHead boundary m) : PathHead boundary m :=
  match term with
  | .hyp slot => env slot
  | .abs path => .abs path
  | .cut argument body => body.eliminate (Fin.cases (argument.eliminate env) env)

theorem PathTerm.eliminate_eval (term : PathTerm boundary n) (env : Fin n → PathHead boundary m)
    (paths : Fin m → DependentPath boundary) :
    (term.eliminate env).eval paths = term.eval (fun slot => (env slot).eval paths) := by
  induction term with
  | hyp slot => rfl
  | abs path => rfl
  | cut argument body ihArgument ihBody =>
    simp only [PathTerm.eliminate, PathTerm.eval, ihBody]
    congr 1
    funext slot
    exact Fin.cases (ihArgument env) (fun _ => rfl) slot

abbrev Applied (lineContext : LocalContext Γ (d+1)) (family : Family Γ (d+1))
    (argument : Dimension d) :=
  LocalTerm Γ d (lineContext.reindex (pathArgument argument)) (family.reindex (pathArgument argument))

/-- A normal application is a cut-free local result, or the application
    of a free path hypothesis to an argument not written as an endpoint. -/
inductive NormalUse (boundary : PathBoundary lineContext family) (n : Nat) (argument : Dimension d) where
  | computed (term : Applied lineContext family argument)
      (normal : ∀ next, ¬ LocalContextStep term next)
  | neutral (head : Fin n) (interior : argument ≠ .bottom ∧ argument ≠ .top)

def NormalUse.eval (use : NormalUse boundary n argument) (paths : Fin n → DependentPath boundary) :
    Applied lineContext family argument :=
  match use with
  | .computed term _ => term
  | .neutral slot _ => (paths slot).apply argument

private def normalLocal (term : Applied lineContext family argument) : NormalUse boundary n argument :=
  .computed (normalizeLocalContext term).result (normalizeLocalContext term).normal

private def normalizeInterior (head : PathHead boundary n) (argument : Dimension d)
    (interior : argument ≠ .bottom ∧ argument ≠ .top) : NormalUse boundary n argument :=
  match head with
  | .hyp slot => .neutral slot interior
  | .abs path => normalLocal (path.apply argument)

def normalizeUse (head : PathHead boundary n) : (argument : Dimension d) → NormalUse boundary n argument
  | .bottom => normalLocal (boundary.endpoint false)
  | .top => normalLocal (boundary.endpoint true)
  | .literal name signed => normalizeInterior head (.literal name signed) ⟨(by intro impossible; cases impossible), (by intro impossible; cases impossible)⟩
  | .meet left right => normalizeInterior head (.meet left right) ⟨(by intro impossible; cases impossible), (by intro impossible; cases impossible)⟩
  | .join left right => normalizeInterior head (.join left right) ⟨(by intro impossible; cases impossible), (by intro impossible; cases impossible)⟩

private theorem normalizeInterior_sound (head : PathHead boundary n) (argument : Dimension d)
    (interior : argument ≠ .bottom ∧ argument ≠ .top) (paths : Fin n → DependentPath boundary) :
    LocalDirectedConversion ((head.eval paths).apply argument)
      ((normalizeInterior head argument interior).eval paths) := by
  cases head with
  | hyp slot => exact .refl _
  | abs path => exact reductionPath_equation (normalizeLocalContext (path.apply argument)).reached

theorem normalizeUse_sound (head : PathHead boundary n) (argument : Dimension d)
    (paths : Fin n → DependentPath boundary) :
    LocalDirectedConversion ((head.eval paths).apply argument) ((normalizeUse head argument).eval paths) := by
  cases argument with
  | bottom =>
    exact ((head.eval paths).apply_endpoint false).trans
      (reductionPath_equation (normalizeLocalContext (boundary.endpoint false)).reached)
  | top =>
    exact ((head.eval paths).apply_endpoint true).trans
      (reductionPath_equation (normalizeLocalContext (boundary.endpoint true)).reached)
  | literal name signed => exact normalizeInterior_sound head (.literal name signed) _ paths
  | meet left right => exact normalizeInterior_sound head (.meet left right) _ paths
  | join left right => exact normalizeInterior_sound head (.join left right) _ paths

/-- A shared path cut may feed several applications with distinct
    dependent result families. The output index records their ordered
    argument list, not an erased homogeneous collection. -/
inductive PathBatch (boundary : PathBoundary lineContext family) : Nat → List (Dimension d) → Type
  | nil (n : Nat) : PathBatch boundary n []
  | use (path : PathTerm boundary n) (argument : Dimension d) (rest : PathBatch boundary n arguments) :
      PathBatch boundary n (argument :: arguments)
  | cut (argument : PathTerm boundary n) (body : PathBatch boundary (n+1) arguments) : PathBatch boundary n arguments

inductive NormalBatch (boundary : PathBoundary lineContext family) (n : Nat) : List (Dimension d) → Type
  | nil : NormalBatch boundary n []
  | cons (use : NormalUse boundary n argument) (rest : NormalBatch boundary n arguments) :
      NormalBatch boundary n (argument :: arguments)

inductive Applications (lineContext : LocalContext Γ (d+1)) (family : Family Γ (d+1)) :
    List (Dimension d) → Type
  | nil : Applications lineContext family []
  | cons (value : Applied lineContext family argument) (tail : Applications lineContext family arguments) :
      Applications lineContext family (argument :: arguments)

inductive Applications.Equivalent : {args : List (Dimension d)} → Applications lineContext family args →
    Applications lineContext family args → Prop
  | nil : Applications.Equivalent .nil .nil
  | cons (first : LocalDirectedConversion left right) (tail : Applications.Equivalent before after) :
      Applications.Equivalent (.cons left before) (.cons right after)

def PathBatch.eval (batch : PathBatch boundary n args) (paths : Fin n → DependentPath boundary) :
    Applications lineContext family args :=
  match batch with
  | .nil _ => .nil
  | .use path argument rest => .cons ((path.eval paths).apply argument) (rest.eval paths)
  | .cut argument body => body.eval (Fin.cases (argument.eval paths) paths)

def NormalBatch.eval (batch : NormalBatch boundary n args) (paths : Fin n → DependentPath boundary) :
    Applications lineContext family args :=
  match batch with
  | .nil => .nil
  | .cons use rest => .cons (use.eval paths) (rest.eval paths)

def PathBatch.eliminate (batch : PathBatch boundary n args) (env : Fin n → PathHead boundary m) :
    NormalBatch boundary m args :=
  match batch with
  | .nil _ => .nil
  | .use path argument rest => .cons (normalizeUse (path.eliminate env) argument) (rest.eliminate env)
  | .cut argument body => body.eliminate (Fin.cases (argument.eliminate env) env)

theorem PathBatch.eliminate_sound (batch : PathBatch boundary n args) (env : Fin n → PathHead boundary m)
    (paths : Fin m → DependentPath boundary) :
    Applications.Equivalent (batch.eval (fun i => (env i).eval paths)) ((batch.eliminate env).eval paths) := by
  induction batch with
  | nil => exact .nil
  | use path argument rest ih =>
    apply Applications.Equivalent.cons
    · rw [← path.eliminate_eval env paths]
      exact normalizeUse_sound (path.eliminate env) argument paths
    · exact ih env
  | cut argument body ih =>
    have agrees :
        (fun i => ((Fin.cases (argument.eliminate env) env : Fin _ → PathHead boundary m) i).eval paths) =
          Fin.cases (argument.eval (fun i => (env i).eval paths)) (fun i => (env i).eval paths) := by
      funext i
      exact Fin.cases (argument.eliminate_eval env paths) (fun _ => rfl) i
    simpa only [PathBatch.eval, PathBatch.eliminate, ← agrees] using ih (Fin.cases (argument.eliminate env) env)

/-- Eliminate every path cut in arbitrary open contexts. Any remaining
    head is a free hypothesis, and every ready local term is normalized. -/
def eliminateCuts (batch : PathBatch boundary n args) : NormalBatch boundary n args :=
  batch.eliminate PathHead.hyp

theorem eliminateCuts_sound (batch : PathBatch boundary n args) (paths : Fin n → DependentPath boundary) :
    Applications.Equivalent (batch.eval paths) ((eliminateCuts batch).eval paths) :=
  batch.eliminate_sound PathHead.hyp paths

def PathHead.replace (head : PathHead boundary n) (env : Fin n → PathHead boundary m) :
    PathHead boundary m :=
  match head with
  | .hyp slot => env slot
  | .abs path => .abs path

theorem PathTerm.eliminate_comp (term : PathTerm boundary n)
    (first : Fin n → PathHead boundary m) (next : Fin m → PathHead boundary k) :
    (term.eliminate first).replace next = term.eliminate (fun i => (first i).replace next) := by
  induction term with
  | hyp slot => rfl
  | abs path => rfl
  | cut argument body ihArg ihBody =>
    simp only [PathTerm.eliminate, ihBody]
    congr 1
    funext slot
    exact Fin.cases (ihArg first) (fun _ => rfl) slot

/-- Once a formerly neutral head has a checked path replacement, replay
    that actual application; already computed local codes stay fixed. -/
def NormalUse.replace (use : NormalUse boundary n argument) (env : Fin n → PathHead boundary m) :
    NormalUse boundary m argument :=
  match use with
  | .computed term normal => .computed term normal
  | .neutral slot interior => normalizeInterior (env slot) argument interior

theorem normalizeUse_replace (head : PathHead boundary n) (argument : Dimension d)
    (env : Fin n → PathHead boundary m) :
    (normalizeUse head argument).replace env = normalizeUse (head.replace env) argument := by
  cases argument <;> cases head <;> rfl

def NormalBatch.replace (batch : NormalBatch boundary n args) (env : Fin n → PathHead boundary m) :
    NormalBatch boundary m args :=
  match batch with
  | .nil => .nil
  | .cons first tail => .cons (first.replace env) (tail.replace env)

theorem PathBatch.eliminate_comp (batch : PathBatch boundary n args)
    (first : Fin n → PathHead boundary m) (next : Fin m → PathHead boundary k) :
    (batch.eliminate first).replace next = batch.eliminate (fun i => (first i).replace next) := by
  induction batch with
  | nil => rfl
  | use path argument rest ih =>
    simp only [PathBatch.eliminate, NormalBatch.replace, normalizeUse_replace,
      PathTerm.eliminate_comp, ih]
  | cut argument body ih =>
    simp only [PathBatch.eliminate, ih]
    congr 1
    funext slot
    exact Fin.cases (argument.eliminate_comp first next) (fun _ => rfl) slot

/-- The principal cut is literal hereditary replacement in the normal
    continuation, even when it shares the supplied path several times. -/
theorem eliminateCuts_headCut (argument : PathTerm boundary n) (body : PathBatch boundary (n+1) args) :
    eliminateCuts (.cut argument body) =
      (eliminateCuts body).replace (Fin.cases (argument.eliminate PathHead.hyp) PathHead.hyp) := by
  exact (body.eliminate_comp PathHead.hyp
    (Fin.cases (argument.eliminate PathHead.hyp) PathHead.hyp)).symm

/-- Compile proper source fields. A cut handler reads both the supplied
    head computation and the continuation before extending the environment. -/
def PathTerm.compile (term : PathTerm boundary n) (resultScope : Nat) :
    ReadyCuts.Rooted ((Fin n → PathHead boundary resultScope) → PathHead boundary resultScope) :=
  match term with
  | .hyp slot => .atom (fun env => env slot)
  | .abs path => .atom (fun _ => .abs path)
  | .cut argument body =>
    (argument.compile resultScope).map₂ (body.compile resultScope)
      (fun supply continuation env => continuation (Fin.cases (supply env) env))

theorem PathTerm.compile_canonical (term : PathTerm boundary n) (resultScope : Nat)
    (env : Fin n → PathHead boundary resultScope) :
    (term.compile resultScope).canonical env = term.eliminate env := by
  induction term with
  | hyp slot => simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_atom]
  | abs path => simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_atom]
  | cut argument body ihArg ihBody =>
    simp only [PathTerm.compile, ReadyCuts.Rooted.canonical_map₂, PathTerm.eliminate, ihArg, ihBody]

def PathBatch.compile (batch : PathBatch boundary n args) (resultScope : Nat) :
    ReadyCuts.Rooted ((Fin n → PathHead boundary resultScope) → NormalBatch boundary resultScope args) :=
  match batch with
  | .nil _ => .atom (fun _ => .nil)
  | .use path argument rest =>
    (path.compile resultScope).map₂ (rest.compile resultScope)
      (fun head tail env => .cons (normalizeUse (head env) argument) (tail env))
  | .cut argument body =>
    (argument.compile resultScope).map₂ (body.compile resultScope)
      (fun supply continuation env => continuation (Fin.cases (supply env) env))

theorem PathBatch.compile_canonical (batch : PathBatch boundary n args) (resultScope : Nat)
    (env : Fin n → PathHead boundary resultScope) :
    (batch.compile resultScope).canonical env = batch.eliminate env := by
  induction batch with
  | nil => simp only [PathBatch.compile, PathBatch.eliminate, ReadyCuts.Rooted.canonical_atom]
  | use path argument rest ih =>
    simp only [PathBatch.compile, ReadyCuts.Rooted.canonical_map₂, PathBatch.eliminate,
      PathTerm.compile_canonical, ih]
  | cut argument body ih =>
    simp only [PathBatch.compile, ReadyCuts.Rooted.canonical_map₂, PathBatch.eliminate,
      PathTerm.compile_canonical, ih]

def PathBatch.compileElimination (batch : PathBatch boundary n args) : ReadyCuts.Rooted (NormalBatch boundary n args) :=
  (batch.compile n).map (fun finish => finish PathHead.hyp)

theorem PathBatch.compileElimination_terminal (batch : PathBatch boundary n args)
    {state : ReadyCuts.State batch.compileElimination.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial batch.compileElimination.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values batch.compileElimination.root).map (cast batch.compileElimination.resultType) =
      some (eliminateCuts batch) := by
  rw [batch.compileElimination.terminal_value reached terminal]
  simp only [PathBatch.compileElimination, ReadyCuts.Rooted.canonical_map, PathBatch.compile_canonical, eliminateCuts]


def NormalBatch.allComputed (batch : NormalBatch boundary n args) : Bool :=
  match batch with
  | .nil => true
  | .cons (.computed _ _) tail => tail.allComputed
  | .cons (.neutral _ _) _ => false

theorem NormalBatch.closed_allComputed (batch : NormalBatch boundary 0 args) :
    batch.allComputed = true := by
  induction batch with
  | nil => rfl
  | cons first tail ih =>
    cases first with
    | computed _ _ => exact ih
    | neutral slot _ => exact Fin.elim0 slot

theorem eliminateCuts_closed (batch : PathBatch boundary 0 args) :
    (eliminateCuts batch).allComputed = true :=
  (eliminateCuts batch).closed_allComputed

variable {Δ : List Ty} {e : Nat} {nextContext : LocalContext Δ (e+1)}
  {nextFamily : Family Δ (e+1)} {nextBoundary : PathBoundary nextContext nextFamily}

def PathTerm.mapPaths (term : PathTerm boundary n)
    (change : DependentPath boundary → DependentPath nextBoundary) : PathTerm nextBoundary n :=
  match term with
  | .hyp slot => .hyp slot
  | .abs path => .abs (change path)
  | .cut argument body => .cut (argument.mapPaths change) (body.mapPaths change)

theorem PathTerm.eval_mapPaths (term : PathTerm boundary n)
    (change : DependentPath boundary → DependentPath nextBoundary) (paths : Fin n → DependentPath boundary) :
    (term.mapPaths change).eval (fun i => change (paths i)) = change (term.eval paths) := by
  induction term with
  | hyp => rfl
  | abs => rfl
  | cut argument body ihArgument ihBody =>
    simp only [PathTerm.mapPaths, PathTerm.eval, ihArgument]
    have mapped : (Fin.cases (change (argument.eval paths)) (fun i => change (paths i))) =
        fun i => change (Fin.cases (argument.eval paths) paths i) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [mapped, ihBody]

def PathBatch.mapPaths (batch : PathBatch boundary n args)
    (change : DependentPath boundary → DependentPath nextBoundary) (arguments : Dimension d → Dimension e) :
    PathBatch nextBoundary n (args.map arguments) :=
  match batch with
  | .nil size => .nil size
  | .use path argument rest =>
    .use (path.mapPaths change) (arguments argument) (rest.mapPaths change arguments)
  | .cut argument body => .cut (argument.mapPaths change) (body.mapPaths change arguments)

/-- The actual mixed substitution transports each supplied endpoint
    certificate before any free or shared application is eliminated. -/
def PathBatch.substMixed (batch : PathBatch boundary n args)
    (sub : PathMixedSubstitution lineContext nextContext) :
    PathBatch (boundary.substMixed sub) n (args.map (fun i => i.subst sub.exterior)) :=
  batch.mapPaths (fun path => path.substMixed sub) (fun argument => argument.subst sub.exterior)


end

namespace Examples

open BoundSides (CubeSub Expr Typed)
open SimpleFunctions (Environment)

private def movingLengthCode : Expr 1 2 :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem movingLengthTyped : Typed movingLengthCode :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def movingLength : NatIndex [.nat] 2 :=
  .natOp movingLengthCode movingLengthTyped (fun _ => .var .here)

private def vectorLine : LocalTerm [.nat] 2 [] (.vec movingLength) :=
  .replicate movingLength (.inherited (.base (.var .here)))

private def boundary : PathBoundary [] (.vec movingLength) :=
  ⟨fun side => vectorLine.reindex (CubeSub.close side)⟩

private def authenticated : DependentPath boundary :=
  ⟨vectorLine, fun _ => .refl _⟩

private def exteriorName : Dimension 1 := .literal 0 true

private def sharedOpen : PathBatch boundary 1 [.bottom, exteriorName, .top] :=
  .cut (.hyp 0)
    (.use (.hyp 0) .bottom (.use (.hyp 0) exteriorName (.use (.hyp 0) .top (.nil 2))))

private def nestedClosed : PathBatch boundary 0 [.bottom, exteriorName, .top] :=
  .cut (.cut (.abs authenticated) (.hyp 0))
    (.cut (.hyp 0) (.use (.hyp 0) .bottom (.use (.hyp 0) exteriorName (.use (.hyp 0) .top (.nil 2)))))

private def showsOneNeutral : NormalBatch boundary 1 [.bottom, exteriorName, .top] → Bool
  | .cons (.computed _ _) (.cons (.neutral slot _) (.cons (.computed _ _) .nil)) => slot.val == 0
  | _ => false

private def closesExterior : PathMixedSubstitution ([] : LocalContext [.nat] 2) ([] : LocalContext [.nat] 1) where
  exterior := CubeSub.close true
  terms := Environment.identity
  locals := fun name => nomatch name

#guard showsOneNeutral (eliminateCuts sharedOpen)
#guard (eliminateCuts nestedClosed).allComputed
#guard (eliminateCuts (sharedOpen.substMixed closesExterior)).allComputed

/-- The middle signed application is neutral on the original cube and
    computes without assigning the free path on the specialized cube. -/
theorem sharedCut_exposes_endpoint_after_substitution :
    showsOneNeutral (eliminateCuts sharedOpen) = true ∧
      (eliminateCuts (sharedOpen.substMixed closesExterior)).allComputed = true :=
  ⟨rfl, rfl⟩

end Examples


end NatCubical.DependentVectors.PathCuts
