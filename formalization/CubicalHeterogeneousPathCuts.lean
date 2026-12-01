import CubicalLocalPathCuts

namespace NatCubical.DependentVectors.HeterogeneousPathCuts

open BoundSides (Dimension)
open SimpleFunctions (Ty)

/-- One checked path assumption, including its actual dependent line
    telescope and both authenticated endpoint terms. -/
structure Signature where
  ordinary : List Ty
  dims : Nat
  lineContext : LocalContext ordinary (dims+1)
  family : Family ordinary (dims+1)
  boundary : PathBoundary lineContext family

abbrev Signature.Path (s : Signature) := DependentPath s.boundary

/-- A genuinely mixed change of one path signature. Its range boundary
    is computed by acting on the old two checked endpoints. -/
structure MixedArrow (source : Signature) where
  ordinary : List Ty
  dims : Nat
  lineContext : LocalContext ordinary (dims+1)
  subst : PathMixedSubstitution source.lineContext lineContext

def MixedArrow.target {source : Signature} (arrow : MixedArrow source) : Signature where
  ordinary := arrow.ordinary
  dims := arrow.dims
  lineContext := arrow.lineContext
  family := (source.family.reindex arrow.subst.exterior.lift).subst arrow.subst.terms
  boundary := source.boundary.substMixed arrow.subst

def MixedArrow.apply {source : Signature} (arrow : MixedArrow source) (path : source.Path) : arrow.target.Path :=
  path.substMixed arrow.subst

inductive Slot : List Signature → Signature → Type
  | here : Slot (sig :: scope) sig
  | there (previous : Slot scope sig) : Slot (other :: scope) sig

abbrev Assignment (scope : List Signature) (Value : Signature → Type) :=
  ∀ {sig}, Slot scope sig → Value sig

def Assignment.extend {Value : Signature → Type} (before : Assignment scope Value) (value : Value bound) :
    Assignment (bound :: scope) Value := fun {_} slot =>
  match slot with
  | .here => value
  | .there old => before old

def Assignment.map {First Next : Signature → Type} (before : Assignment scope First)
    (change : ∀ {sig}, First sig → Next sig) : Assignment scope Next :=
  fun slot => change (before slot)

theorem Assignment.map_extend {First Next : Signature → Type} (before : Assignment scope First)
    (change : ∀ {sig}, First sig → Next sig) (value : First supplied) :
    @Eq (Assignment (supplied :: scope) Next) (Assignment.map (before.extend value) change)
      (Assignment.extend (before.map change) (change value)) := by
  funext sig slot
  cases slot <;> rfl

inductive PathTerm : List Signature → Signature → Type
  | hyp (slot : Slot scope sig) : PathTerm scope sig
  | abs (value : sig.Path) : PathTerm scope sig
  | mixed (arrow : MixedArrow source) (path : PathTerm scope source) : PathTerm scope arrow.target
  | cut (value : PathTerm scope supplied) (body : PathTerm (supplied :: scope) sig) : PathTerm scope sig

/-- A blocked mixed operation is a typed spine on a free path slot.
    The sequence records the actual intermediate checked signatures. -/
inductive PathNeutral (scope : List Signature) : Signature → Type
  | hyp (slot : Slot scope sig) : PathNeutral scope sig
  | mixed (arrow : MixedArrow source) (head : PathNeutral scope source) : PathNeutral scope arrow.target

inductive PathHead (scope : List Signature) (sig : Signature) where
  | ready (path : sig.Path)
  | neutral (path : PathNeutral scope sig)

def PathNeutral.eval (neutral : PathNeutral scope sig) (paths : Assignment scope Signature.Path) : sig.Path :=
  match neutral with
  | .hyp slot => paths slot
  | .mixed arrow head => arrow.apply (head.eval paths)

def PathHead.eval (head : PathHead scope sig) (paths : Assignment scope Signature.Path) : sig.Path :=
  match head with
  | .ready path => path
  | .neutral spine => spine.eval paths

def PathHead.hyp (slot : Slot scope sig) : PathHead scope sig :=
  .neutral (.hyp slot)

def PathHead.mixed (arrow : MixedArrow source) (head : PathHead scope source) : PathHead scope arrow.target :=
  match head with
  | .ready path => .ready (arrow.apply path)
  | .neutral path => .neutral (.mixed arrow path)

theorem PathHead.eval_mixed (arrow : MixedArrow source) (head : PathHead scope source)
    (paths : Assignment scope Signature.Path) :
    (head.mixed arrow).eval paths = arrow.apply (head.eval paths) := by
  cases head <;> rfl

def PathTerm.eval {sig : Signature} (term : PathTerm scope sig) (paths : Assignment scope Signature.Path) : sig.Path :=
  match term with
  | .hyp slot => paths slot
  | .abs path => path
  | .mixed arrow source => arrow.apply (source.eval paths)
  | .cut value body => body.eval (paths.extend (value.eval paths))

def PathTerm.eliminate (term : PathTerm source sig) (paths : Assignment source (PathHead target)) : PathHead target sig :=
  match term with
  | .hyp slot => paths slot
  | .abs path => .ready path
  | .mixed arrow child => (child.eliminate paths).mixed arrow
  | .cut value body => body.eliminate (paths.extend (value.eliminate paths))

theorem PathTerm.eliminate_eval (term : PathTerm source sig) (env : Assignment source (PathHead target))
    (paths : Assignment target Signature.Path) :
    (term.eliminate env).eval paths = term.eval (fun slot => (env slot).eval paths) := by
  induction term with
  | hyp => rfl
  | abs => rfl
  | mixed arrow child ih =>
    simp only [PathTerm.eval, PathTerm.eliminate, PathHead.eval_mixed, ih]
  | cut value body ihValue ihBody =>
    simp only [PathTerm.eval, PathTerm.eliminate, ihBody]
    congr 1
    funext sig slot
    cases slot with
    | here => exact ihValue env
    | there _ => rfl

def PathNeutral.replace (head : PathNeutral source sig) (env : Assignment source (PathHead target)) :
    PathHead target sig :=
  match head with
  | .hyp slot => env slot
  | .mixed arrow path => (path.replace env).mixed arrow

def PathHead.replace (head : PathHead source sig) (env : Assignment source (PathHead target)) :
    PathHead target sig :=
  match head with
  | .ready path => .ready path
  | .neutral spine => spine.replace env

theorem PathHead.replace_mixed (head : PathHead first source) (arrow : MixedArrow source)
    (env : Assignment first (PathHead next)) :
    (head.mixed arrow).replace env = (head.replace env).mixed arrow := by
  cases head <;> rfl

theorem PathTerm.eliminate_comp (term : PathTerm source sig) (first : Assignment source (PathHead middle))
    (next : Assignment middle (PathHead target)) :
    (term.eliminate first).replace next = term.eliminate (fun slot => (first slot).replace next) := by
  induction term with
  | hyp => rfl
  | abs => rfl
  | mixed arrow child ih =>
    simp only [PathTerm.eliminate, PathHead.replace_mixed, ih]
  | cut value body ihValue ihBody =>
    simp only [PathTerm.eliminate, ihBody]
    congr 1
    funext sig slot
    cases slot with
    | here => exact ihValue first
    | there _ => rfl

structure Request where
  signature : Signature
  argument : Dimension signature.dims

abbrev Request.Term (request : Request) :=
  PathCuts.Applied request.signature.lineContext request.signature.family request.argument

inductive NormalUse (scope : List Signature) (request : Request) where
  | computed (term : request.Term) (normal : ∀ next, ¬ LocalContextStep term next)
  | neutral (head : PathNeutral scope request.signature)
      (interior : request.argument ≠ .bottom ∧ request.argument ≠ .top)

def NormalUse.eval (use : NormalUse scope request) (paths : Assignment scope Signature.Path) : request.Term :=
  match use with
  | .computed term _ => term
  | .neutral head _ => (head.eval paths).apply request.argument

private def normalLocal (term : request.Term) : NormalUse scope request :=
  .computed (normalizeLocalContext term).result (normalizeLocalContext term).normal

private def nonendpoint (head : PathHead scope sig) (argument : Dimension sig.dims)
    (interior : argument ≠ .bottom ∧ argument ≠ .top) : NormalUse scope ⟨sig, argument⟩ :=
  match head with
  | .ready path => normalLocal (path.apply argument)
  | .neutral path => .neutral path interior

def normalizeUse (head : PathHead scope sig) : (argument : Dimension sig.dims) → NormalUse scope ⟨sig, argument⟩
  | .bottom => normalLocal (sig.boundary.endpoint false)
  | .top => normalLocal (sig.boundary.endpoint true)
  | .literal name signed => nonendpoint head (.literal name signed) ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | .meet left right => nonendpoint head (.meet left right) ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | .join left right => nonendpoint head (.join left right) ⟨(by intro h; cases h), (by intro h; cases h)⟩

private theorem nonendpoint_sound (head : PathHead scope sig) (argument : Dimension sig.dims)
    (interior : argument ≠ .bottom ∧ argument ≠ .top) (paths : Assignment scope Signature.Path) :
    LocalDirectedConversion ((head.eval paths).apply argument) ((nonendpoint head argument interior).eval paths) := by
  cases head with
  | ready path => exact reductionPath_equation (normalizeLocalContext (path.apply argument)).reached
  | neutral head => exact .refl _

theorem normalizeUse_sound (head : PathHead scope sig) (argument : Dimension sig.dims)
    (paths : Assignment scope Signature.Path) :
    LocalDirectedConversion ((head.eval paths).apply argument) ((normalizeUse head argument).eval paths) := by
  cases argument with
  | bottom =>
    exact ((head.eval paths).apply_endpoint false).trans
      (reductionPath_equation (normalizeLocalContext (sig.boundary.endpoint false)).reached)
  | top =>
    exact ((head.eval paths).apply_endpoint true).trans
      (reductionPath_equation (normalizeLocalContext (sig.boundary.endpoint true)).reached)
  | literal name signed => exact nonendpoint_sound head _ _ paths
  | meet left right => exact nonendpoint_sound head _ _ paths
  | join left right => exact nonendpoint_sound head _ _ paths

inductive Batch : List Signature → List Request → Type
  | nil : Batch scope []
  | use (head : PathTerm scope sig) (argument : Dimension sig.dims) (rest : Batch scope requests) :
      Batch scope (⟨sig, argument⟩ :: requests)
  | cut (value : PathTerm scope sig) (body : Batch (sig :: scope) requests) : Batch scope requests

inductive NormalBatch (scope : List Signature) : List Request → Type
  | nil : NormalBatch scope []
  | cons (head : NormalUse scope request) (rest : NormalBatch scope requests) :
      NormalBatch scope (request :: requests)

inductive Results : List Request → Type
  | nil : Results []
  | cons (value : request.Term) (rest : Results requests) : Results (request :: requests)

inductive Results.Equivalent : {requests : List Request} → Results requests → Results requests → Prop
  | nil : Results.Equivalent .nil .nil
  | cons (head : LocalDirectedConversion left right) (tail : Results.Equivalent before after) :
      Results.Equivalent (.cons left before) (.cons right after)

def Batch.eval (batch : Batch scope requests) (paths : Assignment scope Signature.Path) : Results requests :=
  match batch with
  | .nil => .nil
  | .use head argument rest => .cons ((head.eval paths).apply argument) (rest.eval paths)
  | .cut value body => body.eval (paths.extend (value.eval paths))

def NormalBatch.eval (batch : NormalBatch scope requests) (paths : Assignment scope Signature.Path) : Results requests :=
  match batch with
  | .nil => .nil
  | .cons use rest => .cons (use.eval paths) (rest.eval paths)

def Batch.eliminate (batch : Batch source requests) (paths : Assignment source (PathHead target)) :
    NormalBatch target requests :=
  match batch with
  | .nil => .nil
  | .use head argument rest => .cons (normalizeUse (head.eliminate paths) argument) (rest.eliminate paths)
  | .cut value body => body.eliminate (paths.extend (value.eliminate paths))

theorem Batch.eliminate_sound (batch : Batch source requests) (env : Assignment source (PathHead target))
    (paths : Assignment target Signature.Path) :
    Results.Equivalent (batch.eval (fun slot => (env slot).eval paths)) ((batch.eliminate env).eval paths) := by
  induction batch with
  | nil => exact .nil
  | use head argument rest ih =>
    apply Results.Equivalent.cons
    · rw [← head.eliminate_eval env paths]
      exact normalizeUse_sound (head.eliminate env) argument paths
    · exact ih env
  | cut value body ih =>
    let toPath : ∀ {sig}, PathHead target sig → sig.Path := fun head => head.eval paths
    have agrees := env.map_extend toPath (value.eliminate env)
    have headEq := value.eliminate_eval env paths
    change toPath (value.eliminate env) = value.eval (env.map toPath) at headEq
    rw [headEq] at agrees
    have fromBody := ih (env.extend (value.eliminate env))
    change Results.Equivalent (body.eval (Assignment.extend (env.map toPath) (value.eval (env.map toPath))))
      ((body.eliminate (env.extend (value.eliminate env))).eval paths)
    rw [← agrees]
    exact fromBody

def eliminateCuts (batch : Batch scope requests) : NormalBatch scope requests :=
  batch.eliminate PathHead.hyp

theorem eliminateCuts_sound (batch : Batch scope requests) (paths : Assignment scope Signature.Path) :
    Results.Equivalent (batch.eval paths) ((eliminateCuts batch).eval paths) :=
  batch.eliminate_sound PathHead.hyp paths

def NormalUse.replace (use : NormalUse source request) (env : Assignment source (PathHead target)) :
    NormalUse target request :=
  match use with
  | .computed term normal => .computed term normal
  | .neutral spine interior => nonendpoint (spine.replace env) request.argument interior

theorem normalizeUse_replace (head : PathHead source sig) (argument : Dimension sig.dims)
    (env : Assignment source (PathHead target)) :
    (normalizeUse head argument).replace env = normalizeUse (head.replace env) argument := by
  cases argument <;> cases head <;> rfl

def NormalBatch.replace (batch : NormalBatch source requests) (env : Assignment source (PathHead target)) :
    NormalBatch target requests :=
  match batch with
  | .nil => .nil
  | .cons head rest => .cons (head.replace env) (rest.replace env)

theorem Batch.eliminate_comp (batch : Batch source requests) (first : Assignment source (PathHead middle))
    (next : Assignment middle (PathHead target)) :
    (batch.eliminate first).replace next = batch.eliminate (fun slot => (first slot).replace next) := by
  induction batch with
  | nil => rfl
  | use path argument rest ih =>
    simp only [Batch.eliminate, NormalBatch.replace, normalizeUse_replace, PathTerm.eliminate_comp, ih]
  | cut argument body ih =>
    let move : ∀ {sig}, PathHead middle sig → PathHead target sig := fun head => head.replace next
    have composed := first.map_extend move (argument.eliminate first)
    have arg := argument.eliminate_comp first next
    change move (argument.eliminate first) = argument.eliminate (Assignment.map first move) at arg
    rw [arg] at composed
    rw [Batch.eliminate, ih]
    change body.eliminate (Assignment.map (first.extend (argument.eliminate first)) move) =
      body.eliminate (Assignment.extend (Assignment.map first move) (argument.eliminate (Assignment.map first move)))
    rw [composed]

theorem eliminateCuts_headCut (argument : PathTerm scope sig) (body : Batch (sig :: scope) requests) :
    eliminateCuts (.cut argument body) =
      (eliminateCuts body).replace (Assignment.extend PathHead.hyp (argument.eliminate PathHead.hyp)) :=
  (body.eliminate_comp PathHead.hyp (Assignment.extend PathHead.hyp (argument.eliminate PathHead.hyp))).symm

private theorem PathNeutral.noClosed (spine : PathNeutral [] sig) : False :=
  match spine with
  | .hyp slot => nomatch slot
  | .mixed _ before => before.noClosed
termination_by structural spine

def NormalBatch.allComputed (batch : NormalBatch scope requests) : Bool :=
  match batch with
  | .nil => true
  | .cons (.computed _ _) rest => rest.allComputed
  | .cons (.neutral _ _) _ => false

theorem NormalBatch.closed_allComputed (batch : NormalBatch [] requests) : batch.allComputed = true := by
  induction batch with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | computed _ _ => exact ih
    | neutral spine _ => exact spine.noClosed.elim

/-- Each typed mixed action is a unary dependency node, while each
    shared cut reads both the supplied head and its continuation. -/
def PathTerm.compile (term : PathTerm source sig) (target : List Signature) :
    ReadyCuts.Rooted (Assignment source (PathHead target) → PathHead target sig) :=
  match term with
  | .hyp slot => .atom (fun before => before slot)
  | .abs path => .atom (fun _ => .ready path)
  | .mixed arrow child => (child.compile target).map (fun finish env => (finish env).mixed arrow)
  | .cut value body => (value.compile target).map₂ (body.compile target)
      (fun supply rest env => rest (env.extend (supply env)))

theorem PathTerm.compile_canonical (term : PathTerm source sig) (target : List Signature)
    (env : Assignment source (PathHead target)) :
    (term.compile target).canonical env = term.eliminate env := by
  induction term with
  | hyp => simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_atom]
  | abs => simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_atom]
  | mixed arrow child ih =>
    simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_map, ih]
  | cut value body ihValue ihBody =>
    simp only [PathTerm.compile, PathTerm.eliminate, ReadyCuts.Rooted.canonical_map₂, ihValue, ihBody]

def Batch.compile (batch : Batch source requests) (target : List Signature) :
    ReadyCuts.Rooted (Assignment source (PathHead target) → NormalBatch target requests) :=
  match batch with
  | .nil => .atom (fun _ => .nil)
  | .use head argument rest => (head.compile target).map₂ (rest.compile target)
      (fun value tail env => .cons (normalizeUse (value env) argument) (tail env))
  | .cut value body => (value.compile target).map₂ (body.compile target)
      (fun supply rest env => rest (env.extend (supply env)))

theorem Batch.compile_canonical (batch : Batch source requests) (target : List Signature)
    (env : Assignment source (PathHead target)) :
    (batch.compile target).canonical env = batch.eliminate env := by
  induction batch with
  | nil => simp only [Batch.compile, Batch.eliminate, ReadyCuts.Rooted.canonical_atom]
  | use head argument rest ih =>
    simp only [Batch.compile, Batch.eliminate, ReadyCuts.Rooted.canonical_map₂, PathTerm.compile_canonical, ih]
  | cut value body ih =>
    simp only [Batch.compile, Batch.eliminate, ReadyCuts.Rooted.canonical_map₂, PathTerm.compile_canonical, ih]

def Batch.compileElimination (batch : Batch scope requests) : ReadyCuts.Rooted (NormalBatch scope requests) :=
  (batch.compile scope).map (fun finish => finish PathHead.hyp)

theorem Batch.compileElimination_terminal (batch : Batch scope requests)
    {state : ReadyCuts.State batch.compileElimination.program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial batch.compileElimination.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values batch.compileElimination.root).map (cast batch.compileElimination.resultType) =
      some (eliminateCuts batch) := by
  rw [batch.compileElimination.terminal_value reachable terminal]
  simp only [Batch.compileElimination, ReadyCuts.Rooted.canonical_map, Batch.compile_canonical, eliminateCuts]

namespace Examples

open BoundSides (CubeSub Expr Typed)
open SimpleFunctions (Environment)

private def nativeLine : LocalTerm [] 2 [.base .nat] (.base .nat) :=
  .var .here

private def natSignature : Signature :=
  ⟨[], 1, [.base .nat], .base .nat, ⟨fun side => nativeLine.reindex (CubeSub.close side)⟩⟩

private def natPath : natSignature.Path :=
  ⟨nativeLine, fun _ => .refl _⟩

private def replaceLocal : MixedArrow natSignature where
  ordinary := []
  dims := 0
  lineContext := []
  subst := ⟨CubeSub.close true, Environment.identity,
    LocalAssignment.single (.inherited (.base natZero))⟩

private def weakenExterior : MixedArrow replaceLocal.target where
  ordinary := []
  dims := 1
  lineContext := []
  subst := ⟨CubeSub.weaken, Environment.identity, fun slot => nomatch slot⟩

private def vectorIndexLine : Expr 1 1 := .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem vectorIndexTyped : Typed vectorIndexLine :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def length : NatIndex [.nat] 1 := .natOp vectorIndexLine vectorIndexTyped (fun _ => .var .here)

private def vectorLine : LocalTerm [.nat] 1 [] (.vec length) :=
  .replicate length (.inherited (.base (.var .here)))

private def vectorSignature : Signature :=
  ⟨[.nat], 0, [], .vec length, ⟨fun side => vectorLine.reindex (CubeSub.close side)⟩⟩

private def vectorPath : vectorSignature.Path :=
  ⟨vectorLine, fun _ => .refl _⟩

private def exteriorParameter : Dimension weakenExterior.target.dims :=
  .literal (show Fin 1 from 0) true

def requests : List Request :=
  [⟨weakenExterior.target, .top⟩, ⟨weakenExterior.target, exteriorParameter⟩, ⟨vectorSignature, .bottom⟩]

def openProgram : Batch [natSignature, vectorSignature] requests :=
  .cut (.mixed weakenExterior (.mixed replaceLocal (.hyp .here)))
    (.cut (.hyp (.there (.there .here)))
      (.use (.hyp (.there .here)) .top
        (.use (.hyp (.there .here)) exteriorParameter
          (.use (.hyp .here) .bottom .nil))))

private def mixedDepth : PathNeutral scope sig → Nat
  | .hyp _ => 0
  | .mixed _ head => mixedDepth head + 1

private def retainsOnlyMappedInterior : NormalBatch [natSignature, vectorSignature] requests → Bool
  | .cons (.computed _ _) (.cons (.neutral spine _) (.cons (.computed _ _) .nil)) =>
    mixedDepth spine == 2
  | _ => false

private def supplied : Assignment [natSignature, vectorSignature] (PathHead []) := fun slot =>
  match slot with
  | .here => .ready natPath
  | .there .here => .ready vectorPath
  | .there (.there absent) => nomatch absent

/-- The two checked boundaries have different ambient telescopes and
    dimensions. After the first path's local variable is replaced and
    its exterior coordinate is closed and then weakened, its endpoint
    computes, while its interior remains an exact two-action spine. -/
theorem heterogeneousMixedNeutral_fixture :
    retainsOnlyMappedInterior (eliminateCuts openProgram) = true ∧
      ((eliminateCuts openProgram).replace supplied).allComputed = true :=
  ⟨rfl, ((eliminateCuts openProgram).replace supplied).closed_allComputed⟩

#guard retainsOnlyMappedInterior (eliminateCuts openProgram)
#guard ((eliminateCuts openProgram).replace supplied).allComputed
#guard (openProgram.eliminate supplied).allComputed

end Examples

end NatCubical.DependentVectors.HeterogeneousPathCuts
