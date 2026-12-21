import CubicalNativeSuppliedTerminal

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.ConstructorTerminals

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (markedRoots)
open RecursiveSystemTerms (pack)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private abbrev NoRoot (proof : NativeJudgement true scope a) :=
  ∀ next, ¬ Integrated.searchRoots.moves proof next

private def noNames : GeneratedFormation.Names where
  lookup := fun _ => none
  unique := fun left _ => by cases left

private def shapeChecks := Integrated.Partial.LocalChecks.generated (names := noNames) (fun _ => none)

private def rootCertificate (proof : NativeJudgement true scope a) : Option (PLift (NoRoot proof)) :=
  match shapeChecks.query proof with
  | some (.absent rejects) => some ⟨rejects⟩
  | _ => none

/-- Check the actual introduction tree. A leaf uses the existing
    supplied-proof test, and each constructor uses the integrated
    scheduler's syntactic negative together with its inspected children. -/
def accepted :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true scope a → Bool
  | _, _, current, _, _, .supplied form value =>
    (SuppliedTerminal.read (pack (.supplied (scope := current) form value))).isSome
  | _, _, _, _, _, .lambda form body => (rootCertificate (.lambda form body)).isSome && accepted body
  | _, _, _, _, _, .pair form left right =>
    (rootCertificate (.pair form left right)).isSome && (accepted left && accepted right)
  | _, _, _, _, _, .path body => (rootCertificate body.path).isSome && accepted body
  | _, _, _, _, _, .pathAt ends body fit =>
    (rootCertificate (.pathAt ends body fit)).isSome && (accepted body && (accepted (ends false) && accepted (ends true)))
  | _, _, _, _, _, .glue formed base part fit =>
    (rootCertificate (.glue formed base part fit)).isSome && (accepted base && accepted part)
  | _, _, _, _, _, .russell meaning code value =>
    (rootCertificate (.russell meaning code value)).isSome && (accepted code && accepted value)
  | _, _, _, _, _, _ => false
termination_by structural _ _ _ _ _ proof => proof

private theorem rejects_root (proof : NativeJudgement true scope a) (ready : accepted proof = true) :
    NoRoot proof := by
  intro next edge
  cases proof
  case supplied form =>
    have certificate := ((SuppliedTerminal.read (pack (.supplied (scope := scope) form a))).get ready).down
    exact certificate (pack next) (Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof (.root edge))))
  all_goals
    first
    | cases ready
    | exact (((rootCertificate _).get ((Bool.and_eq_true_iff.mp ready).1)).down _ edge)

private theorem excludes_contextual {roots : NativeJudgement.RootRelation}
    (exclude : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
      {before after : NativeJudgement true scope a}, accepted before = true → ¬ roots.moves before after)
    {before after : NativeJudgement true scope a} (edge : CompatibleStep roots before after) : accepted before ≠ true := by
  induction edge with
  | root move => exact fun ready => exclude ready move
  | lambda _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp ready).2
  | pairLeft _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).1
  | pairRight _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).2
  | path _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp ready).2
  | pathBody _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).1
  | pathEndpoint _ _ side _ _ ih =>
    intro ready
    have both := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).2
    cases side
    · exact ih (Bool.and_eq_true_iff.mp both).1
    · exact ih (Bool.and_eq_true_iff.mp both).2
  | glueBase _ _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).1
  | gluePart _ _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).2
  | russellCode _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).1
  | russellValue _ _ _ ih => exact fun ready => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).2
  | _ => exact Bool.false_ne_true

private theorem rejects_step {before after : NativeJudgement true scope a}
    (edge : CompatibleStep Integrated.searchRoots before after) : accepted before ≠ true :=
  excludes_contextual (fun ready move => rejects_root _ ready _ move) edge

theorem terminal {proof : NativeCutProof scope} (ready : accepted proof.proof = true) :
    ∀ next, ¬ Integrated.Full proof next := by
  intro next step
  obtain ⟨target, selected⟩ := Integrated.full_progress step
  cases Integrated.exact_iff_compatible.mp selected with
  | atProof edge => exact rejects_step edge ready

/-- A successful read certifies terminality for every rule of the full
    native relation, at every dependent proof position. -/
def read (proof : NativeCutProof scope) : Option (PLift (∀ next, ¬ Integrated.Full proof next)) :=
  if ready : accepted proof.proof = true then some ⟨terminal ready⟩ else none

theorem read_iff (proof : NativeCutProof scope) :
    (read proof).isSome = true ↔ accepted proof.proof = true := by
  unfold read
  split
  · rename_i ready
    exact ⟨fun _ => ready, fun _ => rfl⟩
  · rename_i denied
    exact ⟨(fun failed => by cases failed), fun ready => (denied ready).elim⟩

/-- Use a recognized constructor tree as a certified negative reply to
    the existing local scheduler. -/
def query : Integrated.Partial.Query := fun proof =>
  if ready : accepted proof = true then some (.absent (rejects_root proof ready)) else none

theorem query_of_accepted (proof : NativeJudgement true scope a) (ready : accepted proof = true) :
    ∃ absent, query proof = some (.absent absent) := by
  unfold query
  rw [dite_eq_left ready]
  exact ⟨_, rfl⟩

/-- Supply only missing constructor decisions, preserving any reply from
    the original local query. -/
def withTerminals (checks : Integrated.Partial.Query) : Integrated.Partial.Query :=
  fun proof => (checks proof).orElse fun _ => query proof

private theorem withTerminals_seen (checks : Integrated.Partial.Query)
    (proof : NativeJudgement true scope a) (ready : accepted proof = true) :
    (withTerminals checks proof).isSome = true := by
  unfold withTerminals
  dsimp only
  cases supplied : checks proof with
  | some inspection => rfl
  | none =>
    obtain ⟨absent, known⟩ := query_of_accepted proof ready
    rw [Option.orElse_none, known]
    rfl

private theorem trace_stationary {first last : NativeCutProof scope} (ready : accepted first.proof = true)
    (trace : SimpleFunctions.ReductionPath Integrated.Exact first last) : last = first := by
  cases trace with
  | refl => rfl
  | more step _ => exact (terminal ready _ (Integrated.exact_in_full step)).elim

/-- The ordinary integrated runner now reports a certified stop on every
    recognized introduction tree, even with an otherwise empty query. -/
theorem run_ready_terminal (checks : Integrated.Partial.Query) (source : NativeCutProof scope)
    (ready : accepted source.proof = true) :
    let searched := Integrated.Partial.run (withTerminals checks) source
    searched.last = source ∧ ∃ certificate, searched.stop = .terminal certificate := by
  dsimp only
  let searched := Integrated.Partial.run (withTerminals checks) source
  have same := trace_stationary ready searched.trace
  refine ⟨same, ?_⟩
  have latest : accepted searched.last.proof = true := by rw [same]; exact ready
  cases stopped : searched.stop with
  | terminal certificate => exact ⟨certificate, rfl⟩
  | pending occurrence =>
    have marked : CompatibleStep (markedRoots (Integrated.Partial.pending (withTerminals checks)))
        searched.last.proof (occurrence.frame.rebuild occurrence.proof) :=
      occurrence.applyRoot ⟨occurrence.marked, rfl⟩
    apply (excludes_contextual (roots := markedRoots (Integrated.Partial.pending (withTerminals checks))) ?_ marked latest).elim
    intro ctx count site type member first next known pending
    have present := withTerminals_seen checks first known
    have absent : withTerminals checks first = none := pending.1
    rw [absent] at present
    contradiction

theorem supplied_read (form : Derivation c A) (value : Section A) :
    (read (pack (.supplied (scope := scope) form value))).isSome = true ↔
      (SuppliedTerminal.read (pack (.supplied (scope := scope) form value))).isSome = true :=
  read_iff _

theorem lambda_accepted {B : Small A.family.total} {body : Section B} (form : Derivation c A)
    (inside : NativeJudgement true (.term scope A) body) : accepted (.lambda form inside) = accepted inside := rfl

theorem path_accepted {ambient : DependentPaths.Ambient c} {body : Section ambient}
    (inside : NativeJudgement true scope.dimension body) : accepted inside.path = accepted inside := rfl

theorem pathAt_accepted {ambient : DependentPaths.Ambient c} {body : Section ambient}
    {ends : DependentPaths.Endpoints ambient} (boundary : ∀ side, NativeJudgement true scope (ends side))
    (inside : NativeJudgement true scope.dimension body) (fit : DependentPaths.BoundaryMatches body ends) :
    accepted (.pathAt boundary inside fit) =
      (accepted inside && (accepted (boundary false) && accepted (boundary true))) := rfl

theorem glue_accepted (formed : DependentGlue.Formation c) {base : Section formed.input.base} {part : Section formed.input.part}
    (lhs : NativeJudgement true scope base) (rhs : NativeJudgement true (scope.face formed.input.face) part)
    (fit : DependentGlue.Compatible formed.input base part) :
    accepted (.glue formed lhs rhs fit) = (accepted lhs && accepted rhs) := rfl

theorem russell_accepted (meaning : Map A.family.total russellUniverse.{0})
    {member : Section (DependentRussell.selected a meaning)}
    (code : NativeJudgement true scope a) (value : NativeJudgement true scope member) :
    accepted (.russell meaning code value) = (accepted code && accepted value) := rfl

theorem pair_read {B : Small A.family.total} {b : Section (B.reindex a.member)}
    (form : Derivation A.family.total B) (left : NativeJudgement true scope a) (right : NativeJudgement true scope b) :
    (read (pack (.pair form left right))).isSome = true ↔
      (read (pack left)).isSome = true ∧ (read (pack right)).isSome = true := by
  rw [read_iff, read_iff, read_iff]
  have quiet : (rootCertificate (.pair form left right)).isSome = true := rfl
  change ((rootCertificate (.pair form left right)).isSome && (accepted left && accepted right)) = true ↔ _
  rw [quiet, Bool.true_and, Bool.and_eq_true]
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.ConstructorTerminals
