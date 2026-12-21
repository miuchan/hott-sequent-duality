import CubicalSignatureAdaptiveSequentialAppend
import CubicalSignaturePointwiseCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FullEntailmentChecking

open Signature LedgerIteration ConstructorCharts ScheduledTarget DeclarativeRaw

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

private def prove (P : Prop) : Option (PLift P) := by
  classical
  exact if found : P then some ⟨found⟩ else none

private theorem prove_iff (P : Prop) : (prove P).isSome ↔ P := by
  classical
  unfold prove
  split <;> simp_all

variable (domains : Domains sig)

abbrev Writer {arity : Arity J} (earlier : Context sig arity) :=
  DemandTest.Entails (domains.templates C) (PrefixAssumptions C earlier)

/-- Choose a proof only for the actual instantiated query. The decision
    uses the full inductive entailment calculus in the written prefix. -/
def readGuard {arity : Arity J} (earlier : Context sig arity)
    (query : DemandTest (sig.profile C) arity.scope) : Option (PLift (Writer (C := C) domains earlier query)) :=
  prove (Writer domains earlier query)

theorem readGuard_iff {arity : Arity J} (earlier : Context sig arity)
    (query : DemandTest (sig.profile C) arity.scope) :
    (readGuard (C := C) domains earlier query).isSome ↔ Writer (C := C) domains earlier query :=
  prove_iff _

section Code

variable {arity : Arity J} (earlier : Context sig arity) (solver : Assembly.{m})

/-- Check every actual saturated operand and every generated domain test.
    The supplier aggregates the complete dependent family of readings. -/
def checkCode : ∀ {i d} (body : Code sig arity.scope i d), Option (PLift (body.Licensed domains C (Writer domains earlier)))
  | _, _, .var name => some ⟨.var name⟩
  | _, _, .restrict face child => (checkCode child).map (fun proof => ⟨.restrict face proof.down⟩)
  | _, _, .project arrow child => (checkCode child).map (fun proof => ⟨.project arrow proof.down⟩)
  | _, _, .apply op args =>
    (Assembly.pair (Assembly.gather solver (fun slot => checkCode (args slot)))
      (Assembly.gather solver (fun guard => readGuard domains earlier
        (((domains.context op).test C guard).substitutePositive (fun slot => (args slot).lower C))))).map
      (fun proof => ⟨.apply op args proof.down.1 proof.down.2⟩)

theorem checkCode_iff (complete : solver.Complete) {i d} (body : Code sig arity.scope i d) :
    (checkCode (C := C) domains earlier solver body).isSome ↔
      body.Licensed domains C (Writer domains earlier) := by
  refine ⟨fun accepted => ((checkCode domains earlier solver body).get accepted).down, ?_⟩
  intro licensed
  induction licensed with
  | var name => rfl
  | restrict face proof checked => simpa only [checkCode, Option.isSome_map] using checked
  | project arrow proof checked => simpa only [checkCode, Option.isSome_map] using checked
  | apply op args children guards checked =>
    rw [checkCode, Option.isSome_map, Assembly.pair_iff,
      Assembly.gather_iff solver complete, Assembly.gather_iff solver complete]
    exact ⟨checked, fun guard => (readGuard_iff domains earlier _).mpr (guards guard)⟩

end Code

variable (solver : Assembly.{m})

/-- Recheck the entire actual telescope. An index in a new block is
    checked against its own earlier prefix before that block is added. -/
def checkPrefix : ∀ {arity : Arity J} (ctx : Context sig arity), Option (PLift (PrefixTyped C domains ctx))
  | _, .empty => some ⟨True.intro⟩
  | _, .extend earlier fields =>
    Assembly.pair (checkPrefix earlier)
      (Assembly.gather solver (fun slot : {slot // (fields slot).isSome} =>
        checkCode domains earlier solver ((fields slot.val).get slot.property).expected))

theorem checkPrefix_iff (complete : solver.Complete) {arity : Arity J} (ctx : Context sig arity) :
    (checkPrefix (C := C) domains solver ctx).isSome ↔ PrefixTyped C domains ctx := by
  induction ctx with
  | empty => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | extend earlier fields ih =>
    simp only [checkPrefix, Assembly.pair_iff, Assembly.gather_iff solver complete, checkCode_iff _ _ _ complete,
      PrefixTyped]
    exact and_congr_left' ih

section Source

variable {source : Source sig} (shape : source.Scoped)

def Conditions (C : DiagramChain.{m,m,m,m} S J) : Prop :=
  (∀ op, PrefixTyped C shape.domains (shape.domains.context op)) ∧
  (∀ addr : source.IndexAddress, (shape.index addr).Licensed shape.domains C
    (Source.LawAssumptions C shape.domains (source.index addr.2.2).op)) ∧
  (∀ cell, (sig.head (source.cell cell)).cube = source.dimension cell + 1) ∧
  (∀ tag : source.Cell × Bool, (shape.endpoint tag.1 tag.2).Licensed shape.domains C
    (Source.LawAssumptions C shape.domains (source.cell tag.1)))

def certify {C : DiagramChain.{m,m,m,m} S J} (checked : Conditions shape C) : source.Certificate C where
  domains := shape.domains
  reads := shape.arguments
  prefixes := checked.1
  index {i d} name := ⟨shape.index ⟨i, d, name⟩, shape.indexRead ⟨i, d, name⟩, checked.2.1 ⟨i, d, name⟩⟩
  dimension := checked.2.2.1
  face name side := ⟨shape.endpoint name side, shape.endpointRead name side, checked.2.2.2 (name, side)⟩

/-- Accept exactly when all the actual independently read fields, index
    equations and signed endpoint expressions pass the entailment checker. -/
def run (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) : Option (PLift (Conditions shape C)) :=
  Assembly.pair (Assembly.gather solver (fun op => checkPrefix (C := C) shape.domains solver (shape.domains.context op)))
    (Assembly.pair (Assembly.gather solver (fun addr => checkCode (C := C) shape.domains
      (shape.domains.context (source.index addr.2.2).op) solver (shape.index addr)))
      (Assembly.pair (Assembly.gather solver (fun cell => prove ((sig.head (source.cell cell)).cube = source.dimension cell + 1)))
        (Assembly.gather solver (fun tag => checkCode (C := C) shape.domains (shape.domains.context (source.cell tag.1))
          solver (shape.endpoint tag.1 tag.2)))))

theorem run_iff (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) (complete : solver.Complete) :
    (run shape C solver).isSome ↔ Conditions shape C := by
  simp only [run, Conditions, Source.LawAssumptions, Assembly.pair_iff, Assembly.gather_iff solver complete,
    checkPrefix_iff _ _ complete, checkCode_iff _ _ _ complete, prove_iff, Writer]

theorem conditions_of_adaptive (checked : AdaptiveGuards.Scoped.Conditions shape C) : Conditions shape C :=
  ⟨fun op => AdaptiveGuards.prefix_typed _ _ (checked.1 op),
    fun addr => AdaptiveGuards.licensed_actual _ _ _ (checked.2.1 addr),
    checked.2.2.1,
    fun tag => AdaptiveGuards.licensed_actual _ _ _ (checked.2.2.2 tag)⟩

end Source


section Raw

open ProfileCompiler (Table)
open ProfileCompiler.Independent (Body)
open ProfileCompiler.Independent.PointwiseCompiler (BodyReading scopeOf scopeOf_exact)
open DeclarativeRaw.Named (Names)

variable {SortLabel VarLabel Token Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  (body : Body (J := J) table) (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
  (sortEq : DecidableEq J.Obj)

structure Compiled where
  headers : Table.Checked sorts table
  named : Named.Source VarLabel headers.names
  read : body.lower headers sortEq Assembly.classical = some named
  scope : named.Scoped
  guards : Conditions scope.directShape C

/-- Independently read the actual raw headers, observation clauses and
    named scope, then certify all guard queries in their proper scopes. -/
def check : Option (Compiled body C sorts sortEq) := do
  let header ← Table.check sorts table Assembly.classical
  let named ← (body.lower header sortEq Assembly.classical).attach
  let scope ← named.val.scope sortEq Assembly.classical
  match run scope.directShape C Assembly.classical with
  | none => none
  | some guards => some ⟨header, named.val, named.property, scope, guards.down⟩

theorem check_replay (compiled : Compiled body C sorts sortEq) :
    check body C sorts sortEq = some compiled := by
  cases compiled with
  | mk header named read scope guards =>
    unfold check
    rw [Table.check_replay sorts table Assembly.classical Assembly.classical_complete header]
    change ((body.lower header sortEq Assembly.classical).attach.bind _) = _
    rw [Option.attach_eq_some _ ⟨named, read⟩]
    change (named.scope sortEq Assembly.classical).bind _ = _
    rw [named.scope_replay sortEq Assembly.classical Assembly.classical_complete scope]
    have accepted := (run_iff scope.directShape C Assembly.classical Assembly.classical_complete).mpr guards
    cases result : run scope.directShape C Assembly.classical with
    | none => rw [result] at accepted; cases accepted
    | some checked => simp only [Option.bind, result]

def Compiled.certificate {body : Body (J := J) table}
    (accepted : Compiled body C sorts sortEq) : accepted.scope.direct.Certificate C :=
  certify accepted.scope.directShape accepted.guards

theorem Compiled.direct_round_trip {body : Body (J := J) table}
    (accepted : Compiled body C sorts sortEq) :
    Source.erase accepted.certificate.lower = accepted.scope.direct :=
  accepted.certificate.erase_lower

/-- The original named endpoint is the expression computed at the
    actual signed face of every canonical row. -/
theorem Compiled.canonical_named_endpoint {body : Body (J := J) table}
    (accepted : Compiled body C sorts sortEq) (seed : Diagram.{m,m,m} J)
    (cell : accepted.named.Identity) (side : Bool)
    (row : (accepted.certificate.lower.model C seed).Row (accepted.scope.cells cell).op.val) :
    let picked := accepted.scope.cells cell
    let law := Presentation.Law.endpoint (written := accepted.certificate.lower) cell side
    let equation := accepted.certificate.lower.equation law
    Named.Reads ((accepted.named.identity cell).names picked.op)
      ((accepted.named.identity cell).endpoint picked.op side) equation.result ∧
      DemandTerm.Eval (accepted.certificate.lower.model C seed)
        (fun slot => (accepted.certificate.lower.model C seed).input row slot)
        (equation.result.lower C) ((equation.lower C).observe ((accepted.certificate.lower.model C seed).output row)) :=
  ⟨((accepted.scope.cells cell).ends side).read,
    (accepted.certificate.canonical_source_computes seed
      (Presentation.Law.endpoint (written := accepted.certificate.lower) cell side) row).2⟩

/-- Whole source evidence is stated clause by clause, without requiring
    an earlier successful whole-program run or a finite guard basis. -/
structure Evidence where
  header : Table.Checked sorts table
  clauses : BodyReading header body
  wellScoped : clauses.named.WellScoped
  entails : Conditions (scopeOf wellScoped).directShape C

def compile (read : Evidence body C sorts) : Compiled body C sorts sortEq :=
  ⟨read.header, read.clauses.named, BodyReading.lower read.header sortEq body read.clauses,
    scopeOf read.wellScoped, read.entails⟩

theorem reflects (accepted : Compiled body C sorts sortEq) : Nonempty (Evidence body C sorts) := by
  rcases accepted with ⟨header, named, namedRead, namedScope, guards⟩
  obtain ⟨each, same⟩ := BodyReading.reflect header sortEq body namedRead
  subst named
  let well := each.named.scoped_iff.mp ⟨namedScope⟩
  exact ⟨⟨header, each, well, (scopeOf_exact sortEq well namedScope).symm ▸ guards⟩⟩

theorem check_iff : (check body C sorts sortEq).isSome ↔ Nonempty (Evidence body C sorts) :=
  ⟨fun found => reflects body C sorts sortEq ((check body C sorts sortEq).get found),
    fun ⟨read⟩ => Option.isSome_of_eq_some (check_replay body C sorts sortEq (compile body C sorts sortEq read))⟩

theorem check_recovers (accepted : Compiled body C sorts sortEq) :
    ∃ read : Evidence body C sorts, compile body C sorts sortEq read = accepted := by
  obtain ⟨read⟩ := reflects body C sorts sortEq accepted
  exact ⟨read, Option.some.inj
    ((check_replay body C sorts sortEq (compile body C sorts sortEq read)).symm.trans
      (check_replay body C sorts sortEq accepted))⟩

/-- Rechecking a source accepted by adaptive finite witnesses preserves
    the exact header, scoped programs and output computations. -/
def ofAdaptive (accepted : ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Compiled C sorts sortEq body) :
    Compiled body C sorts sortEq :=
  ⟨accepted.headers, accepted.named, accepted.read, accepted.scope, conditions_of_adaptive _ accepted.guards⟩

theorem check_of_adaptive
    (accepted : ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Compiled C sorts sortEq body) :
    check body C sorts sortEq = some (ofAdaptive body C sorts sortEq accepted) :=
  check_replay body C sorts sortEq _

end Raw

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FullEntailmentChecking
