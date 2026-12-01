import CubicalSignatureNamedRawTelescopes

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named

open Signature
open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {Var Head : Type m} {heads : Names Head sig.Operation}

/-- The subject of a law is read by the same exact host lookup as the
    head of a written application. Its arguments determine the scope. -/
structure Equation (Var : Type m) (heads : Names Head sig.Operation) (i : J.Obj) (d : Nat) where
  subject : Head
  face : (op : heads.Reference subject) → CubeSub (sig.head op.val).cube d
  arrow : (op : heads.Reference subject) → J.Hom (sig.head op.val).sort i
  names : (op : heads.Reference subject) → Names Var (sig.head op.val).inputs.scope.Variable
  rhs : (op : heads.Reference subject) → Raw Var heads

namespace Equation

variable {i d} (written : Equation Var heads i d)
  (sortEq : DecidableEq J.Obj) (solver : DeclarativeRaw.Assembly.{m})

structure Checked where
  op : heads.Reference written.subject
  body : Named.Checked (written.names op) (written.rhs op) i d

def check : Option written.Checked :=
  match heads.read written.subject with
  | none => none
  | some op =>
    (Named.check (written.names op) sortEq solver (written.rhs op) i d).map fun body => ⟨op, body⟩

theorem check_replay (complete : solver.Complete) (accepted : written.Checked) :
    written.check sortEq solver = some accepted := by
  cases accepted with
  | mk op body =>
    unfold check
    rw [heads.read_exact op]
    change (Named.check (written.names op) sortEq solver (written.rhs op) i d).map _ = _
    rw [body.check_replay sortEq solver complete]
    rfl

def WellScoped : Prop :=
  ∃ op : heads.Reference written.subject, ∃ code : Code sig (sig.head op.val).inputs.scope i d,
    Named.Reads (written.names op) (written.rhs op) code

theorem certified_iff : Nonempty written.Checked ↔ written.WellScoped := by
  constructor
  · rintro ⟨found⟩
    exact ⟨found.op, found.body.code, found.body.read⟩
  · rintro ⟨op, code, read⟩
    exact ⟨⟨op, ⟨code, read⟩⟩⟩

end Equation

structure Cell (Var : Type m) (heads : Names Head sig.Operation) (d : Nat) where
  subject : Head
  names : (op : heads.Reference subject) → Names Var (sig.head op.val).inputs.scope.Variable
  endpoint : (op : heads.Reference subject) → Bool → Raw Var heads

namespace Cell

variable {d} (written : Cell Var heads d)
  (sortEq : DecidableEq J.Obj) (solver : DeclarativeRaw.Assembly.{m})

structure Checked where
  op : heads.Reference written.subject
  ends : ∀ side, Named.Checked (written.names op) (written.endpoint op side) (sig.head op.val).sort d

def check : Option written.Checked :=
  match heads.read written.subject with
  | none => none
  | some op =>
    (Assembly.collect solver (fun side : ULift.{m,0} Bool => Named.check (written.names op) sortEq solver
      (written.endpoint op side.down) (sig.head op.val).sort d)).map fun ends => ⟨op, fun side => ends ⟨side⟩⟩

theorem check_replay (complete : solver.Complete) (accepted : written.Checked) :
    written.check sortEq solver = some accepted := by
  cases accepted with
  | mk op ends =>
    unfold check
    rw [heads.read_exact op]
    change (Assembly.collect solver _).map _ = _
    rw [Assembly.collect_of_exact solver complete (fun side : ULift.{m,0} Bool => ends side.down)
      (fun side => (ends side.down).check_replay sortEq solver complete)]
    rfl

def WellScoped : Prop :=
  ∃ op : heads.Reference written.subject, ∀ side, ∃ code : Code sig (sig.head op.val).inputs.scope (sig.head op.val).sort d,
    Named.Reads (written.names op) (written.endpoint op side) code

theorem certified_iff : Nonempty written.Checked ↔ written.WellScoped := by
  constructor
  · rintro ⟨found⟩
    exact ⟨found.op, fun side => ⟨(found.ends side).code, (found.ends side).read⟩⟩
  · rintro ⟨op, ends⟩
    exact ⟨⟨op, fun side => ⟨Classical.choose (ends side), Classical.choose_spec (ends side)⟩⟩⟩

end Cell

/-- A whole named package contains independent written domains and
    computation laws over the declared signature. -/
structure Source (Var : Type m) (heads : Names Head sig.Operation) where
  arguments : ∀ op : sig.Operation, Telescope Var heads (sig.head op).inputs
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation Var heads i d
  Identity : Type m
  dimension : Identity → Nat
  identity : ∀ name, Cell Var heads (dimension name)

namespace Source

variable (source : Source Var heads)

abbrev IndexAddress := (i : J.Obj) × (d : Nat) × source.IndexLaw i d

structure Scoped where
  arguments : ∀ op, Telescope.Checked (source.arguments op)
  indices : ∀ a : source.IndexAddress, (source.index a.2.2).Checked
  cells : ∀ name, (source.identity name).Checked

variable (sortEq : DecidableEq J.Obj) (solver : DeclarativeRaw.Assembly.{m})

def scope : Option source.Scoped := do
  let arguments ← Assembly.collect solver fun op => Telescope.check sortEq solver (source.arguments op)
  let indices ← Assembly.collect solver fun a : source.IndexAddress => (source.index a.2.2).check sortEq solver
  let cells ← Assembly.collect solver fun name => (source.identity name).check sortEq solver
  return ⟨arguments, indices, cells⟩

theorem scope_replay (complete : solver.Complete) (accepted : source.Scoped) :
    source.scope sortEq solver = some accepted := by
  cases accepted with
  | mk arguments indices cells =>
    unfold scope
    rw [Assembly.collect_of_exact solver complete arguments (fun op => Telescope.check_replay sortEq solver complete (arguments op)),
      Assembly.collect_of_exact solver complete indices (fun a => (source.index a.2.2).check_replay sortEq solver complete (indices a)),
      Assembly.collect_of_exact solver complete cells (fun name => (source.identity name).check_replay sortEq solver complete (cells name))]
    rfl

def WellScoped : Prop :=
  (∀ op, ∃ context, Telescope.Reads (source.arguments op) context) ∧
  (∀ a : source.IndexAddress, (source.index a.2.2).WellScoped) ∧
  (∀ name, (source.identity name).WellScoped)

/-- Every scoped package has the independent declarative readings
    and every such family of readings supplies a scoped package. -/
theorem scoped_iff : Nonempty source.Scoped ↔ source.WellScoped := by
  constructor
  · rintro ⟨found⟩
    exact ⟨fun op => ⟨(found.arguments op).context, (found.arguments op).reads⟩,
      fun a => (source.index a.2.2).certified_iff.mp ⟨found.indices a⟩,
      fun name => (source.identity name).certified_iff.mp ⟨found.cells name⟩⟩
  · rintro ⟨arguments, indices, cells⟩
    exact ⟨⟨fun op => ⟨Classical.choose (arguments op), Classical.choose_spec (arguments op)⟩,
      fun a => Classical.choice ((source.index a.2.2).certified_iff.mpr (indices a)),
      fun name => Classical.choice ((source.identity name).certified_iff.mpr (cells name))⟩⟩

theorem scope_iff (complete : solver.Complete) :
    (source.scope sortEq solver).isSome ↔ source.WellScoped := by
  refine Iff.trans ?_ source.scoped_iff
  constructor
  · intro found
    exact ⟨(source.scope sortEq solver).get found⟩
  · rintro ⟨found⟩
    exact Option.isSome_of_eq_some (source.scope_replay sortEq solver complete found)

namespace Scoped

variable {source} (found : source.Scoped)

def domains : Domains sig where
  context op := (found.arguments op).context

/-- Convert the resolved names to direct references, using exactly
    the typed code stored by the named checker. -/
def direct : DeclarativeRaw.Source sig where
  arguments op := DeclarativeRaw.Telescope.erase (found.domains.context op)
  IndexLaw := source.IndexLaw
  index {i d} name :=
    let raw := source.index name
    let named := found.indices ⟨i, d, name⟩
    ⟨named.op.val, raw.face named.op, raw.arrow named.op, named.body.direct⟩
  Cell := source.Identity
  cell name := (found.cells name).op.val
  dimension := source.dimension
  endpoint name side := ((found.cells name).ends side).direct

def directShape : found.direct.Scoped where
  domains := found.domains
  arguments op := DeclarativeRaw.Telescope.reads_erasure (found.domains.context op)
  index a := (found.indices a).body.code
  indexRead a := (found.indices a).body.direct_read
  endpoint name side := ((found.cells name).ends side).code
  endpointRead name side := ((found.cells name).ends side).direct_read

end Scoped

/-- A guard policy supplies a local comparison problem at the actual
    earlier prefix and at the complete scope of each law subject. -/
structure GuardPolicy (C : DiagramChain.{m,m,m,m} S J) where
  earlier : ∀ {arity : Arity J} (context : Context sig arity), GuardTransitivity.Local.PrefixSupport C context
  law : ∀ op (context : Context sig (sig.head op).inputs), GuardTransitivity.Local.PrefixSupport C context

namespace GuardPolicy

variable (policy : GuardPolicy (sig := sig) C)

def planPrefix : ∀ {arity : Arity J} (context : Context sig arity), PrefixPlan C context
  | _, .empty => .empty
  | _, .extend earlier _ => .extend (planPrefix earlier) (policy.earlier earlier)

end GuardPolicy

namespace Scoped

variable {source} (found : source.Scoped) (policy : GuardPolicy (sig := sig) C)

def plan : found.direct.Plan C where
  shape := found.directShape
  earlier op := policy.planPrefix (found.domains.context op)
  completeScope op := policy.law op (found.domains.context op)

end Scoped

variable (policy : GuardPolicy (sig := sig) C)

structure Accepted where
  named : source.Scoped
  guards : (named.plan policy).Conditions

def check : Option (source.Accepted policy) :=
  (source.scope sortEq solver).bind fun found =>
    ((found.plan policy).run solver).map fun guards => ⟨found, guards.down⟩

/-- Exactness of the combined passes is relative to the declared guard
    fragment and a complete supplier of the actual pointwise tables. -/
theorem check_iff (complete : solver.Complete) :
    (source.check sortEq solver policy).isSome ↔ ∃ found : source.Scoped, (found.plan policy).Conditions := by
  constructor
  · intro read
    let found := (source.check sortEq solver policy).get read
    exact ⟨found.named, found.guards⟩
  · rintro ⟨found, guards⟩
    unfold check
    rw [source.scope_replay sortEq solver complete found]
    simpa only [Option.bind, Option.isSome_map] using ((found.plan policy).run_iff solver complete).mpr guards

theorem check_replay (complete : solver.Complete) (accepted : source.Accepted policy) :
    source.check sortEq solver policy = some accepted := by
  unfold check
  rw [source.scope_replay sortEq solver complete accepted.named]
  have succeeds := ((accepted.named.plan policy).run_iff solver complete).mpr accepted.guards
  change (((accepted.named.plan policy).run solver).map _) = some accepted
  cases eq : (accepted.named.plan policy).run solver with
  | none =>
    rw [eq] at succeeds
    cases succeeds
  | some guards =>
    cases accepted
    rfl

namespace Accepted

variable {source policy} (found : source.Accepted policy)

def certificate : found.named.direct.Certificate C :=
  (found.named.plan policy).certify found.guards

theorem direct_round_trip : DeclarativeRaw.Source.erase found.certificate.lower = found.named.direct :=
  found.certificate.erase_lower

local notation "Written" => found.certificate.lower

/-- The canonical law computes the original named endpoint. In
    particular, the displayed raw term is read from the named source
    and its value is that of the actual signed face on the real row. -/
theorem canonical_named_endpoint (base : Diagram.{m,m,m} J) (cell : source.Identity) (side : Bool)
    (row : ((Written).model C base).Row (found.named.cells cell).op.val) :
    let picked := found.named.cells cell
    let law := Signature.Presentation.Law.endpoint (written := Written) cell side
    let equation := (Written).equation law
    Named.Reads ((source.identity cell).names picked.op) ((source.identity cell).endpoint picked.op side) equation.result ∧
      DemandTerm.Eval ((Written).model C base) (fun slot => ((Written).model C base).input row slot)
        (equation.result.lower C) ((equation.lower C).observe (((Written).model C base).output row)) :=
  ⟨((found.named.cells cell).ends side).read,
    (found.certificate.canonical_source_computes base (Signature.Presentation.Law.endpoint (written := Written) cell side) row).2⟩

theorem canonical_named_index (base : Diagram.{m,m,m} J) (address : source.IndexAddress)
    (row : ((Written).model C base).Row (found.named.indices address).op.val) :
    let picked := found.named.indices address
    let law := Signature.Presentation.Law.index (written := Written) address.2.2
    let equation := (Written).equation law
    Named.Reads ((source.index address.2.2).names picked.op) ((source.index address.2.2).rhs picked.op) equation.result ∧
      DemandTerm.Eval ((Written).model C base) (fun slot => ((Written).model C base).input row slot)
        (equation.result.lower C) ((equation.lower C).observe (((Written).model C base).output row)) :=
  ⟨(found.named.indices address).body.read,
    (found.certificate.canonical_source_computes base
      (Signature.Presentation.Law.index (written := Written) address.2.2) row).2⟩

theorem original_seed_initial (base : Diagram.{m,m,m} J) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (full : FullTarget target (found.named.domains.templates C))
    (equations : (Written).RowsCompute target) (seed : DiagramMap base Y) :
    ∃ map : DiagramMap (ConsequentLaws.canonicalAt Written C base) Y,
      Nonempty (DemandInterpretation.Map ((Written).model C base) target map) ∧
      composeMap (ConsequentLaws.seedInclusion Written C base) map = seed ∧
      ∀ candidate, DemandInterpretation.Map ((Written).model C base) target candidate →
        composeMap (ConsequentLaws.seedInclusion Written C base) candidate = seed → candidate = map :=
  found.certificate.original_seed_initial base target full equations seed

end Accepted

end Source

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named
