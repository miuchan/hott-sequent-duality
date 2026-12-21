import CubicalSignatureFiniteLocalChecks
import CubicalSignatureIndependentSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FiniteNamedCompiler

open Signature
open DeclarativeRaw
open DeclarativeRaw.Named (Names Source)
open GuardTransitivity.Local (PrefixSupport)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {Var Label : Type m} {heads : Names Label sig.Operation}

section Scoping

variable (profiles : ∀ op, FiniteArity (sig.head op).inputs) (sortEq : DecidableEq J.Obj)

private def checkField {prior : Arity J} {sort cube} (variables : Names Var prior.scope.Variable) :
    (field : Option (DeclarativeRaw.Named.IndexDecl Var heads prior sort cube)) → Option (DeclarativeRaw.Named.Telescope.FieldChecked variables field)
  | none => some ⟨none, .absent⟩
  | some index =>
    (termCheck variables profiles sortEq index.expected index.parent index.dimension).map fun read =>
      ⟨some (index.lower read.code), .present index read.read⟩

private theorem checkField_replay {prior : Arity J} {sort cube} {variables : Names Var prior.scope.Variable}
    {field : Option (DeclarativeRaw.Named.IndexDecl Var heads prior sort cube)}
    {decoded : Option (IndexAt sig prior.scope sort cube)} (reading : DeclarativeRaw.Named.Telescope.FieldRead variables field decoded) :
    checkField profiles sortEq variables field = some ⟨decoded, reading⟩ := by
  cases reading with
  | absent => rfl
  | present raw found =>
    rw [checkField, term_replay variables profiles sortEq ⟨_, found⟩]
    rfl

def telescopeCheck : ∀ {arity : Arity J}, FiniteArity arity →
    (written : DeclarativeRaw.Named.Telescope Var heads arity) → Option (DeclarativeRaw.Named.Telescope.Checked written)
  | _, .empty, .empty => some ⟨.empty, .empty⟩
  | _, .extend before indices, .extend written names fields => do
    let earlier ← telescopeCheck before written
    let table ← indices.collect (fun field => checkField profiles sortEq names (fields field))
    return ⟨.extend earlier.context (fun field => (table field).decoded),
      .extend earlier.reads (fun field => (table field).reads)⟩

theorem telescope_replay {arity : Arity J} {written : DeclarativeRaw.Named.Telescope Var heads arity}
    (checked : DeclarativeRaw.Named.Telescope.Checked written) (finite : FiniteArity arity) :
    telescopeCheck profiles sortEq finite written = some checked := by
  obtain ⟨context, reads⟩ := checked
  induction reads with
  | empty => cases finite; rfl
  | @extend prior I sort cube printed previous variables fields judged before each ih =>
    cases finite with
    | extend preceding cover =>
      rw [telescopeCheck, ih preceding]
      change (cover.collect (fun slot => checkField profiles sortEq variables (fields slot))).bind _ = _
      rw [cover.collect_exact.mpr fun slot => checkField_replay profiles sortEq (each slot)]
      rfl

def equationCheck {i e} (written : DeclarativeRaw.Named.Equation Var heads i e) : Option written.Checked :=
  match heads.read written.subject with
  | none => none
  | some op => (termCheck (written.names op) profiles sortEq (written.rhs op) i e).map fun checked => ⟨op, checked⟩

theorem equation_replay {i e} (written : DeclarativeRaw.Named.Equation Var heads i e) (reading : written.Checked) :
    equationCheck profiles sortEq written = some reading := by
  rcases reading with ⟨op, checked⟩
  unfold equationCheck
  rw [heads.read_exact op]
  change (termCheck (written.names op) profiles sortEq (written.rhs op) i e).map _ = _
  rw [term_replay (written.names op) profiles sortEq checked]
  rfl

def cellCheck {e} (written : DeclarativeRaw.Named.Cell Var heads e) : Option written.Checked :=
  match heads.read written.subject with
  | none => none
  | some op => do
    let low ← termCheck (written.names op) profiles sortEq (written.endpoint op false) (sig.head op.val).sort e
    let high ← termCheck (written.names op) profiles sortEq (written.endpoint op true) (sig.head op.val).sort e
    pure ⟨op, fun
      | false => low
      | true => high⟩

theorem cell_replay {e} (written : DeclarativeRaw.Named.Cell Var heads e) (reading : written.Checked) :
    cellCheck profiles sortEq written = some reading := by
  rcases reading with ⟨op, ends⟩
  unfold cellCheck
  rw [heads.read_exact op]
  change (termCheck (written.names op) profiles sortEq (written.endpoint op false) _ e).bind _ = _
  rw [term_replay (written.names op) profiles sortEq (ends false)]
  simp only [Option.bind_some]
  change (termCheck (written.names op) profiles sortEq (written.endpoint op true) _ e).bind _ = _
  rw [term_replay (written.names op) profiles sortEq (ends true)]
  exact congrArg some (congrArg (DeclarativeRaw.Named.Cell.Checked.mk op) (funext fun branch => by cases branch <;> rfl))

end Scoping

/-- Each enumeration is attached to a table the actual source uses.
    Supports can vary by constructor and binder prefix. -/
structure Footprint (source : Source Var heads) where
  operations : Cover sig.Operation
  profiles : ∀ op, FiniteArity (sig.head op).inputs
  indices : Cover source.IndexAddress
  cells : Cover source.Identity

variable {source : Source Var heads} (footprint : Footprint source) (sortEq : DecidableEq J.Obj)

def scopeCheck : Option source.Scoped := do
  let args ← footprint.operations.collect (fun op =>
    telescopeCheck footprint.profiles sortEq (footprint.profiles op) (source.arguments op))
  let index ← footprint.indices.collect (fun a => equationCheck footprint.profiles sortEq (source.index a.2.2))
  let cell ← footprint.cells.collect (fun name => cellCheck footprint.profiles sortEq (source.identity name))
  return ⟨args, index, cell⟩

theorem scope_replay (checked : source.Scoped) : scopeCheck footprint sortEq = some checked := by
  rcases checked with ⟨args, index, cells⟩
  unfold scopeCheck
  rw [footprint.operations.collect_exact.mpr (fun op => telescope_replay footprint.profiles sortEq (args op) (footprint.profiles op)),
    footprint.indices.collect_exact.mpr (fun a => equation_replay footprint.profiles sortEq (source.index a.2.2) (index a)),
    footprint.cells.collect_exact.mpr (fun name => cell_replay footprint.profiles sortEq (source.identity name) (cells name))]
  rfl

theorem scope_iff : (scopeCheck footprint sortEq).isSome ↔ source.WellScoped :=
  Iff.trans ⟨fun accepted => ⟨(scopeCheck footprint sortEq).get accepted⟩,
    fun ⟨checked⟩ => Option.isSome_of_eq_some (scope_replay footprint sortEq checked)⟩ source.scoped_iff

section GuardPlan

variable (domains : Domains sig)

def prefixCheck : ∀ {arity : Arity J} {context : Context sig arity},
    FiniteArity arity → (plan : PrefixPlan C context) → Option (PLift (PrefixPlan.Conditions domains plan))
  | _, _, .empty, .empty => some ⟨True.intro⟩
  | _, _, .extend before cover, .extend (fields := fields) plan support =>
    Assembly.pair (prefixCheck before plan)
      ((cover.subtype (fun index => (fields index).isSome) (fun _ => inferInstance)).gather fun index =>
        codeGuards footprint.profiles domains support ((fields index.val).get index.property).expected)

theorem prefix_iff {arity : Arity J} {context : Context sig arity} (plan : PrefixPlan C context) :
    ∀ finite, (prefixCheck footprint domains finite plan).isSome ↔ PrefixPlan.Conditions domains plan := by
  induction plan with
  | empty => intro finite; cases finite; simp [prefixCheck, PrefixPlan.Conditions]
  | extend before support ih =>
    intro finite
    cases finite with
    | extend earlier cover =>
      rw [prefixCheck]
      refine (Assembly.pair_iff _ _).trans ?_
      exact and_congr (ih earlier)
        ((Cover.gather_iff _ _).trans (forall_congr' fun index => codeGuards_iff footprint.profiles domains support _))

end GuardPlan

section WholeCompiler

variable (scope : source.Scoped) (policy : Source.GuardPolicy (sig := sig) C)

local notation "Plan" => scope.plan policy

private def dimensions (name : source.Identity) :
    Option (PLift ((sig.head (scope.cells name).op.val).cube = source.dimension name + 1)) :=
  if size : (sig.head (scope.cells name).op.val).cube = source.dimension name + 1 then some ⟨size⟩ else none

private theorem dimensions_iff (name : source.Identity) :
    (dimensions scope name).isSome ↔ (sig.head (scope.cells name).op.val).cube = source.dimension name + 1 := by
  unfold dimensions
  by_cases size : (sig.head (scope.cells name).op.val).cube = source.dimension name + 1 <;> simp [size]

private def booleans : Cover (Bool : Type) where
  entries := [false,true]
  covers value := by cases value <;> simp

private def liftedBooleans : Cover (ULift.{m,0} Bool) where
  entries := booleans.entries.map ULift.up
  covers value := List.mem_map.mpr ⟨value.down, booleans.covers value.down, rfl⟩

def planCheck : Option (PLift (Plan).Conditions) :=
  let endpoints : Option (PLift (∀ address : source.Identity × Bool,
      LocalCode.Conditions scope.domains ((Plan).completeScope (scope.direct.cell address.1))
        ((Plan).shape.endpoint address.1 address.2))) :=
    ((footprint.cells.product liftedBooleans).gather (fun address =>
      codeGuards footprint.profiles scope.domains ((Plan).completeScope (scope.direct.cell address.1))
        ((Plan).shape.endpoint address.1 address.2.down))).map
      (fun found => ⟨fun address => found.down (address.1,⟨address.2⟩)⟩)
  Assembly.pair (footprint.operations.gather (fun op =>
    prefixCheck footprint scope.domains (footprint.profiles op) ((Plan).earlier op)))
    (Assembly.pair (footprint.indices.gather (fun address =>
      codeGuards footprint.profiles scope.domains ((Plan).completeScope (scope.direct.index address.2.2).op)
        ((Plan).shape.index address)))
      (Assembly.pair (footprint.cells.gather (dimensions scope)) endpoints))

theorem plan_iff : (planCheck footprint scope policy).isSome ↔ (Plan).Conditions := by
  unfold planCheck
  refine (Assembly.pair_iff _ _).trans ?_
  refine and_congr ((Cover.gather_iff _ _).trans (forall_congr' fun op =>
    prefix_iff footprint scope.domains ((Plan).earlier op) (footprint.profiles op))) ?_
  refine (Assembly.pair_iff _ _).trans ?_
  refine and_congr ((Cover.gather_iff _ _).trans (forall_congr' fun address =>
    codeGuards_iff footprint.profiles scope.domains ((Plan).completeScope (scope.direct.index address.2.2).op)
      ((Plan).shape.index address))) ?_
  refine (Assembly.pair_iff _ _).trans ?_
  refine and_congr ((Cover.gather_iff _ _).trans (forall_congr' fun name => dimensions_iff scope name)) ?_
  refine Iff.trans (Iff.of_eq (congrArg (fun b => b = true) Option.isSome_map)) ?_
  refine (Cover.gather_iff _ _).trans ?_
  constructor
  · intro each address
    exact (codeGuards_iff footprint.profiles scope.domains ((Plan).completeScope (scope.direct.cell address.1))
      ((Plan).shape.endpoint address.1 address.2)).mp (each (address.1,⟨address.2⟩))
  · intro each address
    exact (codeGuards_iff footprint.profiles scope.domains ((Plan).completeScope (scope.direct.cell address.1))
      ((Plan).shape.endpoint address.1 address.2.down)).mpr (each (address.1,address.2.down))

/-- Compile all actual clauses, including their guards. All aggregation
    is structural finite traversal of the supplied footprints. -/
def check (policy : Source.GuardPolicy (sig := sig) C) : Option (source.Accepted policy) :=
  match scopeCheck footprint sortEq with
  | none => none
  | some scopedResult => (planCheck footprint scopedResult policy).map fun checked => ⟨scopedResult, checked.down⟩

theorem check_replay (accepted : source.Accepted policy) :
    check footprint sortEq policy = some accepted := by
  unfold check
  rw [scope_replay footprint sortEq accepted.named]
  change (planCheck footprint accepted.named policy).map _ = _
  have success := (plan_iff footprint accepted.named policy).mpr accepted.guards
  cases found : planCheck footprint accepted.named policy with
  | none => rw [found] at success; cases success
  | some checked => rfl

/-- Actual declarative readings of the independent named clauses and
    their local finite guard derivations suffice for whole compilation. -/
theorem check_iff : (check footprint sortEq policy).isSome ↔ ∃ decoded : source.Scoped, (decoded.plan policy).Conditions := by
  constructor
  · intro found
    let accepted := (check footprint sortEq policy).get found
    exact ⟨accepted.named, accepted.guards⟩
  · rintro ⟨decoded, guards⟩
    exact Option.isSome_of_eq_some (check_replay footprint sortEq policy ⟨decoded, guards⟩)

theorem agrees_with_complete (solver : Assembly.{m}) (complete : solver.Complete) :
    check footprint sortEq policy = source.check sortEq solver policy := by
  cases found : check footprint sortEq policy with
  | some accepted => exact (source.check_replay sortEq solver policy complete accepted).symm
  | none =>
    cases right : source.check sortEq solver policy with
    | none => rfl
    | some accepted =>
      have agreed := check_replay footprint sortEq policy accepted
      rw [found] at agreed
      cases agreed

end WholeCompiler

namespace IndependentBody

open ProfileCompiler (Table Layout)
open ProfileCompiler.Independent (Body Index)

variable {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel}
  {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)

private theorem collect_agrees (solver : Assembly.{m}) (complete : solver.Complete)
    {I : Type m} {A : I → Type (m+1)} (cover : Cover I) (attempt : ∀ i, Option (A i)) :
    cover.collect attempt = DeclarativeRaw.Named.Assembly.collect solver attempt := by
  cases named : DeclarativeRaw.Named.Assembly.collect solver attempt with
  | some values => exact cover.collect_exact.mpr (DeclarativeRaw.Named.Assembly.collect_exact solver named)
  | none =>
    cases finite : cover.collect attempt with
    | none => rfl
    | some values =>
      have contrast := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete values (cover.collect_exact.mp finite)
      rw [named] at contrast
      cases contrast

noncomputable def domainLower : ∀ {layout : Layout.{m}} {arity : Arity J},
    FiniteArity arity → Layout.Fits J layout arity → ProfileCompiler.Independent.Domains (J := J) table layout →
      Option (DeclarativeRaw.Named.Telescope VarLabel header.names arity)
  | _, _, .empty, .empty, .empty => some .empty
  | _, _, .extend before cover, .extend (sort := sort) (cube := cube) fits, .extend raw names fields => do
    let earlier ← domainLower before fits raw
    let attempt (slot : _) : Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names _ (sort slot) (cube slot))) :=
      match fields slot with
      | none => some none
      | some field => (field.lower header sortEq (sort slot) (cube slot)).map some
    let indices ← cover.collect attempt
    pure (.extend earlier (fits.bindings names) indices)

theorem domainLower_agrees (solver : Assembly.{m}) (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} (finite : FiniteArity arity) (fit : Layout.Fits J layout arity)
    (raw : ProfileCompiler.Independent.Domains (J := J) table layout) :
    domainLower header sortEq finite fit raw = ProfileCompiler.Independent.Domains.lower header sortEq solver fit raw := by
  induction fit with
  | empty => cases finite; cases raw; rfl
  | extend previous ih =>
    cases finite with
    | extend before cover =>
      cases raw with
      | extend prior names fields =>
        rw [domainLower, ProfileCompiler.Independent.Domains.lower, ih before prior]
        dsimp only
        rw [collect_agrees solver complete]
        rfl

variable (body : Body (J := J) table)

structure BodyFootprint where
  operations : Cover header.signature.Operation
  profiles : ∀ op, FiniteArity (header.signature.head op).inputs
  indices : Cover ((i : J.Obj) × (e : Nat) × body.IndexLaw i e)
  cells : Cover body.Identity

structure Lowered where
  named : DeclarativeRaw.Named.Source VarLabel header.names
  indexFamily : named.IndexLaw = body.IndexLaw
  cellFamily : named.Identity = body.Identity

variable (footprint : BodyFootprint header body)

/-- The raw body is independent of the checked headers. Only its
    actual argument and law tables are traversed here. -/
noncomputable def lowerBody : Option (Lowered header body) := do
  let domains ← footprint.operations.collect fun op =>
    domainLower header sortEq (footprint.profiles op) (header.inputFit op) (body.arguments (header.rawOperation op))
  let laws ← footprint.indices.collect fun address => (body.index address.2.2).lower header sortEq
  pure ⟨{
    arguments := domains
    IndexLaw := body.IndexLaw
    index := fun {i e} rule => laws ⟨i,e,rule⟩
    Identity := body.Identity
    dimension := fun name => (body.identity name).dimension
    identity := fun name => (body.identity name).lower header
  }, rfl, rfl⟩

theorem lowerBody_agrees (solver : Assembly.{m}) (complete : solver.Complete) :
    (lowerBody header sortEq body footprint).map Lowered.named = body.lower header sortEq solver := by
  unfold lowerBody Body.lower
  have each : (fun op => domainLower header sortEq (footprint.profiles op) (header.inputFit op)
      (body.arguments (header.rawOperation op))) =
      (fun op => ProfileCompiler.Independent.Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op))) :=
    funext fun op => domainLower_agrees header sortEq solver complete _ _ _
  rw [each, collect_agrees solver complete, collect_agrees solver complete]
  cases DeclarativeRaw.Named.Assembly.collect solver (fun op : header.signature.Operation =>
    ProfileCompiler.Independent.Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op))) <;>
    cases DeclarativeRaw.Named.Assembly.collect solver
      (fun address : (i : J.Obj) × (e : Nat) × body.IndexLaw i e => (body.index address.2.2).lower header sortEq) <;> rfl

theorem lowerBody_iff : (lowerBody header sortEq body footprint).isSome ↔ body.MatchesProfile header := by
  have agrees := lowerBody_agrees header sortEq body footprint Assembly.classical Assembly.classical_complete
  exact Iff.trans (Iff.of_eq (congrArg (fun value => value = true)
    (Option.isSome_map.symm.trans (congrArg Option.isSome agrees))))
    (body.lower_iff header sortEq Assembly.classical Assembly.classical_complete)

def namedFootprint (read : Lowered header body) : Footprint read.named where
  operations := footprint.operations
  profiles := footprint.profiles
  indices := cast (congrArg (fun laws => Cover ((i : J.Obj) × (e : Nat) × laws i e)) read.indexFamily.symm)
    footprint.indices
  cells := cast (congrArg Cover read.cellFamily.symm) footprint.cells

variable (policy : Source.GuardPolicy (sig := header.signature) C)

noncomputable def checkBody : Option ((read : Lowered header body) × read.named.Accepted policy) :=
  (lowerBody header sortEq body footprint).bind fun read =>
    (check (namedFootprint header body footprint read) sortEq policy).map fun accepted => ⟨read, accepted⟩

/-- Producing a certificate for the independently written body needs
    only the covered profiles and its declarative scoped guard readings. -/
theorem checkBody_iff : (checkBody header sortEq body footprint policy).isSome ↔
    ∃ read : Lowered header body, lowerBody header sortEq body footprint = some read ∧
      ∃ decoded : read.named.Scoped, (decoded.plan policy).Conditions := by
  constructor
  · intro found
    obtain ⟨result, run⟩ := Option.isSome_iff_exists.mp found
    unfold checkBody at run
    obtain ⟨lowered, bodyRun, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨accepted, _, structureEq⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨lowered, bodyRun, accepted.named, accepted.guards⟩
  · rintro ⟨read, bodyRun, decoded, guards⟩
    have checked := check_replay (namedFootprint header body footprint read) sortEq policy ⟨decoded, guards⟩
    unfold checkBody
    rw [bodyRun, Option.bind_some, checked]
    rfl

private theorem same_header (other : Table.Checked sorts table) : header = other :=
  Option.some.inj ((Table.check_replay sorts table Assembly.classical Assembly.classical_complete header).symm.trans
    (Table.check_replay sorts table Assembly.classical Assembly.classical_complete other))

/-- The ordinary compiler is compared at its exact accepted header.
    This reference policy does not enter the finite checking algorithm. -/
def referencePolicy (other : Table.Checked sorts table) : Source.GuardPolicy (sig := other.signature) C :=
  (same_header header other) ▸ policy

private theorem lower_of_checked {result : (read : Lowered header body) × read.named.Accepted policy}
    (run : checkBody header sortEq body footprint policy = some result) :
    lowerBody header sortEq body footprint = some result.1 := by
  obtain ⟨read, lowered, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨accepted, _, chosen⟩ := Option.map_eq_some_iff.mp rest
  exact lowered.trans (congrArg (fun packed => some packed.1) chosen)

/-- Exact finite acceptance yields an actual stage of the reference
    independent compiler, retaining the original source and accepted laws. -/
noncomputable def compiled {result : (read : Lowered header body) × read.named.Accepted policy}
    (run : checkBody header sortEq body footprint policy = some result) :
    ProfileCompiler.Independent.Compiled body sortEq Assembly.classical (referencePolicy header policy) where
  headers := header
  named := result.1.named
  bodyRead := (lowerBody_agrees header sortEq body footprint Assembly.classical Assembly.classical_complete).symm.trans
    (congrArg (fun selected => selected.map Lowered.named) (lower_of_checked header sortEq body footprint policy run))
  result := result.2

theorem compiled_replay {result : (read : Lowered header body) × read.named.Accepted policy}
    (run : checkBody header sortEq body footprint policy = some result) :
    ProfileCompiler.Independent.check body sortEq Assembly.classical (referencePolicy header policy) =
      some (compiled header sortEq body footprint policy run) :=
  ProfileCompiler.Independent.check_replay body sortEq Assembly.classical (referencePolicy header policy)
    Assembly.classical_complete (compiled header sortEq body footprint policy run)

/-- Finite reflection of actual compiler acceptance on the reference
    whole raw source. The only aggregation used by checkBody is its covers. -/
theorem reference_acceptance_iff : (checkBody header sortEq body footprint policy).isSome ↔
    (ProfileCompiler.Independent.check body sortEq Assembly.classical (referencePolicy header policy)).isSome := by
  constructor
  · intro success
    obtain ⟨_, run⟩ := Option.isSome_iff_exists.mp success
    exact Option.isSome_of_eq_some (compiled_replay header sortEq body footprint policy run)
  · intro success
    obtain ⟨actual, accepted⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨chosen, named, read, guarded⟩ := actual
    have original := same_header header chosen
    subst chosen
    have maps := (lowerBody_agrees header sortEq body footprint Assembly.classical Assembly.classical_complete).trans read
    obtain ⟨found, lowered, exactNamed⟩ := Option.map_eq_some_iff.mp maps
    subst named
    exact (checkBody_iff header sortEq body footprint policy).mpr ⟨found, lowered, guarded.named, guarded.guards⟩

end IndependentBody

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.FiniteNamedCompiler
