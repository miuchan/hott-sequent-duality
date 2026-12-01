import CubicalSignatureScopedFreshSearch

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open GeneratedPrefixes (Address)
open AppendConstruction
open AdaptiveGuards (Writer PrefixReads PrefixListings checkFinitePrefix checkFiniteCode)
open GuardTransitivity.Local (Vertex)
open AppendConstruction.MaximalGuardPolicy (Listing)
open FiniteNamedCompiler (Cover FiniteArity)

universe m

namespace FiniteCompilation

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole} {sortEq : DecidableEq J.Obj}

/-- Retain the actual named scope as runtime data. The equalities
    certify its relationship to the independently written body. -/
structure ScopedRun (header : Table.Checked sorts whole) (body : Body (J := J) whole) (sortEq : DecidableEq J.Obj) where
  named : DeclarativeRaw.Named.Source VarLabel header.names
  read : body.lower header sortEq Assembly.classical = some named
  scope : named.Scoped

namespace ScopedRun

theorem exact (first next : ScopedRun header body sortEq) : first = next := by
  rcases first with ⟨named, runs, scopedFirst⟩
  rcases next with ⟨namedNext, runsNext, scopedNext⟩
  have names : named = namedNext := Option.some.inj (runs.symm.trans runsNext)
  subst namedNext
  have sameScope : scopedFirst = scopedNext :=
    Option.some.inj ((named.scope_replay sortEq Assembly.classical Assembly.classical_complete scopedFirst).symm.trans
      (named.scope_replay sortEq Assembly.classical Assembly.classical_complete scopedNext))
  cases sameScope
  rfl

end ScopedRun

variable (source : ScopedRaw header body) (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "Principal(" address ")" => Selection.after header body address
set_option hygiene false in
local notation "AtHeader(" address ")" => checkedHeader whole (Principal(address)).visible header
set_option hygiene false in
local notation "AtBody(" address ")" => (scopedSource source (Principal(address)) sortEq).raw

noncomputable def canonicalScope (address : Address body) :
    ScopedRun (AtHeader(address)) (AtBody(address)) sortEq :=
  let known := scopedSource source (Principal(address)) sortEq
  ⟨known.named, known.lowered, known.checked⟩

noncomputable def originalScope : ScopedRun header body sortEq :=
  ⟨source.reads.named, PointwiseCompiler.BodyReading.lower header sortEq body source.reads, source.scope⟩

variable {source sortEq}

private def localIndex (address : Address body) {i d}
    (run : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq) (name : (Principal(address)).Indices i d) :
    run.named.IndexLaw i d :=
  cast (congrArg (fun result : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq => result.named.IndexLaw i d)
    (ScopedRun.exact (canonicalScope source sortEq address) run)) name

private def localCell (address : Address body)
    (run : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq) (name : (Principal(address)).Cells) :
    run.named.Identity :=
  cast (congrArg (fun result : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq => result.named.Identity)
    (ScopedRun.exact (canonicalScope source sortEq address) run)) name

private def nativeObligation :
    ∀ (address : Address body), ScopedRun (AtHeader(address)) (AtBody(address)) sortEq → Prop
  | .root name, run =>
    ∀ op : (AtHeader(.root name)).signature.Operation, op.1.val = name →
      PrefixReads (C := C) run.scope.domains (run.scope.domains.context op)
  | .index (i := i) (d := d) name, run =>
    let law := run.scope.indices ⟨i,d,localIndex (.index name) run ⟨name,.inl rfl⟩⟩
    law.body.code.Licensed run.scope.domains C (Writer (run.scope.domains.context law.op.val))
  | .cell name, run =>
    let cell := run.scope.cells (localCell (.cell name) run ⟨name,.inl rfl⟩)
    ∀ side : Bool, (cell.ends side).code.Licensed run.scope.domains C (Writer (run.scope.domains.context cell.op.val))

theorem native_iff_fresh (address : Address body) (run : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq) :
    nativeObligation C address run ↔ Fresh source C sortEq address := by
  have agreement := ScopedRun.exact run (canonicalScope source sortEq address)
  subst run
  cases address <;> exact Iff.rfl

/-- Exact finite vocabulary and comparisons prepared from the actual
    checked context to be processed. -/
structure Vocabulary (C : DiagramChain.{m,m,m,m} S J) {sig : Signature J} {arity : Arity J}
    (ctx : Context sig arity) : Type (m+1) where
  basis : Listing C ctx
  compare : ∀ query : DemandTest (sig.profile C) arity.scope, DecidableEq (Vertex basis.tests query)

private def finiteData :
    ∀ (address : Address body), ScopedRun (AtHeader(address)) (AtBody(address)) sortEq → Type (m+1)
  | .root name, run =>
    Σ _choices : Cover {op : (AtHeader(.root name)).signature.Operation // op.1.val = name},
      ∀ op : {op : (AtHeader(.root name)).signature.Operation // op.1.val = name},
        PrefixListings C (run.scope.domains.context op.val)
  | .index (i := i) (d := d) name, run =>
    let law := run.scope.indices ⟨i,d,localIndex (.index name) run ⟨name,.inl rfl⟩⟩
    Vocabulary C (run.scope.domains.context law.op.val)
  | .cell name, run =>
    let cell := run.scope.cells (localCell (.cell name) run ⟨name,.inl rfl⟩)
    Vocabulary C (run.scope.domains.context cell.op.val)

structure InputAt (source : ScopedRaw header body) (C : DiagramChain.{m,m,m,m} S J)
    (sortEq : DecidableEq J.Obj) (address : Address body) where
  run : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq
  arities : ∀ op : (AtHeader(address)).signature.Operation, FiniteArity ((AtHeader(address)).signature.head op).inputs
  presented : finiteData C address run

private def checkNative : ∀ (address : Address body) (available : InputAt source C sortEq address),
    Option (PLift (nativeObligation C address available.run))
  | .root _, available =>
    let choices := available.presented.1
    let listings := available.presented.2
    (choices.gather (fun selected => checkFinitePrefix available.run.scope.domains available.arities (listings selected))).map
      (fun proofs => ⟨fun op rooted => proofs.down ⟨op, rooted⟩⟩)
  | .index (i := i) (d := d) name, available =>
    let law := available.run.scope.indices ⟨i,d,localIndex (.index name) available.run ⟨name,.inl rfl⟩⟩
    let vocab := available.presented
    checkFiniteCode (available.run.scope.domains.context law.op.val) vocab.basis vocab.compare
      available.run.scope.domains available.arities law.body.code
  | .cell name, available =>
    let cell := available.run.scope.cells (localCell (.cell name) available.run ⟨name,.inl rfl⟩)
    let vocab := available.presented
    let endpoint := fun side => checkFiniteCode (available.run.scope.domains.context cell.op.val) vocab.basis vocab.compare
      available.run.scope.domains available.arities (cell.ends side).code
    (Assembly.pair (endpoint false) (endpoint true)).map fun proofs =>
      ⟨fun | false => proofs.down.1 | true => proofs.down.2⟩

private theorem checkNative_iff (address : Address body) (available : InputAt source C sortEq address) :
    (checkNative C address available).isSome ↔ nativeObligation C address available.run := by
  cases address with
  | root name =>
    erw [checkNative, Option.isSome_map, Cover.gather_iff]
    constructor
    · intro all op rooted
      exact (AdaptiveGuards.checkFinitePrefix_iff _ _ (available.presented.2 ⟨op,rooted⟩)).mp (all ⟨op,rooted⟩)
    · intro all selected
      exact (AdaptiveGuards.checkFinitePrefix_iff _ _ (available.presented.2 selected)).mpr (all selected.val selected.property)
  | @index i d name =>
    let law := available.run.scope.indices ⟨i,d,localIndex (.index name) available.run ⟨name,.inl rfl⟩⟩
    let vocab := available.presented
    exact AdaptiveGuards.checkFiniteCode_iff (available.run.scope.domains.context law.op.val) vocab.basis vocab.compare
      available.run.scope.domains available.arities law.body.code
  | cell name =>
    let cell := available.run.scope.cells (localCell (.cell name) available.run ⟨name,.inl rfl⟩)
    let vocab := available.presented
    erw [checkNative, Option.isSome_map, Assembly.pair_iff]
    have reads (side : Bool) := AdaptiveGuards.checkFiniteCode_iff (available.run.scope.domains.context cell.op.val)
      vocab.basis vocab.compare available.run.scope.domains available.arities (cell.ends side).code
    constructor
    · intro found side
      cases side
      · exact (reads false).mp found.1
      · exact (reads true).mp found.2
    · intro found
      exact ⟨(reads false).mpr (found false), (reads true).mpr (found true)⟩

/-- Execute the finite checks at an actual principal address. The
    result certifies the original fresh rule for that address. -/
def checkInputAt (address : Address body) (available : InputAt source C sortEq address) :
    Option (PLift (Fresh source C sortEq address)) :=
  (checkNative C address available).map fun proof => ⟨(native_iff_fresh C address available.run).mp proof.down⟩

theorem checkInputAt_iff (address : Address body) (available : InputAt source C sortEq address) :
    (checkInputAt C address available).isSome ↔ Fresh source C sortEq address := by
  rw [checkInputAt, Option.isSome_map]
  exact (checkNative_iff C address available).trans (native_iff_fresh C address available.run)

/-- Finite effective data for the exact adaptive source: its whole
    scope, a complete finite address table, and checked finite data
    at each address's generated principal scope. -/
structure Inputs (source : ScopedRaw header body) (C : DiagramChain.{m,m,m,m} S J)
    (sortEq : DecidableEq J.Obj) where
  wholeRun : ScopedRun header body sortEq
  addresses : Cover (Address body)
  atAddress : ∀ address, InputAt source C sortEq address

private def assembleCertificate (run : ScopedRun header body sortEq)
    (all : ∀ address, Fresh source C sortEq address) : AdaptiveSequential.Compiled C sorts sortEq body :=
  let compared := ScopedRun.exact run (originalScope source sortEq)
  let conditions := Eq.mpr (congrArg (fun run : ScopedRun header body sortEq =>
    AdaptiveGuards.Scoped.Conditions run.scope.directShape C) compared) (conditions_of_fresh source C sortEq all)
  ⟨header, run.named, run.read, run.scope, conditions⟩

/-- Finite certificate synthesis. The caller supplies checked
    scope and finite vocabulary data. This program searches and
    produces all guard certificates itself. -/
def compileFinite (input : Inputs source C sortEq) : Option (AdaptiveSequential.Compiled C sorts sortEq body) :=
  (input.addresses.gather (fun address => checkInputAt C address (input.atAddress address))).map
    (fun proofs => assembleCertificate C input.wholeRun proofs.down)

theorem compileFinite_iff (input : Inputs source C sortEq) :
    (compileFinite C input).isSome ↔ ∀ address, Fresh source C sortEq address := by
  rw [compileFinite, Option.isSome_map, Cover.gather_iff]
  exact forall_congr' fun address => checkInputAt_iff C address (input.atAddress address)

/-- The finite procedure agrees literally with the actual adaptive
    compiler, including the original resolved scope and rejection. -/
theorem compiler_exact (input : Inputs source C sortEq) :
    compileFinite C input = AdaptiveSequential.check body C sorts sortEq := by
  cases found : compileFinite C input with
  | some accepted => exact (AdaptiveSequential.check_replay body accepted).symm
  | none =>
    cases actual : AdaptiveSequential.check body C sorts sortEq with
    | none => rfl
    | some accepted =>
      have succeeds : (AdaptiveSequential.check body C sorts sortEq).isSome := by rw [actual]; rfl
      have all := ((whole_check_conditions source C sortEq).trans (whole_conditions_iff source C sortEq)).mp succeeds
      have present := (compileFinite_iff C input).mpr all
      rw [found] at present
      cases present

/-- The same computed certificates can drive the actual declaration
    schedule whenever the dependency relation is well founded. -/
theorem whole_schedule_replays (input : Inputs source C sortEq)
    (descends : WellFounded (Needs header body)) (accepted : (compileFinite C input).isSome) :
    AdaptiveSequential.check body C sorts sortEq =
      some ((generatedSchedule source descends (fun address _ => (compileFinite_iff C input).mp accepted address)).compile none) :=
  whole_replays source descends (fun address _ => (compileFinite_iff C input).mp accepted address)

end FiniteCompilation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly
