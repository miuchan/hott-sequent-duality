import CubicalSignatureIndependentBody

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sortNames : Names SortLabel J.Obj}

private theorem collect_iff (solver : Assembly.{m}) (complete : solver.Complete)
    {I : Type m} {A : I → Type (m+1)} (attempt : ∀ i, Option (A i)) :
    (DeclarativeRaw.Named.Assembly.collect solver attempt).isSome ↔ ∀ i, (attempt i).isSome := by
  constructor
  · intro someTable i
    let table := (DeclarativeRaw.Named.Assembly.collect solver attempt).get someTable
    have found := (Option.some_get someTable).symm
    exact Option.isSome_of_eq_some (DeclarativeRaw.Named.Assembly.collect_exact solver found i)
  · intro reads
    let outputs := fun i => (attempt i).get (reads i)
    exact Option.isSome_of_eq_some (DeclarativeRaw.Named.Assembly.collect_of_exact solver complete outputs
      (fun i => (Option.some_get (reads i)).symm))

namespace Domains

/-- A body telescope agrees with the generated profiles when each
    present index has the written structural origin at its actual slot. -/
def MatchesProfile : ∀ {layout : Layout.{m}} {arity : Arity J},
    Layout.Fits J layout arity → Domains (J := J) table layout → Prop
  | _, _, .empty, .empty => True
  | _, _, .extend (sort := sort) (cube := cube) fits, .extend before _ fields =>
    MatchesProfile fits before ∧ ∀ slot,
      match fields slot with
      | none => True
      | some index => index.observe.origin = sort slot ∧ index.observe.degree = cube slot

theorem lower_iff (header : Table.Checked sortNames table) (sortEq : DecidableEq J.Obj)
    (solver : Assembly.{m}) (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} (fits : Layout.Fits J layout arity)
    (body : Domains (J := J) table layout) :
    (Domains.lower header sortEq solver fits body).isSome ↔ MatchesProfile fits body := by
  induction fits with
  | empty =>
    cases body
    exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | @extend layout arity I sort cube earlier ih =>
    cases body with
    | extend prior names fields =>
      let attempts : ∀ slot : I, Option (Option
          (DeclarativeRaw.Named.IndexDecl VarLabel header.names arity (sort slot) (cube slot))) :=
        fun slot => match fields slot with
          | none => some none
          | some index => (index.lower header sortEq (sort slot) (cube slot)).map some
      have exactField (slot : I) : (attempts slot).isSome ↔
          match fields slot with
          | none => True
          | some index => index.observe.origin = sort slot ∧ index.observe.degree = cube slot := by
        dsimp only [attempts]
        cases fields slot with
        | none => exact ⟨fun _ => True.intro, fun _ => rfl⟩
        | some index =>
          simpa only [Index.lower, Option.isSome_map] using (index.observe.check_iff sortEq (sort slot) (cube slot))
      have allFields : (DeclarativeRaw.Named.Assembly.collect solver attempts).isSome ↔ ∀ slot,
          match fields slot with
          | none => True
          | some index => index.observe.origin = sort slot ∧ index.observe.degree = cube slot :=
        (collect_iff solver complete attempts).trans
          ⟨fun all slot => (exactField slot).mp (all slot), fun all slot => (exactField slot).mpr (all slot)⟩
      refine Iff.trans ?_ (and_congr (ih prior) allFields)
      rw [Domains.lower]
      change ((Domains.lower header sortEq solver earlier prior).bind (fun earlierBody =>
        (DeclarativeRaw.Named.Assembly.collect solver attempts).bind
          (fun fields => some (DeclarativeRaw.Named.Telescope.extend earlierBody (earlier.bindings names) fields)))).isSome ↔ _
      cases Domains.lower header sortEq solver earlier prior <;>
        cases DeclarativeRaw.Named.Assembly.collect solver attempts <;> simp

theorem lower_extend_replay (header : Table.Checked sortNames table) (sortEq : DecidableEq J.Obj)
    (solver : Assembly.{m}) (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (fits : Layout.Fits J layout arity) (prior : Domains (J := J) table layout)
    (names : Names VarLabel layout.Slot) (fields : I → Option (Index (J := J) table))
    (earlier : DeclarativeRaw.Named.Telescope VarLabel header.names arity)
    (priorRead : Domains.lower header sortEq solver fits prior = some earlier)
    (translated : ∀ slot, Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names arity (sort slot) (cube slot)))
    (each : ∀ slot, (match fields slot with
      | none => some none
      | some index => (index.lower header sortEq (sort slot) (cube slot)).map some) = some (translated slot)) :
    Domains.lower header sortEq solver (.extend fits) (.extend prior names fields) =
      some (.extend earlier (fits.bindings names) translated) := by
  rw [Domains.lower, priorRead]
  have table := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete translated each
  change (DeclarativeRaw.Named.Assembly.collect solver (fun slot =>
    match fields slot with
    | none => some none
    | some index => (index.lower header sortEq (sort slot) (cube slot)).map some)).bind _ = _
  rw [table]
  rfl

end Domains

namespace Equation

/-- The written observation is checked at the profile of the uniquely
    named subject. This statement is independent of the body reader. -/
def MatchesProfile (header : Table.Checked sortNames table) {i : J.Obj} {d : Nat} (source : Equation table i d) : Prop :=
  ∃ op : header.names.Reference source.subject,
    source.observe.origin = (header.signature.head op.val).sort ∧
      source.observe.degree = (header.signature.head op.val).cube

theorem lower_iff (header : Table.Checked sortNames table) (sortEq : DecidableEq J.Obj)
    {i : J.Obj} {d : Nat} (source : Equation table i d) :
    (source.lower header sortEq).isSome ↔ MatchesProfile header source := by
  constructor
  · intro good
    unfold lower at good
    cases selected : header.names.read source.subject with
    | none =>
      rw [selected] at good
      cases good
    | some op =>
      refine ⟨op, ?_⟩
      rw [selected] at good
      exact (source.observe.check_iff sortEq _ _).mp (by simpa only [Option.isSome_map] using good)
  · rintro ⟨op, explains⟩
    unfold lower
    rw [header.names.read_exact op]
    simpa only [Option.isSome_map] using (source.observe.check_iff sortEq _ _).mpr explains

end Equation

namespace Body

variable (body : Body (J := J) table) (header : Table.Checked sortNames table)
  (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

def MatchesProfile : Prop :=
  (∀ op : header.signature.Operation,
    Domains.MatchesProfile (header.inputFit op) (body.arguments (header.rawOperation op))) ∧
  (∀ address : (i : J.Obj) × (d : Nat) × body.IndexLaw i d, (body.index address.2.2).MatchesProfile header)

theorem lower_iff (complete : solver.Complete) : (body.lower header sortEq solver).isSome ↔ body.MatchesProfile header := by
  let args := DeclarativeRaw.Named.Assembly.collect solver fun op : header.signature.Operation =>
    Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op))
  let laws := DeclarativeRaw.Named.Assembly.collect solver fun
    (a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d) => (body.index a.2.2).lower header sortEq
  have argsExact : args.isSome ↔ ∀ op : header.signature.Operation,
      Domains.MatchesProfile (header.inputFit op) (body.arguments (header.rawOperation op)) :=
    (collect_iff solver complete _).trans ⟨fun found op => (Domains.lower_iff header sortEq solver complete _ _).mp (found op),
      fun found op => (Domains.lower_iff header sortEq solver complete _ _).mpr (found op)⟩
  have lawsExact : laws.isSome ↔ ∀ a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d,
      (body.index a.2.2).MatchesProfile header :=
    (collect_iff solver complete _).trans ⟨fun found a => (Equation.lower_iff header sortEq (body.index a.2.2)).mp (found a),
      fun found a => (Equation.lower_iff header sortEq (body.index a.2.2)).mpr (found a)⟩
  refine Iff.trans ?_ (and_congr argsExact lawsExact)
  let pack (arguments : ∀ op : header.signature.Operation,
      DeclarativeRaw.Named.Telescope VarLabel header.names (header.signature.head op).inputs)
      (indices : ∀ a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d, DeclarativeRaw.Named.Equation VarLabel header.names a.1 a.2.1) :
      DeclarativeRaw.Named.Source VarLabel header.names :=
    { arguments := arguments
      IndexLaw := body.IndexLaw
      index := fun {i d} name => indices ⟨i,d,name⟩
      Identity := body.Identity
      dimension := fun name => (body.identity name).dimension
      identity := fun name => (body.identity name).lower header }
  unfold Body.lower
  change (args.bind (fun found => laws.bind (fun indices => some (pack found indices)))).isSome ↔ _
  cases args <;> cases laws <;> simp

theorem lower_replay (complete : solver.Complete)
    (args : ∀ op : header.signature.Operation, DeclarativeRaw.Named.Telescope VarLabel header.names (header.signature.head op).inputs)
    (laws : ∀ a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d, DeclarativeRaw.Named.Equation VarLabel header.names a.1 a.2.1)
    (eachArg : ∀ op : header.signature.Operation,
      Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op)) = some (args op))
    (eachLaw : ∀ a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d, (body.index a.2.2).lower header sortEq = some (laws a)) :
    body.lower header sortEq solver = some {
      arguments := args
      IndexLaw := body.IndexLaw
      index := fun {i d} name => laws ⟨i,d,name⟩
      Identity := body.Identity
      dimension := fun name => (body.identity name).dimension
      identity := fun name => (body.identity name).lower header } := by
  have allArgs := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete args eachArg
  have allLaws := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete laws eachLaw
  unfold lower
  change (DeclarativeRaw.Named.Assembly.collect solver (fun op : header.signature.Operation =>
    Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op)))).bind _ = _
  rw [allArgs]
  change (DeclarativeRaw.Named.Assembly.collect solver (fun a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d =>
    (body.index a.2.2).lower header sortEq)).bind _ = _
  rw [allLaws]
  rfl

/-- Recover all the original indexed domain and law translations from
    a completed body reading. In particular the named body cannot
    contain an inserted or replaced declaration. -/
theorem lower_exact {named : DeclarativeRaw.Named.Source VarLabel header.names}
    (found : body.lower header sortEq solver = some named) :
    ∃ arguments : ∀ op : header.signature.Operation,
        DeclarativeRaw.Named.Telescope VarLabel header.names (header.signature.head op).inputs,
      ∃ laws : ∀ a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d,
          DeclarativeRaw.Named.Equation VarLabel header.names a.1 a.2.1,
        (∀ op, Domains.lower header sortEq solver (header.inputFit op)
          (body.arguments (header.rawOperation op)) = some (arguments op)) ∧
        (∀ a, (body.index a.2.2).lower header sortEq = some (laws a)) ∧
        named = {
          arguments := arguments
          IndexLaw := body.IndexLaw
          index := fun {i d} name => laws ⟨i,d,name⟩
          Identity := body.Identity
          dimension := fun name => (body.identity name).dimension
          identity := fun name => (body.identity name).lower header } := by
  unfold lower at found
  change (DeclarativeRaw.Named.Assembly.collect solver (fun op : header.signature.Operation =>
    Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op)))).bind _ = some named at found
  obtain ⟨arguments, tableArgs, rest⟩ := Option.bind_eq_some_iff.mp found
  change (DeclarativeRaw.Named.Assembly.collect solver (fun a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d =>
    (body.index a.2.2).lower header sortEq)).bind _ = some named at rest
  obtain ⟨laws, tableLaws, selected⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨arguments, laws, DeclarativeRaw.Named.Assembly.collect_exact solver tableArgs,
    DeclarativeRaw.Named.Assembly.collect_exact solver tableLaws, (Option.some.inj selected).symm⟩

end Body

variable (body : Body (J := J) table) (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})
  (policy : ∀ header : Table.Checked sortNames table,
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

structure Compiled where
  headers : Table.Checked sortNames table
  named : DeclarativeRaw.Named.Source VarLabel headers.names
  bodyRead : body.lower headers sortEq solver = some named
  result : named.Accepted (policy headers)

/-- The source is fixed before elaboration. Only the local guard
    policy inspects the generated signature. -/
noncomputable def check : Option (Compiled body sortEq solver policy) := do
  let headers ← Table.check sortNames table solver
  let named ← (body.lower headers sortEq solver).attach
  (named.val.check sortEq solver (policy headers)).map fun result => ⟨headers, named.val, named.property, result⟩

theorem check_replay (complete : solver.Complete) (accepted : Compiled body sortEq solver policy) :
    check body sortEq solver policy = some accepted := by
  cases accepted with
  | mk headers named reading result =>
    unfold check
    rw [Table.check_replay sortNames table solver complete headers]
    change ((body.lower headers sortEq solver).attach.bind _ ) = _
    rw [Option.attach_eq_some _ ⟨named, reading⟩]
    change ((named.check sortEq solver (policy headers)).map _) = _
    rw [named.check_replay sortEq solver (policy headers) complete result]
    rfl

theorem check_iff (complete : solver.Complete) :
    (check body sortEq solver policy).isSome ↔
      ∃ headers : Table.Checked sortNames table, ∃ named : DeclarativeRaw.Named.Source VarLabel headers.names,
        body.lower headers sortEq solver = some named ∧
          ∃ scope : named.Scoped, (scope.plan (policy headers)).Conditions := by
  constructor
  · intro success
    let found := (check body sortEq solver policy).get success
    exact ⟨found.headers, found.named, found.bodyRead, found.result.named, found.result.guards⟩
  · rintro ⟨headers, named, reading, scope, guards⟩
    exact Option.isSome_of_eq_some (check_replay body sortEq solver policy complete
      ⟨headers, named, reading, ⟨scope, guards⟩⟩)

namespace Compiled

variable {body sortEq solver policy} (accepted : Compiled body sortEq solver policy)

theorem direct_round_trip :
    DeclarativeRaw.Source.erase accepted.result.certificate.lower = accepted.result.named.direct :=
  accepted.result.direct_round_trip

theorem original_seed_initial (seed : Diagram.{m,m,m} J) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (accepted.headers.signature.profile C) Y)
    (full : FullTarget target (accepted.result.named.domains.templates C))
    (equations : accepted.result.certificate.lower.RowsCompute target) (given : DiagramMap seed Y) :
    ∃ map : DiagramMap (ConsequentLaws.canonicalAt accepted.result.certificate.lower C seed) Y,
      Nonempty (DemandInterpretation.Map (accepted.result.certificate.lower.model C seed) target map) ∧
      composeMap (ConsequentLaws.seedInclusion accepted.result.certificate.lower C seed) map = given ∧
      ∀ other, DemandInterpretation.Map (accepted.result.certificate.lower.model C seed) target other →
        composeMap (ConsequentLaws.seedInclusion accepted.result.certificate.lower C seed) other = given → other = map :=
  accepted.result.original_seed_initial seed target full equations given

end Compiled

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
