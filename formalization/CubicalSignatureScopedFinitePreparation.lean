import CubicalSignatureScopedFiniteCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

open Signature LedgerIteration
open ConstructorOperands (Layout)
open ProfileCompiler.Independent.AppendConstruction.MaximalGuardPolicy (Listing)
open FiniteNamedCompiler (Cover FiniteArity)
open GuardTransitivity.Local (Vertex)
open DemandComparison (Packed)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

/-- List each actual guard test in the given context, using the declared finite slots. -/
def testListing {arity : Arity J} (ctx : Context sig arity) (finite : FiniteArity arity) :
    Listing C ctx where
  tests := (finite.guards ctx).entries.map (ctx.test C)
  exact_tests query := by
    constructor
    · intro present
      obtain ⟨guard, _, exact⟩ := List.mem_map.mp present
      exact ⟨guard, exact⟩
    · rintro ⟨guard, exact⟩
      exact List.mem_map.mpr ⟨guard, (finite.guards ctx).covers guard, exact⟩

private def defined {arity : Arity J} (point : Packed (sig.profile C) arity.scope) :
    DemandTest (sig.profile C) arity.scope :=
  .defined point.2.2

private theorem defined_inj {arity : Arity J} {one two : Packed (sig.profile C) arity.scope}
    (agree : defined one = defined two) : one = two := by
  rcases one with ⟨i,d,term⟩
  rcases two with ⟨i',d',other⟩
  cases agree
  rfl

/-- Compare vertex labels by their complete typed definedness tests. -/
def vertexEquality {arity : Arity J} (basis : List (DemandTest (sig.profile C) arity.scope))
    (equality : DecidableEq (DemandTest (sig.profile C) arity.scope))
    (query : DemandTest (sig.profile C) arity.scope) : DecidableEq (Vertex basis query) :=
  fun a b =>
    match equality (defined a.val) (defined b.val) with
    | .isTrue same => .isTrue (Subtype.ext (defined_inj same))
    | .isFalse apart => .isFalse (fun same => apart (congrArg (fun x : Vertex basis query => defined x.val) same))

/-- The earlier finite layouts also generate the complete local
    test vocabularies and exact vertex equality, without supplied
    guard-side lists or graph-oracle callbacks. -/
inductive ArityLayout : Arity J → Type (m+1) where
  | empty : ArityLayout .empty
  | extend {prior I sort cube} : ArityLayout prior → Layout I → ArityLayout (.extend prior I sort cube)

namespace ArityLayout

def cover {A : Type m} (layout : Layout A) : Cover A :=
  ⟨List.ofFn layout.slot, fun x =>
    List.mem_ofFn.mpr ⟨layout.number x, layout.slot_number x⟩⟩

def finite : ∀ {arity : Arity J}, ArityLayout arity → FiniteArity arity
  | _, .empty => .empty
  | _, .extend old entries => .extend (finite old) (cover entries)

def layout : ∀ {arity : Arity J}, ArityLayout arity → Layout arity.scope.Variable
  | _, .empty => ConstructorOperands.Layout.empty
  | _, .extend old entries => ConstructorOperands.Layout.merge (layout old) entries

end ArityLayout

variable (arityLayouts : ∀ op : sig.Operation, ArityLayout (sig.head op).inputs)
    (opEquality : DecidableEq sig.Operation)
    (sortEquality : DecidableEq J.Obj) (arrowEquality : ∀ i k, DecidableEq (J.Hom i k))

def compareAt {arity : Arity J} (layout : ArityLayout arity) :
    DecidableEq (DemandTest (sig.profile C) arity.scope) :=
  DemandComparison.decideTest (fun op => (arityLayouts op).layout) layout.layout opEquality sortEquality arrowEquality

def synthesizePrefixListings : ∀ {arity : Arity J} (_layout : ArityLayout arity)
    (ctx : Context sig arity), PrefixListings C ctx
  | _, .empty, .empty => .empty
  | _, .extend old positions, .extend previous fields =>
    let basis := testListing (C := C) previous old.finite
    .extend (synthesizePrefixListings old previous) basis
      (vertexEquality basis.tests (compareAt arityLayouts opEquality sortEquality arrowEquality old))
      ((ArityLayout.cover positions).subtype (fun i => (fields i).isSome) fun _ => inferInstance)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly.FiniteCompilation

open Signature
open DeclarativeRaw.Named (Names)
open GeneratedPrefixes (Address)
open FiniteNamedCompiler (Cover)
open AdaptiveGuards (ArityLayout synthesizePrefixListings)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole}
  {source : ScopedRaw header body} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Principal(" address ")" => Selection.after header body address
set_option hygiene false in
local notation "AtHeader(" address ")" => checkedHeader whole (Principal(address)).visible header
set_option hygiene false in
local notation "AtBody(" address ")" => (scopedSource source (Principal(address)) sortEq).raw

private def prepareVocabulary {sig : Signature J} {arity : Arity J}
    (ctx : Context sig arity) (actual : ArityLayout arity)
    (layouts : ∀ op, ArityLayout (sig.head op).inputs)
    (opEquality : DecidableEq sig.Operation) (arrowEquality : ∀ i k, DecidableEq (J.Hom i k)) :
    Vocabulary C ctx :=
  let basis := AdaptiveGuards.testListing (C := C) ctx actual.finite
  ⟨basis, AdaptiveGuards.vertexEquality basis.tests
    (AdaptiveGuards.compareAt layouts opEquality sortEq arrowEquality actual)⟩

/-- Derive the guard input for the actual principal scope of an
    address. The operation layout supplies both traversal and equality. -/
def prepareAt (address : Address body)
    (run : ScopedRun (AtHeader(address)) (AtBody(address)) sortEq)
    (layouts : ∀ op : (AtHeader(address)).signature.Operation, ArityLayout ((AtHeader(address)).signature.head op).inputs)
    (operations : ConstructorOperands.Layout (AtHeader(address)).signature.Operation)
    (rootEquality : DecidableEq Root) (arrowEquality : ∀ i k, DecidableEq (J.Hom i k)) :
    InputAt source C sortEq address := by
  refine ⟨run, fun op => (layouts op).finite, ?_⟩
  cases address with
  | root name =>
    exact ⟨(ArityLayout.cover operations).subtype (fun op => op.1.val = name) (fun op => rootEquality op.1.val name),
      fun op => synthesizePrefixListings layouts operations.eq sortEq arrowEquality
        (layouts op.val) (run.scope.domains.context op.val)⟩
  | index _ => exact prepareVocabulary (sortEq := sortEq) _ (layouts _) layouts operations.eq arrowEquality
  | cell _ => exact prepareVocabulary (sortEq := sortEq) _ (layouts _) layouts operations.eq arrowEquality

/-- The effective inputs are ordinary scope/geometry data. No
    prepared guard list or finite-path comparison is supplied. -/
structure LayoutInputs (source : ScopedRaw header body) (sortEq : DecidableEq J.Obj) where
  wholeRun : ScopedRun header body sortEq
  addresses : Cover (Address body)
  principalRun : ∀ address, ScopedRun (AtHeader(address)) (AtBody(address)) sortEq
  operationLayouts : ∀ address (op : (AtHeader(address)).signature.Operation),
    ArityLayout ((AtHeader(address)).signature.head op).inputs
  operations : ∀ address, ConstructorOperands.Layout (AtHeader(address)).signature.Operation
  rootEquality : DecidableEq Root
  arrowEquality : ∀ i k, DecidableEq (J.Hom i k)

def LayoutInputs.prepared (input : LayoutInputs source sortEq) : Inputs source C sortEq where
  wholeRun := input.wholeRun
  addresses := input.addresses
  atAddress address := prepareAt address (input.principalRun address) (input.operationLayouts address)
    (input.operations address) input.rootEquality input.arrowEquality

def LayoutInputs.compile (input : LayoutInputs source sortEq) (C : DiagramChain.{m,m,m,m} S J) :
    Option (AppendConstruction.AdaptiveSequential.Compiled C sorts sortEq body) :=
  compileFinite C input.prepared

/-- The generated finite inputs check precisely the original per-address obligations. -/
theorem LayoutInputs.address_iff (input : LayoutInputs source sortEq) (address : Address body) :
    (checkInputAt C address ((input.prepared (C := C)).atAddress address)).isSome ↔
      Fresh source C sortEq address :=
  checkInputAt_iff C address _

theorem LayoutInputs.accepts_iff (input : LayoutInputs source sortEq) :
    (input.compile C).isSome ↔ ∀ address, Fresh source C sortEq address :=
  compileFinite_iff C input.prepared

/-- Exact equality includes rejection and the original checked scope. -/
theorem LayoutInputs.exact (input : LayoutInputs source sortEq) :
    input.compile C = AppendConstruction.AdaptiveSequential.check body C sorts sortEq :=
  compiler_exact C input.prepared

theorem LayoutInputs.schedule_replays (input : LayoutInputs source sortEq)
    (descends : WellFounded (Needs header body)) (accepted : (input.compile C).isSome) :
    AppendConstruction.AdaptiveSequential.check body C sorts sortEq =
      some ((generatedSchedule source descends
        (fun address _ => (input.accepts_iff (C := C)).mp accepted address)).compile none) :=
  whole_schedule_replays C input.prepared descends accepted

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly.FiniteCompilation
