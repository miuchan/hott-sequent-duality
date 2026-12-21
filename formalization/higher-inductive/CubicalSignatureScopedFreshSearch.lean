import CubicalSignatureScopedDependencyAssembly
import CubicalSignatureIndexedRawMergePolicy
import CubicalSignatureFiniteLocalChecks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

open Signature LedgerIteration
open DeclarativeRaw (Assembly)
open GuardTransitivity.Local (PrefixSupport)

universe m

section Reflection

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Small" => OperationReindex.indexed base lookup
set_option hygiene false in
local notation "Move" => OperationReindex.context base lookup
set_option hygiene false in
local notation "TestMove" => OperationReindex.test base lookup C

variable (injective : ∀ {a b}, lookup a = lookup b → a = b)

include injective in
/-- Reflection uses the finite list of actual premises for this query.
    Different queries may use different finite witnesses. -/
theorem written_iff_reindex {arity : Arity J} (ctx : Context Small arity)
    (query : DemandTest ((Small).profile C) arity.scope) :
    Writer (Move ctx) (TestMove query) ↔ Writer ctx query := by
  constructor
  · intro known
    obtain ⟨found⟩ := (witness_iff (DeclarativeRaw.PrefixAssumptions C (Move ctx)) (TestMove query)).mpr known
    let actual : PrefixSupport C (Move ctx) := ⟨found.basis, found.written, fun _ => some (fun one two => Classical.propDecidable (one = two))⟩
    have certified : actual.CertifiedQuery (TestMove query) := ⟨rfl, found.path⟩
    let earlier := OperationReindex.pullSupport base lookup ctx actual injective
    have verifies : earlier.CertifiedQuery query :=
      (OperationReindex.pullSupport_exact base lookup ctx actual injective query).mpr certified
    exact (witness_iff (DeclarativeRaw.PrefixAssumptions C ctx) query).mp
      ⟨⟨earlier.basis, earlier.written, verifies.2⟩⟩
  · exact written_reindex base lookup ctx query

variable (old : Domains Small) (new : Domains base)
  (compatible : ∀ op, new.context (OperationReindex.operation base lookup op) = Move (old.context op))

private def requirements {sig : Signature J} {scope : DemandScope.{m,m,m} J}
    (domains : Domains sig) (permits : DemandTest (sig.profile C) scope → Prop) :
    ∀ {i d}, Code sig scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ inner => requirements domains permits inner
  | _, _, .project _ inner => requirements domains permits inner
  | _, _, .apply op args =>
    (∀ position, requirements domains permits (args position)) ∧
      ∀ guard, permits (((domains.context op).test C guard).substitutePositive (fun position => (args position).lower C))

private theorem requirements_of_licensed {sig : Signature J} {scope : DemandScope.{m,m,m} J}
    {domains : Domains sig} {permits : DemandTest (sig.profile C) scope → Prop}
    {i d} {code : Code sig scope i d} (licensed : code.Licensed domains C permits) :
    requirements domains permits code := by
  induction licensed with
  | var _ => exact True.intro
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | apply _ _ _ each ih => exact ⟨ih, each⟩

include compatible injective in
theorem licensed_reflect {arity : Arity J} (ctx : Context Small arity) {i d} (body : Code Small arity.scope i d)
    (found : (OperationReindex.code base lookup body).Licensed new C (Writer (Move ctx))) :
    body.Licensed old C (Writer ctx) := by
  have concrete := requirements_of_licensed found
  clear found
  induction body with
  | var name => exact .var name
  | restrict sub inner ih => exact .restrict sub (ih concrete)
  | project arrow inner ih => exact .project arrow (ih concrete)
  | apply operation args ih =>
    refine .apply operation args (fun slot => ih slot (concrete.1 slot)) ?_
    intro premise
    let selectedOp := OperationReindex.operation base lookup operation
    let movedArgs := fun slot => OperationReindex.code base lookup (args slot)
    let caller := old.context operation
    let inputs := fun slot => (args slot).lower C
    let actualInputs := fun slot => (movedArgs slot).lower C
    let obligations (domain : Context base (base.head selectedOp).inputs) :=
      ∀ guard : domain.Guard, Writer (Move ctx) ((domain.test C guard).substitutePositive actualInputs)
    have wide : obligations (Move caller) := Eq.mp (congrArg obligations (compatible operation)) concrete.2
    obtain ⟨tag, exactTag⟩ := OperationReindex.oldGuard_onto base lookup caller premise
    have sameInputs : actualInputs = fun slot => OperationReindex.term base lookup C (inputs slot) :=
      funext fun slot => OperationReindex.lower_code base lookup (args slot)
    have available := wide tag
    change Writer (Move ctx) (((Move caller).test C tag).substitutePositive actualInputs) at available
    rw [sameInputs, OperationReindex.guard_substitute, exactTag] at available
    exact (written_iff_reindex base lookup injective ctx _).mp available

include compatible injective in
theorem prefixes_reflect {arity : Arity J} (ctx : Context Small arity)
    (found : PrefixReads (C := C) new (Move ctx)) :
    PrefixReads (C := C) old ctx := by
  induction ctx with
  | empty => exact True.intro
  | @extend prior I sort cube previous fields ih =>
    refine ⟨ih found.1, ?_⟩
    intro source
    let moved : { index // ((fields index).map (OperationReindex.index base lookup)).isSome } :=
      ⟨source.val, by simpa only [Option.isSome_map] using source.property⟩
    let field := (fields source.val).get source.property
    have exactField : ((fields moved.val).map (OperationReindex.index base lookup)).get moved.property =
        OperationReindex.index base lookup field := Option.get_map
    have guard := found.2 moved
    change (((fields moved.val).map (OperationReindex.index base lookup)).get moved.property).expected.Licensed
      new C (Writer (Move previous)) at guard
    rw [exactField] at guard
    exact licensed_reflect base lookup injective old new compatible previous field.expected guard

include compatible injective in
theorem equation_reflect {i d} (law : Signature.Equation Small i d)
    (found : let moved := OperationReindex.equation base lookup law
      moved.result.Licensed new C (Writer (new.context moved.op))) :
    law.result.Licensed old C (Writer (old.context law.op)) := by
  have actual : (OperationReindex.code base lookup law.result).Licensed new C
      (Writer (new.context (OperationReindex.operation base lookup law.op))) := found
  rw [compatible law.op] at actual
  exact licensed_reflect base lookup injective old new compatible (old.context law.op) law.result actual

end Reflection

section FiniteSearch

open GuardTransitivity.Local (Vertex)
open ProfileCompiler.Independent.AppendConstruction.MaximalGuardPolicy (Listing)
open FiniteNamedCompiler (FiniteArity)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {arity : Arity J} (ctx : Context sig arity)

variable (listing : Listing C ctx)

private theorem path_listed {one next : DemandComparison.Packed (sig.profile C) arity.scope}
    (seen : FiniteGuardPaths.Path (Edge (DeclarativeRaw.PrefixAssumptions C ctx)) one next) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge listing.tests) one next := by
  induction seen with
  | edge edge =>
    obtain ⟨written, present, one | two⟩ := edge
    · exact .edge (.inl (List.mem_filterMap.mpr ⟨written, (listing.exact_tests written).mpr present, one⟩))
    · exact .edge (.inr (List.mem_filterMap.mpr ⟨written, (listing.exact_tests written).mpr present, two⟩))
  | trans _ _ before after => exact .trans before after

theorem known_of_listing (query : DemandTest (sig.profile C) arity.scope) :
    Writer ctx query ↔ GuardTransitivity.Known listing.tests query := by
  constructor
  · intro seen
    cases query with
    | defined term => exact (listing.exact_tests _).mpr seen
    | equal left right => exact path_listed ctx listing seen
  · intro proof
    exact (witness_iff (DeclarativeRaw.PrefixAssumptions C ctx) query).mp
      ⟨⟨listing.tests, fun query found => (listing.exact_tests query).mp found, proof⟩⟩

variable (compare : ∀ query : DemandTest (sig.profile C) arity.scope, DecidableEq (Vertex listing.tests query))

def finiteSupport : PrefixSupport C ctx :=
  ⟨listing.tests, (fun query found => (listing.exact_tests query).mp found), fun query => some (compare query)⟩

theorem certified_finite (query : DemandTest (sig.profile C) arity.scope) :
    (finiteSupport ctx listing compare).CertifiedQuery query ↔ Writer ctx query :=
  ⟨fun proof => (known_of_listing ctx listing query).mpr proof.2,
    fun proof => ⟨rfl, (known_of_listing ctx listing query).mp proof⟩⟩

/-- Finite witness search invokes the actual graph checker with the
    supplied comparisons on only the selected query vocabulary. -/
def readFinite (query : DemandTest (sig.profile C) arity.scope) :
    Option (Witness (DeclarativeRaw.PrefixAssumptions C ctx) query) :=
  (DeclarativeRaw.PrefixSupport.checkTest (finiteSupport ctx listing compare) query).map fun proof =>
    ⟨listing.tests, fun written belongs => (listing.exact_tests written).mp belongs, proof.down.2⟩

theorem readFinite_iff (query : DemandTest (sig.profile C) arity.scope) :
    (readFinite ctx listing compare query).isSome ↔ Writer ctx query := by
  simp only [readFinite, Option.isSome_map]
  exact (DeclarativeRaw.PrefixSupport.checkTest_iff _ query).trans (certified_finite ctx listing compare query)

variable (domains : Domains sig) (profiles : ∀ op, FiniteArity (sig.head op).inputs)

/-- Reuse the finite compiler's effective structural code check.
    Only the scope basis and comparison on its actual finite
    vocabulary are required, together with actual slot covers. -/
def checkFiniteCode {i d} (body : Code sig arity.scope i d) :
    Option (PLift (body.Licensed domains C (Writer ctx))) :=
  (FiniteNamedCompiler.codeGuards profiles domains (finiteSupport ctx listing compare) body).map fun proof =>
    ⟨licensed_from_finite ctx domains _ body proof.down⟩

theorem checkFiniteCode_iff {i d} (body : Code sig arity.scope i d) :
    (checkFiniteCode ctx listing compare domains profiles body).isSome ↔ body.Licensed domains C (Writer ctx) := by
  simp only [checkFiniteCode, Option.isSome_map]
  refine (FiniteNamedCompiler.codeGuards_iff profiles domains _ body).trans ?_
  constructor
  · exact licensed_from_finite ctx domains _ body
  · intro found
    apply (DeclarativeRaw.LocalCode.licensed_iff domains (finiteSupport ctx listing compare) body).mp
    exact licensed_map domains (fun query proof => (certified_finite ctx listing compare query).mpr proof) found

/-- Only the present guarded fields require a finite cover at each
    telescope layer. Vacant fields contribute no checks. -/
inductive PrefixListings (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {arity : Arity J}, Context sig arity → Type (m+1) where
  | empty : PrefixListings C .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {earlier : Context sig prior}
      {fields : ∀ tag, Option (IndexAt sig prior.scope (sort tag) (cube tag))}
      (spine : PrefixListings C earlier) (basis : Listing C earlier)
      (compare : ∀ query : DemandTest (sig.profile C) prior.scope, DecidableEq (Vertex basis.tests query))
      (positions : FiniteNamedCompiler.Cover {tag // (fields tag).isSome}) :
      PrefixListings C (.extend earlier fields)

def checkFinitePrefix : ∀ {arity : Arity J} {ctx : Context sig arity}, PrefixListings C ctx →
    Option (PLift (PrefixReads (C := C) domains ctx))
  | _, _, .empty => some ⟨True.intro⟩
  | _, _, .extend (earlier := earlier) (fields := fields) spine basis compare positions =>
    Assembly.pair (checkFinitePrefix spine) (positions.gather (fun chosen =>
      checkFiniteCode earlier basis compare domains profiles ((fields chosen.val).get chosen.property).expected))

theorem checkFinitePrefix_iff {arity : Arity J} {ctx : Context sig arity} (available : PrefixListings C ctx) :
    (checkFinitePrefix domains profiles available).isSome ↔ PrefixReads (C := C) domains ctx := by
  induction available with
  | empty => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | @extend prior I sort cube earlier fields spine basis compare positions ih =>
    erw [checkFinitePrefix, Assembly.pair_iff, FiniteNamedCompiler.Cover.gather_iff]
    exact and_congr ih (forall_congr' fun tag =>
      checkFiniteCode_iff earlier basis compare domains profiles ((fields tag.val).get tag.property).expected)

end FiniteSearch

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open GeneratedPrefixes (Address)
open AppendConstruction
open AdaptiveGuards (PrefixReads Writer)

universe m

section Search

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole}
  (source : ScopedRaw header body)
  (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj)
  (solver : Assembly.{m}) (part : Selection header body)

set_option hygiene false in
local notation "StageAt(" p ")" => checkedHeader whole (p).visible header
set_option hygiene false in
local notation "ScopeAt(" p ")" => (scopedSource source (p) sortEq).checked

private def endpointChecks {P Q : Prop} (zero : Option (PLift P)) (one : Option (PLift Q)) :
    Option (PLift (∀ side : Bool, match side with | false => P | true => Q)) :=
  (Assembly.pair zero one).map fun data => ⟨fun | false => data.down.1 | true => data.down.2⟩

/-- Search the actual instantiated adaptive guards for one retained
    declaration. Every external choice of a root and both signed
    endpoints of a cell are visited. -/
noncomputable def checkAddress :
    ∀ (address : Address body) (retained : part.keeps address),
      Option (PLift (Obligation source part C sortEq address retained))
  | .root root, _ =>
    (Assembly.gather solver (fun choice : {op : (StageAt(part)).signature.Operation // op.1.val = root} =>
      AdaptiveGuards.checkPrefix (C := C) (ScopeAt(part)).domains solver ((ScopeAt(part)).domains.context choice.val))).map
        (fun all => ⟨fun op rooted => all.down ⟨op,rooted⟩⟩)
  | .index (i := i) (d := d) name, retained =>
    let law := HeaderInclusion.observation ((ScopeAt(part)).indices ⟨i,d,⟨name,retained⟩⟩)
    AdaptiveGuards.checkCode (C := C) ((ScopeAt(part)).domains.context law.op) (ScopeAt(part)).domains solver law.result
  | .cell name, retained =>
    let data := selectedCell source part sortEq ⟨name,retained⟩
    let test := fun side => AdaptiveGuards.checkCode (C := C) ((ScopeAt(part)).domains.context data.2.1)
      (ScopeAt(part)).domains solver (data.2.2.endpoint side)
    (endpointChecks (test false) (test true)).map fun proofs => ⟨fun | false => proofs.down false | true => proofs.down true⟩

theorem checkAddress_iff (complete : solver.Complete) (address : Address body) (retained : part.keeps address) :
    (checkAddress source C sortEq solver part address retained).isSome ↔ Obligation source part C sortEq address retained := by
  cases address with
  | root root =>
    rw [checkAddress, Option.isSome_map, Assembly.gather_iff solver complete]
    constructor
    · intro all op rooted
      exact (AdaptiveGuards.checkPrefix_iff (C := C) _ solver complete ((ScopeAt(part)).domains.context op)).mp (all ⟨op,rooted⟩)
    · intro believes selected
      exact (AdaptiveGuards.checkPrefix_iff (C := C) _ solver complete ((ScopeAt(part)).domains.context selected.val)).mpr (believes selected.val selected.property)
  | @index i d name =>
    let law := HeaderInclusion.observation ((ScopeAt(part)).indices ⟨i,d,⟨name,retained⟩⟩)
    exact AdaptiveGuards.checkCode_iff (C := C) ((ScopeAt(part)).domains.context law.op) (ScopeAt(part)).domains solver complete law.result
  | cell name =>
    let data := selectedCell source part sortEq ⟨name,retained⟩
    let read := fun side => AdaptiveGuards.checkCode (C := C) ((ScopeAt(part)).domains.context data.2.1)
      (ScopeAt(part)).domains solver (data.2.2.endpoint side)
    change ((endpointChecks (read false) (read true)).map _).isSome ↔ _
    rw [Option.isSome_map, endpointChecks, Option.isSome_map, Assembly.pair_iff]
    have exact (side : Bool) := AdaptiveGuards.checkCode_iff (C := C) ((ScopeAt(part)).domains.context data.2.1)
      (ScopeAt(part)).domains solver complete (data.2.2.endpoint side)
    constructor
    · intro success side
      cases side
      · exact (exact false).mp success.1
      · exact (exact true).mp success.2
    · intro all
      exact ⟨(exact false).mpr (all false), (exact true).mpr (all true)⟩

noncomputable def checkFresh (address : Address body) : Option (PLift (Fresh source C sortEq address)) :=
  checkAddress source C sortEq solver (Selection.after header body address) address (.inl rfl)

theorem checkFresh_iff (complete : solver.Complete) (address : Address body) :
    (checkFresh source C sortEq solver address).isSome ↔ Fresh source C sortEq address :=
  checkAddress_iff source C sortEq solver (Selection.after header body address) complete address (.inl rfl)

/-- The fresh-rule witness is the value returned by the actual local
    guard search. It does not require a second externally supplied proof. -/
theorem foundRule (all : ∀ address, (checkFresh source C sortEq solver address).isSome) :
    FreshRule source C sortEq :=
  fun address _ => ((checkFresh source C sortEq solver address).get (all address)).down

theorem replay_of_search (descends : WellFounded (Needs header body))
    (all : ∀ address, (checkFresh source C sortEq solver address).isSome) :
    AdaptiveSequential.check body C sorts sortEq =
      some ((generatedSchedule source descends (foundRule source C sortEq solver all)).compile none) :=
  whole_replays source descends (foundRule source C sortEq solver all)

end Search

section Completeness

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {whole : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts whole} {body : Body (J := J) whole}
  (source : ScopedRaw header body)
  (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "StageAt(" p ")" => checkedHeader whole (p).visible header
set_option hygiene false in
local notation "ScopeAt(" p ")" => (scopedSource source (p) sortEq).checked
set_option hygiene false in
local notation "Principal(" key ")" => Selection.after header body key
set_option hygiene false in
local notation "Lift(" p ")" => (fun value : {root : Root // (p).visible root} => value.val)
set_option hygiene false in
local notation "WideDomain" => source.scope.domains

/-- Acceptance reflects back to the principal scopes for the actual
    adaptive vocabulary. All finite witnesses can be readdressed. -/
theorem conditions_restrict (part : Selection header body)
    (found : AdaptiveGuards.Scoped.Conditions source.scope.directShape C) :
    AdaptiveGuards.Scoped.Conditions (ScopeAt(part)).directShape C := by
  have compatible := fun op => (domain_exact (sortEq := sortEq) source part op).symm
  have injective : ∀ {a b : {root : Root // part.visible root}}, Lift(part) a = Lift(part) b → a = b :=
    fun eq => Subtype.ext eq
  refine ⟨?_, ?_, (scopedSource source part sortEq).size, ?_⟩
  · intro op
    let requested := fun ctx : Context header.signature ((StageAt(part)).signature.head op).inputs =>
      PrefixReads (C := C) WideDomain ctx
    have named := Eq.mp (congrArg requested (compatible op))
      (found.1 (OperationReindex.operation header.signature (Lift(part)) op))
    exact AdaptiveGuards.prefixes_reflect header.signature (Lift(part)) injective
      (ScopeAt(part)).domains WideDomain compatible _ named
  · rintro ⟨i,d,name⟩
    let checked := HeaderInclusion.observation ((ScopeAt(part)).indices ⟨i,d,name⟩)
    let visited := fun law : Signature.Equation header.signature i d =>
      law.result.Licensed WideDomain C (Writer ((WideDomain).context law.op))
    have named := Eq.mpr (congrArg visited (index_exact (sortEq := sortEq) source part name))
      (found.2.1 ⟨i,d,name.val⟩)
    exact AdaptiveGuards.equation_reflect header.signature (Lift(part)) injective
      (ScopeAt(part)).domains WideDomain compatible checked named
  · rintro ⟨name,side⟩
    let checked := selectedCell source part sortEq name
    let visited := fun datum : HeaderInclusion.CellData header.signature =>
      (datum.2.2.endpoint side).Licensed WideDomain C (Writer ((WideDomain).context datum.2.1))
    have named := Eq.mpr (congrArg visited (cell_exact (sortEq := sortEq) source part name))
      (found.2.2.2 (name.val,side))
    exact AdaptiveGuards.equation_reflect header.signature (Lift(part)) injective
      (ScopeAt(part)).domains WideDomain compatible (checked.2.2.equation side) named

theorem fresh_of_conditions (found : AdaptiveGuards.Scoped.Conditions source.scope.directShape C)
    (address : Address body) : Fresh source C sortEq address :=
  (conditions_iff source (Principal(address)) C sortEq).mp (conditions_restrict source C sortEq (Principal(address)) found)
    address (.inl rfl)

/-- Canonical principal scopes cover all the adaptive tests of the
    whole source, even when several declarations share a dependency cycle. -/
theorem conditions_of_fresh (all : ∀ address, Fresh source C sortEq address) :
    AdaptiveGuards.Scoped.Conditions source.scope.directShape C := by
  refine ⟨?_, ?_, source.dimensions, ?_⟩
  · intro op
    let part := Principal(.root op.1)
    let former : (StageAt(part)).signature.Operation := ⟨⟨op.1, Or.inl rfl⟩, op.2⟩
    have compatible := fun old => (domain_exact (sortEq := sortEq) source part old).symm
    have proof := AdaptiveGuards.prefixes_reindex header.signature (Lift(part)) (ScopeAt(part)).domains
      WideDomain compatible ((ScopeAt(part)).domains.context former) (all (.root op.1) former rfl)
    let requested := fun ctx : Context header.signature (header.signature.head op).inputs =>
      PrefixReads (C := C) WideDomain ctx
    exact Eq.mpr (congrArg requested (compatible former)) proof
  · rintro ⟨i,d,name⟩
    let part := Principal(.index name)
    let former : part.Indices i d := ⟨name, Or.inl rfl⟩
    let checked := HeaderInclusion.observation ((ScopeAt(part)).indices ⟨i,d,former⟩)
    let visited := fun law : Signature.Equation header.signature i d =>
      law.result.Licensed WideDomain C (Writer ((WideDomain).context law.op))
    have compatible := fun old => (domain_exact (sortEq := sortEq) source part old).symm
    have proof := AdaptiveGuards.equation_reindex header.signature (Lift(part)) (ScopeAt(part)).domains
      WideDomain compatible checked (all (.index name))
    exact Eq.mp (congrArg visited (index_exact (sortEq := sortEq) source part former)) proof
  · rintro ⟨name,side⟩
    let part := Principal(.cell name)
    let former : part.Cells := ⟨name, Or.inl rfl⟩
    let checked := selectedCell source part sortEq former
    let visited := fun datum : HeaderInclusion.CellData header.signature =>
      (datum.2.2.endpoint side).Licensed WideDomain C (Writer ((WideDomain).context datum.2.1))
    have compatible := fun old => (domain_exact (sortEq := sortEq) source part old).symm
    have proof := AdaptiveGuards.equation_reindex header.signature (Lift(part)) (ScopeAt(part)).domains
      WideDomain compatible (checked.2.2.equation side) (all (.cell name) side)
    exact Eq.mp (congrArg visited (cell_exact (sortEq := sortEq) source part former)) proof

theorem whole_conditions_iff :
    AdaptiveGuards.Scoped.Conditions source.scope.directShape C ↔ ∀ address, Fresh source C sortEq address :=
  ⟨fresh_of_conditions source C sortEq, conditions_of_fresh source C sortEq⟩

theorem whole_check_conditions :
    (AdaptiveSequential.check body C sorts sortEq).isSome ↔ AdaptiveGuards.Scoped.Conditions source.scope.directShape C := by
  unfold AdaptiveSequential.check
  rw [Table.check_replay sorts whole Assembly.classical Assembly.classical_complete header]
  change ((body.lower header sortEq Assembly.classical).attach.bind _).isSome ↔ _
  rw [Option.attach_eq_some _ ⟨source.reads.named, PointwiseCompiler.BodyReading.lower header sortEq body source.reads⟩]
  change ((source.reads.named.scope sortEq Assembly.classical).bind _).isSome ↔ _
  rw [source.reads.named.scope_replay sortEq Assembly.classical Assembly.classical_complete source.scope]
  simp only [Option.bind_some]
  have meaning := AdaptiveGuards.Scoped.run_iff source.scope.directShape C Assembly.classical Assembly.classical_complete
  cases result : AdaptiveGuards.Scoped.run source.scope.directShape C Assembly.classical with
  | none => simpa only [result, Option.isSome_none] using meaning
  | some guards => simpa only [result, Option.isSome_some] using meaning

/-- Exact criterion for the actual adaptive compiler in its
    written-premise vocabulary. The local searches are both sound
    and complete once the header and initial scope are fixed. -/
theorem whole_check_iff (solver : Assembly.{m}) (complete : solver.Complete) :
    (AdaptiveSequential.check body C sorts sortEq).isSome ↔
      ∀ address, (checkFresh source C sortEq solver address).isSome :=
  (whole_check_conditions source C sortEq).trans
    ((whole_conditions_iff source C sortEq).trans (forall_congr' fun address => (checkFresh_iff source C sortEq solver complete address).symm))

/-- Direct assembly and exact replay from checked fresh obligations.
    The declaration-driven scheduled replay can also be chosen when
    the dependency order is well founded. -/
noncomputable def directCompiler (solver : Assembly.{m}) (all : ∀ address, (checkFresh source C sortEq solver address).isSome) :
    AdaptiveSequential.Compiled C sorts sortEq body :=
  ⟨header, source.reads.named, PointwiseCompiler.BodyReading.lower header sortEq body source.reads, source.scope,
    conditions_of_fresh source C sortEq (fun address => ((checkFresh source C sortEq solver address).get (all address)).down)⟩

theorem direct_replay (solver : Assembly.{m}) (all : ∀ address, (checkFresh source C sortEq solver address).isSome) :
    AdaptiveSequential.check body C sorts sortEq = some (directCompiler source C sortEq solver all) :=
  AdaptiveSequential.check_replay body _

end Completeness

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.ScopedDependencyAssembly
