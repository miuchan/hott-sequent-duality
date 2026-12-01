import CubicalSignatureScopedFinitePreparation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope

open Signature LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open RawPrefixRecovery.ScopedDependencyAssembly.FiniteCompilation (ScopedRun)
open FiniteNamedCompiler (Cover)
open AdaptiveGuards (ArityLayout checkFinitePrefix checkFiniteCode)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts table} {body : Body (J := J) table} {sortEq : DecidableEq J.Obj}

/-- One finite layout for the operations of the whole checked header,
    with covers for the original indexed and cell addresses. -/
structure Layouts (header : Table.Checked sorts table) (body : Body (J := J) table) where
  operations : ConstructorOperands.Layout header.signature.Operation
  profiles : ∀ op, ArityLayout (header.signature.head op).inputs
  indices : Cover ((i : J.Obj) × (d : Nat) × body.IndexLaw i d)
  cells : Cover body.Identity

section WholeGuards

variable (C : DiagramChain.{m,m,m,m} S J)
  (arrows : ∀ i k, DecidableEq (J.Hom i k))
  (layout : Layouts header body) (run : ScopedRun header body sortEq)

private def checkPrefixAt (op : header.signature.Operation) :
    Option (PLift (AdaptiveGuards.PrefixReads (C := C) run.scope.domains (run.scope.domains.context op))) :=
  checkFinitePrefix run.scope.domains (fun op => (layout.profiles op).finite)
    (AdaptiveGuards.synthesizePrefixListings layout.profiles layout.operations.eq sortEq arrows
      (layout.profiles op) (run.scope.domains.context op))

private def checkCodeAt (op : header.signature.Operation) {i d}
    (code : Code header.signature (header.signature.head op).inputs.scope i d) :
    Option (PLift (code.Licensed run.scope.domains C (AdaptiveGuards.Writer (run.scope.domains.context op)))) :=
  let ctx := run.scope.domains.context op
  let basis := AdaptiveGuards.testListing (C := C) ctx (layout.profiles op).finite
  let compare := AdaptiveGuards.vertexEquality basis.tests
    (AdaptiveGuards.compareAt layout.profiles layout.operations.eq sortEq arrows (layout.profiles op))
  checkFiniteCode ctx basis compare run.scope.domains (fun chosen => (layout.profiles chosen).finite) code

private def checkDimension (name : run.named.Identity) :
    Option (PLift ((header.signature.head (run.scope.cells name).op.val).cube = run.named.dimension name + 1)) :=
  if same : (header.signature.head (run.scope.cells name).op.val).cube = run.named.dimension name + 1 then
    some ⟨same⟩ else none

private def signedCells (cells : Cover run.named.Identity) : Cover (run.named.Identity × Bool) where
  entries := cells.entries.flatMap fun name => [(name,false), (name,true)]
  covers := fun ⟨name, side⟩ => List.mem_flatMap.mpr ⟨name, cells.covers name, by cases side <;> simp⟩

/-- Check all actual scoped clauses in the whole source. Principal
    prefix recovery is unnecessary for this execution path. -/
def checkGuards (indices : Cover run.named.IndexAddress) (cells : Cover run.named.Identity) :
    Option (PLift (AdaptiveGuards.Scoped.Conditions run.scope.directShape C)) :=
  Assembly.pair ((ArityLayout.cover layout.operations).gather (checkPrefixAt C arrows layout run))
    (Assembly.pair (indices.gather fun name =>
      checkCodeAt C arrows layout run (run.scope.indices name).op.val (run.scope.indices name).body.code)
      (Assembly.pair (cells.gather (checkDimension run))
        ((signedCells run cells).gather fun tag =>
          checkCodeAt C arrows layout run (run.scope.cells tag.1).op.val ((run.scope.cells tag.1).ends tag.2).code)))

theorem checkGuards_iff (indices : Cover run.named.IndexAddress) (cells : Cover run.named.Identity) :
    (checkGuards C arrows layout run indices cells).isSome ↔ AdaptiveGuards.Scoped.Conditions run.scope.directShape C := by
  unfold checkGuards AdaptiveGuards.Scoped.Conditions
  refine (Assembly.pair_iff _ _).trans (and_congr ?_ ((Assembly.pair_iff _ _).trans (and_congr ?_ ?_)))
  · exact (Cover.gather_iff _ _).trans (forall_congr' fun _ => AdaptiveGuards.checkFinitePrefix_iff _ _ _)
  · exact (Cover.gather_iff _ _).trans (forall_congr' fun _ => AdaptiveGuards.checkFiniteCode_iff _ _ _ _ _ _)
  · refine (Assembly.pair_iff _ _).trans (and_congr ((Cover.gather_iff _ _).trans ?_) ((Cover.gather_iff _ _).trans ?_))
    · apply forall_congr'
      intro name
      change (checkDimension run name).isSome ↔ (header.signature.head (run.scope.cells name).op.val).cube = run.named.dimension name + 1
      unfold checkDimension
      split <;> simp_all
    · exact forall_congr' fun _ => AdaptiveGuards.checkFiniteCode_iff _ _ _ _ _ _

end WholeGuards

/-- The runtime retains the structural alignment of each written
    declaration with its checked header. It is unique. -/
structure AlignedHeader (header : Table.Checked sorts table) where
  alignment (root : Root) :
    Alignment (table.declare root) (header.declarations root).telescope (header.declarations root).reader

namespace AlignedHeader

variable (opened : AlignedHeader header)

def rawOperation (op : header.signature.Operation) : table.RawOperation :=
  let picked := header.interleaved.decode op
  ⟨picked.1, (opened.alignment picked.1).decode picked.2⟩

theorem rawOperation_exact (op : header.signature.Operation) :
    opened.rawOperation op = header.rawOperation op := by
  let picked := header.interleaved.decode op
  change (⟨picked.1, (opened.alignment picked.1).decode picked.2⟩ : table.RawOperation) =
    ⟨picked.1, (header.alignment picked.1).decode picked.2⟩
  rw [Subsingleton.elim (opened.alignment picked.1) (header.alignment picked.1)]

def rawReference {name} (selected : header.names.Reference name) : table.RawReference name :=
  ⟨opened.rawOperation selected.val, by
    rw [opened.rawOperation_exact, ← header.raw_lookup_iff name, (header.names.exact _ _).mpr selected.property]
    rfl⟩

theorem rawReference_exact {name} (selected : header.names.Reference name) :
    opened.rawReference selected = header.rawReference selected :=
  Subtype.ext (opened.rawOperation_exact selected.val)

def inputFit (op : header.signature.Operation) :
    Layout.Fits J (table.rawLayout (opened.rawOperation op)) (header.signature.head op).inputs :=
  let picked := header.interleaved.decode op
  let headEq : header.signature.head op = header.interleaved.head picked :=
    (congrArg header.signature.head (header.interleaved.encode_decode op)).symm.trans
      (header.interleaved.head_lower picked)
  (congrArg Head.inputs headEq).symm ▸ (opened.alignment picked.1).fit .empty .empty picked.2

theorem inputFit_exact (op : header.signature.Operation) :
    HEq (opened.inputFit op) (header.inputFit op) := by
  let fitFamily (raw : table.RawOperation) := Layout.Fits J (table.rawLayout raw) (header.signature.head op).inputs
  let same := congrArg fitFamily (opened.rawOperation_exact op)
  exact (cast_heq same (opened.inputFit op)).symm.trans
    (heq_of_eq (Subsingleton.elim (cast same (opened.inputFit op)) (header.inputFit op)))

private theorem argument_exact {name} (ref : header.names.Reference name)
    (slot : (header.signature.head ref.val).inputs.scope.Variable)
    (args : ∀ raw : table.RawReference name, (table.rawLayout raw.val).Slot → Term (J := J) table) :
    args (opened.rawReference ref) ((opened.inputFit ref.val).decode slot) =
      args (header.rawReference ref) ((header.inputFit ref.val).decode slot) := by
  have replace (first next : table.RawReference name) (same : first = next)
      (before : Layout.Fits J (table.rawLayout first.val) (header.signature.head ref.val).inputs)
      (after : Layout.Fits J (table.rawLayout next.val) (header.signature.head ref.val).inputs) :
      args first (before.decode slot) = args next (after.decode slot) := by
    subst next
    rw [Subsingleton.elim before after]
  exact replace _ _ (opened.rawReference_exact ref) _ _

/-- Lower caller arguments using the actual raw address of each typed slot. -/
def term : Term (J := J) table → DeclarativeRaw.Named.Raw VarLabel header.names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (term body)
  | .project i k arrow body => .project i k arrow (term body)
  | .call name args => .call name fun ref slot =>
    term (args (opened.rawReference ref) ((opened.inputFit ref.val).decode slot))
termination_by structural raw => raw

theorem term_exact (raw : Term (J := J) table) : opened.term raw = raw.lower header := by
  induction raw with
  | var _ => rfl
  | restrict _ _ _ _ ih => exact congrArg _ ih
  | project _ _ _ _ ih => exact congrArg _ ih
  | call name args ih =>
    unfold term Term.lower
    congr 1
    funext ref slot
    exact (ih (opened.rawReference ref) ((opened.inputFit ref.val).decode slot)).trans
      (congrArg (Term.lower header) (opened.argument_exact ref slot args))

private def bindings {name} (selected : header.names.Reference name)
    (rawNames : ∀ raw : table.RawReference name, Names VarLabel (table.rawLayout raw.val).Slot) :
    Names VarLabel (header.signature.head selected.val).inputs.scope.Variable :=
  (opened.inputFit selected.val).bindings (rawNames (opened.rawReference selected))

private theorem bindings_exact {name} (selected : header.names.Reference name)
    (rawNames : ∀ raw : table.RawReference name, Names VarLabel (table.rawLayout raw.val).Slot) :
    opened.bindings selected rawNames = (header.inputFit selected.val).bindings (rawNames (header.rawReference selected)) := by
  have replace (first next : table.RawReference name) (same : first = next)
      (before : Layout.Fits J (table.rawLayout first.val) (header.signature.head selected.val).inputs)
      (after : Layout.Fits J (table.rawLayout next.val) (header.signature.head selected.val).inputs) :
      before.bindings (rawNames first) = after.bindings (rawNames next) := by
    subst next
    rw [Subsingleton.elim before after]
  exact replace _ _ (opened.rawReference_exact selected) _ _

private def readIndex {arity : Arity J} (sortEq : DecidableEq J.Obj)
    (sort : J.Obj) (cube : Nat) (index : Index (J := J) table) :
    Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names arity sort cube) :=
  (index.observe.check sortEq sort cube).map fun read =>
    ⟨index.parent, index.dimension, read.project, read.restrict, opened.term index.expected⟩

private theorem readIndex_exact {arity : Arity J} (sortEq : DecidableEq J.Obj)
    (sort : J.Obj) (cube : Nat) (index : Index (J := J) table) :
    opened.readIndex (arity := arity) sortEq sort cube index = index.lower header sortEq sort cube := by
  unfold readIndex Index.lower
  rw [opened.term_exact]

def domain (sortEq : DecidableEq J.Obj) : ∀ {written : Layout.{m}} {arity : Arity J},
    FiniteNamedCompiler.FiniteArity arity → Layout.Fits J written arity → Domains (J := J) table written →
      Option (DeclarativeRaw.Named.Telescope VarLabel header.names arity)
  | _, _, .empty, .empty, .empty => some .empty
  | _, _, .extend before slots, .extend (sort := sort) (cube := cube) fit, .extend raw names fields => do
    let prior ← domain sortEq before fit raw
    let attempt (tag : _) : Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names _ (sort tag) (cube tag))) :=
      match fields tag with
      | none => some none
      | some index => (opened.readIndex sortEq (sort tag) (cube tag) index).map some
    let actual ← slots.collect attempt
    return .extend prior (fit.bindings names) actual

theorem domain_exact (sortEq : DecidableEq J.Obj) {written : Layout.{m}} {arity : Arity J}
    (positions : FiniteNamedCompiler.FiniteArity arity) (fit : Layout.Fits J written arity) (raw : Domains (J := J) table written) :
    opened.domain sortEq positions fit raw = FiniteNamedCompiler.IndependentBody.domainLower header sortEq positions fit raw := by
  induction fit with
  | empty => cases positions; cases raw; rfl
  | @extend written priorArity I sort cube previous ih =>
    cases positions with
    | extend before slots =>
      cases raw with
      | extend prior names fields =>
        rw [domain, FiniteNamedCompiler.IndependentBody.domainLower, ih before prior]
        let readNew (tag : I) : Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names priorArity (sort tag) (cube tag))) :=
          match fields tag with
          | none => some none
          | some index => (opened.readIndex sortEq (sort tag) (cube tag) index).map some
        let readOld (tag : I) : Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names priorArity (sort tag) (cube tag))) :=
          match fields tag with
          | none => some none
          | some index => (index.lower header sortEq (sort tag) (cube tag)).map some
        have exactReads : readNew = readOld := by
          funext tag
          unfold readNew readOld
          cases fields tag with
          | none => rfl
          | some found => exact congrArg (Option.map some) (opened.readIndex_exact sortEq _ _ found)
        let rest (steps : ∀ tag, Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names priorArity (sort tag) (cube tag)))) := do
          let accepted ← FiniteNamedCompiler.IndependentBody.domainLower header sortEq before previous prior
          let outputs ← slots.collect steps
          pure (.extend accepted (previous.bindings names) outputs : DeclarativeRaw.Named.Telescope VarLabel header.names (.extend priorArity I sort cube))
        exact congrArg rest exactReads

def equation (sortEq : DecidableEq J.Obj) {i d} (raw : Equation (J := J) table i d) :
    Option (DeclarativeRaw.Named.Equation VarLabel header.names i d) :=
  match header.names.read raw.subject with
  | none => none
  | some selected =>
    (raw.observe.check sortEq (header.signature.head selected.val).sort (header.signature.head selected.val).cube).map
      fun read => {
        subject := raw.subject
        face := fun ref => congrArg (fun op => (header.signature.head op).cube)
          (Option.some.inj ((header.names.exact _ _).mpr selected.property |>.symm.trans
            ((header.names.exact _ _).mpr ref.property))) ▸ read.restrict
        arrow := fun ref => congrArg (fun op => (header.signature.head op).sort)
          (Option.some.inj ((header.names.exact _ _).mpr selected.property |>.symm.trans
            ((header.names.exact _ _).mpr ref.property))) ▸ read.project
        names := fun ref => opened.bindings ref raw.names
        rhs := fun ref => opened.term (raw.rhs (opened.rawReference ref)) }

theorem equation_exact (sortEq : DecidableEq J.Obj) {i d} (raw : Equation (J := J) table i d) :
    opened.equation sortEq raw = raw.lower header sortEq := by
  unfold equation Equation.lower
  cases header.names.read raw.subject with
  | none => rfl
  | some selected =>
    let checks := raw.observe.check sortEq (header.signature.head selected.val).sort (header.signature.head selected.val).cube
    change Option.map _ checks = Option.map _ checks
    apply congrArg (fun translate => Option.map translate checks)
    funext read
    congr 1
    · funext ref
      exact opened.bindings_exact ref raw.names
    · funext ref
      exact (opened.term_exact _).trans (congrArg (Term.lower header ∘ raw.rhs) (opened.rawReference_exact ref))

def cell (raw : Cell (J := J) table) : DeclarativeRaw.Named.Cell VarLabel header.names raw.dimension where
  subject := raw.subject
  names ref := opened.bindings ref raw.names
  endpoint ref side := opened.term (raw.endpoint (opened.rawReference ref) side)

theorem cell_exact (raw : Cell (J := J) table) : opened.cell raw = raw.lower header := by
  unfold cell Cell.lower
  congr 1
  · funext ref
    exact opened.bindings_exact ref raw.names
  · funext ref side
    exact (opened.term_exact _).trans
      (congrArg (fun candidate => (raw.endpoint candidate side).lower header) (opened.rawReference_exact ref))

private theorem argumentDomain_exact (sortEq : DecidableEq J.Obj) (op : header.signature.Operation)
    (positions : FiniteNamedCompiler.FiniteArity (header.signature.head op).inputs) :
    opened.domain sortEq positions (opened.inputFit op) (body.arguments (opened.rawOperation op)) =
      FiniteNamedCompiler.IndependentBody.domainLower header sortEq positions (header.inputFit op)
        (body.arguments (header.rawOperation op)) := by
  have replace (first next : table.RawOperation) (same : first = next)
      (before : Layout.Fits J (table.rawLayout first) (header.signature.head op).inputs)
      (after : Layout.Fits J (table.rawLayout next) (header.signature.head op).inputs) :
      opened.domain sortEq positions before (body.arguments first) =
        FiniteNamedCompiler.IndependentBody.domainLower header sortEq positions after (body.arguments next) := by
    subst next
    rw [Subsingleton.elim before after]
    exact opened.domain_exact sortEq _ _ _
  exact replace _ _ (opened.rawOperation_exact op) _ _

def lower (sortEq : DecidableEq J.Obj) (layout : Layouts header body) :
    Option (FiniteNamedCompiler.IndependentBody.Lowered header body) := do
  let domains ← (ArityLayout.cover layout.operations).collect fun op =>
    opened.domain sortEq (layout.profiles op).finite (opened.inputFit op) (body.arguments (opened.rawOperation op))
  let indices ← layout.indices.collect fun a => opened.equation sortEq (body.index a.2.2)
  pure ⟨{
    arguments := domains
    IndexLaw := body.IndexLaw
    index := fun {i d} name => indices ⟨i,d,name⟩
    Identity := body.Identity
    dimension := fun name => (body.identity name).dimension
    identity := fun name => opened.cell (body.identity name)
  }, rfl, rfl⟩

private def footprint (layout : Layouts header body) : FiniteNamedCompiler.IndependentBody.BodyFootprint header body :=
  ⟨ArityLayout.cover layout.operations, fun op => (layout.profiles op).finite, layout.indices, layout.cells⟩

theorem lower_exact (sortEq : DecidableEq J.Obj) (layout : Layouts header body) :
    (opened.lower sortEq layout).map FiniteNamedCompiler.IndependentBody.Lowered.named = body.lower header sortEq Assembly.classical := by
  rw [← FiniteNamedCompiler.IndependentBody.lowerBody_agrees header sortEq body (footprint layout)
    Assembly.classical Assembly.classical_complete]
  unfold lower FiniteNamedCompiler.IndependentBody.lowerBody
  have args := funext (fun op => opened.argumentDomain_exact (body := body) sortEq op (layout.profiles op).finite)
  have laws := funext (fun a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d =>
    opened.equation_exact sortEq (body.index a.2.2))
  have cells := funext (fun name => opened.cell_exact (body.identity name))
  rw [args, laws, cells]
  rfl

private theorem loweredRead (sortEq : DecidableEq J.Obj) (layout : Layouts header body)
    (read : { value // opened.lower sortEq layout = some value }) :
    body.lower header sortEq Assembly.classical = some read.val.named :=
  (opened.lower_exact sortEq layout).symm.trans (congrArg (Option.map _) read.property)

/-- A finite run on actual written syntax returns the original checked
    scope together with the covers of its actual law addresses. -/
structure CoveredRun (header : Table.Checked sorts table) (body : Body (J := J) table) (sortEq : DecidableEq J.Obj) where
  run : ScopedRun header body sortEq
  indices : Cover run.named.IndexAddress
  cells : Cover run.named.Identity

def scope (sortEq : DecidableEq J.Obj) (layout : Layouts header body) :
    Option (CoveredRun header body sortEq) := do
  let read ← (opened.lower sortEq layout).attach
  let support := FiniteNamedCompiler.IndependentBody.namedFootprint header body (footprint layout) read.val
  let checked ← FiniteNamedCompiler.scopeCheck support sortEq
  return ⟨⟨read.val.named, opened.loweredRead sortEq layout read, checked⟩, support.indices, support.cells⟩

theorem scope_complete (sortEq : DecidableEq J.Obj) (layout : Layouts header body)
    (actual : ScopedRun header body sortEq) :
    ∃ prepared, opened.scope sortEq layout = some prepared ∧ prepared.run = actual := by
  have found := (opened.lower_exact sortEq layout).trans actual.read
  obtain ⟨read, runLower, agree⟩ := Option.map_eq_some_iff.mp found
  let native : read.named.Scoped := agree.symm ▸ actual.scope
  unfold scope
  rw [Option.attach_eq_some _ ⟨read, runLower⟩]
  let support := FiniteNamedCompiler.IndependentBody.namedFootprint header body (footprint layout) read
  change ∃ prepared : CoveredRun header body sortEq, (FiniteNamedCompiler.scopeCheck support sortEq).bind _ = some prepared ∧ prepared.run = actual
  rw [FiniteNamedCompiler.scope_replay support sortEq native]
  exact ⟨_, rfl, ScopedRun.exact _ actual⟩

end AlignedHeader


section Compiler

variable (C : DiagramChain.{m,m,m,m} S J)
  (arrows : ∀ i k, DecidableEq (J.Hom i k))
  (opened : AlignedHeader header) (layout : Layouts header body)

/-- The finite raw checker computes scope, then checks the actual
    adaptive rules across all operations, laws and signed endpoints. -/
def compile : Option (AdaptiveSequential.Compiled C sorts sortEq body) := do
  let prepared ← opened.scope sortEq layout
  match checkGuards C arrows layout prepared.run prepared.indices prepared.cells with
  | none => none
  | some checked => some ⟨header, prepared.run.named, prepared.run.read, prepared.run.scope, checked.down⟩

theorem compile_exact : compile (sortEq := sortEq) C arrows opened layout =
    AdaptiveSequential.check body C sorts sortEq := by
  cases finite : compile (sortEq := sortEq) C arrows opened layout with
  | some accepted => exact (AdaptiveSequential.check_replay body accepted).symm
  | none =>
    cases old : AdaptiveSequential.check body C sorts sortEq with
    | none => rfl
    | some accepted =>
      have sameHeader : header = accepted.headers :=
        Option.some.inj ((Table.check_replay sorts table Assembly.classical Assembly.classical_complete header).symm.trans
          (Table.check_replay sorts table Assembly.classical Assembly.classical_complete accepted.headers))
      have applyCompiler (result : AdaptiveSequential.Compiled C sorts sortEq body) (same : header = result.headers) : False := by
        cases result with
        | mk gotHeader named read scope guards =>
          change header = gotHeader at same
          subst gotHeader
          obtain ⟨prepared, found, equality⟩ := opened.scope_complete sortEq layout ⟨named,read,scope⟩
          have truth : AdaptiveGuards.Scoped.Conditions prepared.run.scope.directShape C := by
            rw [equality]
            exact guards
          have success := (checkGuards_iff C arrows layout prepared.run prepared.indices prepared.cells).mpr truth
          unfold compile at finite
          rw [found] at finite
          change (match checkGuards C arrows layout prepared.run prepared.indices prepared.cells with
            | none => none
            | some checked => some (AdaptiveSequential.Compiled.mk header prepared.run.named prepared.run.read prepared.run.scope checked.down)) = none at finite
          cases outcome : checkGuards C arrows layout prepared.run prepared.indices prepared.cells with
          | none => rw [outcome] at success; cases success
          | some output => rw [outcome] at finite; cases finite
      exact (applyCompiler accepted sameHeader).elim

end Compiler

section Headers

variable (sorts : Names SortLabel J.Obj)

/-- A finite cover for every actual written binder, including all
    external branches. The layout carries no judgment of acceptance. -/
inductive BinderCovers : ∀ {Scope : Type m}, Written SortLabel VarLabel Token Scope → Type (m+1) where
  | result {Scope : Type m} {names : Names VarLabel Scope} {shape} : BinderCovers (.result names shape)
  | product {Scope I : Type m} {names : Names VarLabel Scope} {fields} {body : Written SortLabel VarLabel Token (Scope ⊕ I)} :
      Cover I → BinderCovers body → BinderCovers (.product I names fields body)
  | external {Scope I : Type m} {names : Names Token I} {branches : I → Written SortLabel VarLabel Token Scope} :
      Cover I → (∀ i, BinderCovers (branches i)) → BinderCovers (.external I names branches)

structure AlignedDeclaration {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope) (earlier : Prefix J Scope) where
  checked : Written.Checked sorts raw earlier
  alignment : Alignment raw checked.telescope checked.reader

def readDeclaration : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope},
    BinderCovers raw → (earlier : Prefix J Scope) → Option (AlignedDeclaration sorts raw earlier)
  | _, .result names shape, .result, earlier =>
    (shape.check sorts names earlier).map fun found =>
      ⟨⟨.result found.profile.1 found.profile.2, .result, .result found.reads⟩, .result⟩
  | _, .product I names fields _, .product slots forest, earlier => do
    let chosen ← slots.collect (fun i => (fields i).check sorts names earlier)
    let profiles := fun i => (chosen i).profile
    let tail ← readDeclaration forest (earlier.extend profiles)
    return ⟨⟨.smallProduct I (fun i => (profiles i).1) (fun i => (profiles i).2) tail.checked.telescope,
      .product tail.checked.reader, .product (fun i => (chosen i).reads) tail.checked.reads⟩, .product tail.alignment⟩
  | _, .external I names _, .external choices each, earlier => do
    let chosen ← choices.collect (fun i => readDeclaration (each i) earlier)
    return ⟨⟨.external I (fun i => (chosen i).checked.telescope), .external names (fun i => (chosen i).checked.reader),
      .external (fun i => (chosen i).checked.reads)⟩, .external (fun i => (chosen i).alignment)⟩

private theorem collect_routes {I : Type m} {A B : I → Type (m+1)} (actual : Cover I)
    (attempt : ∀ i, Option (A i)) (forget : ∀ i, A i → B i) (base : ∀ i, Option (B i))
    (agrees : ∀ i, (attempt i).map (forget i) = base i) :
    (actual.collect attempt).map (fun found i => forget i (found i)) =
      DeclarativeRaw.Named.Assembly.collect Assembly.classical base := by
  cases finite : actual.collect attempt with
  | some found =>
    exact (DeclarativeRaw.Named.Assembly.collect_of_exact Assembly.classical Assembly.classical_complete
      (fun i => forget i (found i)) (fun i =>
        (agrees i).symm.trans (congrArg (Option.map (forget i)) (actual.collect_exact.mp finite i)))).symm
  | none =>
    cases original : DeclarativeRaw.Named.Assembly.collect Assembly.classical base with
    | none => rfl
    | some found =>
      have accept (i : I) : (attempt i).isSome := by
        have originalAt := DeclarativeRaw.Named.Assembly.collect_exact Assembly.classical original i
        have observed := (agrees i).trans originalAt
        obtain ⟨chosen, found, _⟩ := Option.map_eq_some_iff.mp observed
        exact Option.isSome_of_eq_some found
      have must := actual.collect_exact.mpr (fun i => (Option.some_get (accept i)).symm)
      rw [finite] at must
      cases must

theorem readDeclaration_exact {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope}
    (input : BinderCovers raw) (earlier : Prefix J Scope) :
    (readDeclaration sorts input earlier).map AlignedDeclaration.checked =
      Written.check sorts Assembly.classical raw earlier := by
  induction input with
  | result =>
    rw [readDeclaration, Written.check, Option.map_map]
    rfl
  | @product Scope I names fields body slots forest ih =>
    have sameFields := collect_routes slots (fun i => (fields i).check sorts names earlier) (fun _ x => x)
      (fun i => (fields i).check sorts names earlier) (fun _ => by simp)
    rw [readDeclaration, Written.check, ← sameFields]
    cases all : slots.collect (fun i => (fields i).check sorts names earlier) with
    | none => rfl
    | some chosen =>
      let profiles := fun i => (chosen i).profile
      let extendChecked (tail : Written.Checked sorts body (earlier.extend profiles)) :
          Written.Checked sorts (.product I names fields body) earlier :=
        ⟨.smallProduct I (fun i => (profiles i).1) (fun i => (profiles i).2)
          tail.telescope, .product tail.reader, .product (fun i => (chosen i).reads) tail.reads⟩
      let extendAligned (tail : AlignedDeclaration sorts body (earlier.extend profiles)) :
          AlignedDeclaration sorts (.product I names fields body) earlier :=
        ⟨extendChecked tail.checked, .product tail.alignment⟩
      change ((readDeclaration sorts forest (earlier.extend profiles)).bind
        (fun tail => some (extendAligned tail))).map AlignedDeclaration.checked =
        (Written.check sorts Assembly.classical body (earlier.extend profiles)).bind
          (fun tail => some (extendChecked tail))
      rw [← ih (earlier.extend profiles)]
      cases readDeclaration sorts forest (earlier.extend profiles) <;> rfl
  | @external Scope I names branches choices each ih =>
    have same := collect_routes choices (fun i => readDeclaration sorts (each i) earlier) (fun _ x => x.checked)
      (fun i => Written.check sorts Assembly.classical (branches i) earlier) (fun i => ih i earlier)
    rw [readDeclaration, Written.check, ← same]
    cases choices.collect (fun i => readDeclaration sorts (each i) earlier) <;> rfl

structure ReadHeader (sorts : Names SortLabel J.Obj) (table : Table SortLabel VarLabel Token Root Label) where
  checked : Table.Checked sorts table
  aligned : AlignedHeader checked

def readHeader (roots : Cover Root) (binders : ∀ root, BinderCovers (table.declare root)) :
    Option (ReadHeader sorts table) :=
  (roots.collect (fun root => readDeclaration sorts (binders root) (Prefix.empty J))).map fun found =>
    ⟨⟨fun root => (found root).checked⟩, ⟨fun root => (found root).alignment⟩⟩

theorem readHeader_exact (roots : Cover Root) (binders : ∀ root, BinderCovers (table.declare root)) :
    (readHeader sorts roots binders).map ReadHeader.checked = Table.check sorts table Assembly.classical := by
  have same := collect_routes roots (fun root => readDeclaration sorts (binders root) (Prefix.empty J))
    (fun _ x => x.checked) (fun root => Written.check sorts Assembly.classical (table.declare root) (Prefix.empty J))
    (fun root => readDeclaration_exact sorts (binders root) (Prefix.empty J))
  unfold readHeader Table.check
  rw [← same]
  cases roots.collect (fun root => readDeclaration sorts (binders root) (Prefix.empty J)) <;> rfl

end Headers

section WrittenCompiler

variable (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
  (sortEq : DecidableEq J.Obj) (arrows : ∀ i k, DecidableEq (J.Hom i k))
  (roots : Cover Root) (binders : ∀ root, BinderCovers (table.declare root))
  (layouts : ∀ head : Table.Checked sorts table, Layouts head body)

/-- Recover the actual runtime header and scope from the independently
    written source, using only the finite layout data. -/
def scopeWritten : Option ((head : Table.Checked sorts table) × AlignedHeader.CoveredRun head body sortEq) :=
  (readHeader sorts roots binders).bind fun accepted =>
    (accepted.aligned.scope sortEq (layouts accepted.checked)).map fun found => ⟨accepted.checked, found⟩

/-- Execute the original adaptive checker on finite written
    constructor and law tables, including failure before elaboration. -/
def compileWritten : Option (AdaptiveSequential.Compiled C sorts sortEq body) :=
  (readHeader sorts roots binders).bind fun accepted =>
    compile C arrows accepted.aligned (layouts accepted.checked)

theorem compileWritten_exact :
    compileWritten C sorts sortEq arrows roots binders layouts =
      AdaptiveSequential.check body C sorts sortEq := by
  unfold compileWritten
  have headed := readHeader_exact sorts roots binders
  cases checked : readHeader sorts roots binders with
  | none =>
    rw [checked] at headed
    change none = Table.check sorts table Assembly.classical at headed
    unfold AdaptiveSequential.check
    rw [← headed]
    rfl
  | some accepted =>
    exact compile_exact C arrows accepted.aligned (layouts accepted.checked)

end WrittenCompiler

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope
