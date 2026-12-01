import CubicalSignatureSparseWrittenDomains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody.SparseWrittenDomains.LawAppend

open LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction

universe m

section SameHeader

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {SortLabel Var Token Root RootLabel : Type m}
  {table : ProfileCompiler.Table SortLabel Var Token Root RootLabel}

/-- Preserve the two actual dependent address families inside their
    disjoint union. Both sets of laws see the same written domains. -/
def body (earlier extra : Body (J := J) table) : Body (J := J) table where
  arguments := earlier.arguments
  IndexLaw i d := earlier.IndexLaw i d ⊕ extra.IndexLaw i d
  index := Sum.elim earlier.index extra.index
  Identity := earlier.Identity ⊕ extra.Identity
  identity := Sum.elim earlier.identity extra.identity

theorem earlier_index (earlier extra : Body (J := J) table) {i d} (name : earlier.IndexLaw i d) :
    (body earlier extra).index (.inl name) = earlier.index name := rfl

theorem extra_index (earlier extra : Body (J := J) table) {i d} (name : extra.IndexLaw i d) :
    (body earlier extra).index (.inr name) = extra.index name := rfl

theorem earlier_cell (earlier extra : Body (J := J) table) (name : earlier.Identity) :
    (body earlier extra).identity (.inl name) = earlier.identity name := rfl

theorem extra_cell (earlier extra : Body (J := J) table) (name : extra.Identity) :
    (body earlier extra).identity (.inr name) = extra.identity name := rfl

variable {C : DiagramChain.{m,m,m,m} S J} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier extra : Body (J := J) table}

private noncomputable abbrev Solver : Assembly.{m} := Assembly.classical

section ReadBack

variable {original : Body (J := J) table} (checked : AdaptiveSequential.Compiled C sorts sortEq original)

private theorem indexType (i : J.Obj) (d : Nat) : checked.named.IndexLaw i d = original.IndexLaw i d := by
  obtain ⟨_, _, _, _, reading⟩ := original.lower_exact checked.headers sortEq Solver checked.read
  exact congrArg (fun source => source.IndexLaw i d) reading

private theorem cellType : checked.named.Identity = original.Identity := by
  obtain ⟨_, _, _, _, reading⟩ := original.lower_exact checked.headers sortEq Solver checked.read
  exact congrArg (fun source => source.Identity) reading

/-- Read the entire scoped equation at its original raw address. -/
def indexReading {i d} (name : original.IndexLaw i d) :
    Signature.Equation checked.headers.signature i d :=
  HeaderInclusion.indexObservation (checked.scope.indices ⟨i,d,cast (indexType checked i d).symm name⟩)

/-- Read the dimension, subject and both scoped endpoints at an
    original raw cell address. -/
def cellReading (name : original.Identity) : HeaderInclusion.CellBundle checked.headers.signature :=
  let actual := cast (cellType checked).symm name
  ⟨checked.named.dimension actual,
    HeaderInclusion.cellObservation (checked.scope.cells actual) (checked.guards.2.2.1 actual)⟩

end ReadBack

structure Agreement (first : AdaptiveSequential.Compiled C sorts sortEq earlier)
    (next : AdaptiveSequential.Compiled C sorts sortEq extra)
    (combined : AdaptiveSequential.Compiled C sorts sortEq (body earlier extra)) : Prop where
  headers : combined.headers = first.headers
  firstIndex : ∀ {i d} (name : earlier.IndexLaw i d),
    HEq (indexReading combined (.inl name)) (indexReading first name)
  nextIndex : ∀ {i d} (name : extra.IndexLaw i d),
    HEq (indexReading combined (.inr name)) (indexReading next name)
  firstCell : ∀ name : earlier.Identity, HEq (cellReading combined (.inl name)) (cellReading first name)
  nextCell : ∀ name : extra.Identity, HEq (cellReading combined (.inr name)) (cellReading next name)

/-- Checking a disjoint pair of law families is obtained from the
    individual ordinary certificates when their written domains agree.
    No hypothesis compares the law bodies or their signed endpoints. -/
theorem accepted (first : AdaptiveSequential.Compiled C sorts sortEq earlier)
    (next : AdaptiveSequential.Compiled C sorts sortEq extra)
    (shared : earlier.arguments = extra.arguments) :
    ∃ combined : AdaptiveSequential.Compiled C sorts sortEq (body earlier extra),
      AdaptiveSequential.check (body earlier extra) C sorts sortEq = some combined ∧ Agreement first next combined := by
  obtain ⟨firstHeaders, firstNamed, firstRead, firstScope, firstGuards⟩ := first
  obtain ⟨nextHeaders, nextNamed, nextRead, nextScope, nextGuards⟩ := next
  have sameHeaders : firstHeaders = nextHeaders := Option.some.inj
    ((ProfileCompiler.Table.check_replay sorts table Solver Assembly.classical_complete firstHeaders).symm.trans
      (ProfileCompiler.Table.check_replay sorts table Solver Assembly.classical_complete nextHeaders))
  subst nextHeaders
  obtain ⟨firstArgs, firstLaws, firstArgsRead, firstLawRead, firstShape⟩ :=
    earlier.lower_exact firstHeaders sortEq Solver firstRead
  obtain ⟨nextArgs, nextLaws, nextArgsRead, nextLawRead, nextShape⟩ :=
    extra.lower_exact firstHeaders sortEq Solver nextRead
  subst firstNamed
  subst nextNamed
  have sameArguments : firstArgs = nextArgs := by
    funext op
    exact Option.some.inj ((firstArgsRead op).symm.trans
      (by rw [shared]; exact nextArgsRead op))
  subst nextArgs
  have sameScopes : firstScope.arguments = nextScope.arguments := by
    funext op
    exact Option.some.inj
      ((DeclarativeRaw.Named.Telescope.check_replay sortEq Solver Assembly.classical_complete (firstScope.arguments op)).symm.trans
        (DeclarativeRaw.Named.Telescope.check_replay sortEq Solver Assembly.classical_complete (nextScope.arguments op)))
  let chosenLaws (address : (i : J.Obj) × (d : Nat) × (body earlier extra).IndexLaw i d) :
      DeclarativeRaw.Named.Equation Var firstHeaders.names address.1 address.2.1 :=
    match address with
    | ⟨i,d,.inl name⟩ => firstLaws ⟨i,d,name⟩
    | ⟨i,d,.inr name⟩ => nextLaws ⟨i,d,name⟩
  have selectedLaws (address : (i : J.Obj) × (d : Nat) × (body earlier extra).IndexLaw i d) :
      ((body earlier extra).index address.2.2).lower firstHeaders sortEq = some (chosenLaws address) := by
    rcases address with ⟨i,d,name⟩
    cases name with
    | inl name => exact firstLawRead ⟨i,d,name⟩
    | inr name => exact nextLawRead ⟨i,d,name⟩
  let combined : DeclarativeRaw.Named.Source Var firstHeaders.names :=
    { arguments := firstArgs
      IndexLaw := (body earlier extra).IndexLaw
      index := fun {i d} name => chosenLaws ⟨i,d,name⟩
      Identity := (body earlier extra).Identity
      dimension := fun name => ((body earlier extra).identity name).dimension
      identity := fun name => ((body earlier extra).identity name).lower firstHeaders }
  have lower : (body earlier extra).lower firstHeaders sortEq Solver = some combined :=
    (body earlier extra).lower_replay firstHeaders sortEq Solver Assembly.classical_complete
      firstArgs chosenLaws firstArgsRead selectedLaws
  let wholeScope : combined.Scoped :=
    { arguments := firstScope.arguments
      indices := fun
        | ⟨i,d,.inl name⟩ => firstScope.indices ⟨i,d,name⟩
        | ⟨i,d,.inr name⟩ => nextScope.indices ⟨i,d,name⟩
      cells := fun
        | .inl name => firstScope.cells name
        | .inr name => nextScope.cells name }
  have sameDomains : wholeScope.domains = nextScope.domains :=
    congrArg (fun dt => (⟨fun op => (dt op).context⟩ : Signature.Domains firstHeaders.signature)) sameScopes
  have checked : AdaptiveGuards.Scoped.Conditions wholeScope.directShape C := by
    refine ⟨firstGuards.1, ?_, ?_, ?_⟩
    · rintro ⟨i,d,name⟩
      cases name with
      | inl name => exact firstGuards.2.1 ⟨i,d,name⟩
      | inr name =>
        change (nextScope.indices ⟨i,d,name⟩).body.code.Licensed wholeScope.domains C
          (AdaptiveGuards.Writer (wholeScope.domains.context (nextScope.indices ⟨i,d,name⟩).op.val))
        rw [sameDomains]
        exact nextGuards.2.1 ⟨i,d,name⟩
    · intro name
      cases name with
      | inl name => exact firstGuards.2.2.1 name
      | inr name => exact nextGuards.2.2.1 name
    · rintro ⟨name, side⟩
      cases name with
      | inl name => exact firstGuards.2.2.2 (name,side)
      | inr name =>
        change ((nextScope.cells name).ends side).code.Licensed wholeScope.domains C
          (AdaptiveGuards.Writer (wholeScope.domains.context (nextScope.cells name).op.val))
        rw [sameDomains]
        exact nextGuards.2.2.2 (name,side)
  let result : AdaptiveSequential.Compiled C sorts sortEq (body earlier extra) :=
    ⟨firstHeaders, combined, lower, wholeScope, checked⟩
  refine ⟨result, AdaptiveSequential.check_replay _ result, ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro i d name
    rfl
  · intro i d name
    rfl
  · intro name
    rfl
  · intro name
    rfl

end SameHeader

section Sparse

variable {Label Var Token Root : Type m} {count : Nat}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Root]
  (header : Header Label Var Token Root count) (raw : NumericSortCompiler.Table Label)

private abbrev Written := TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Root)

omit [DecidableEq Label] in
private theorem elaborated_domains
    {first next : Written (Label := Label) (Var := Var) (Token := Token) (Root := Root)}
    (same : first.overrides = next.overrides) {before after : ModuleText header}
    (one : first.elaborate header = some before) (two : next.elaborate header = some after) :
    before.arguments = after.arguments := by
  rcases first with ⟨firstLines, firstIndices, firstRules, firstCells, firstPaths⟩
  rcases next with ⟨otherLines, nextIndices, nextRules, nextCells, nextPaths⟩
  change firstLines = otherLines at same
  subst otherLines
  obtain ⟨firstRows, firstFound, rfl⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨nextRows, nextFound, rfl⟩ := Option.map_eq_some_iff.mp two
  have rows := Option.some.inj (firstFound.symm.trans nextFound)
  cases rows
  rfl

private theorem resolved_domains (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
    {first next : ModuleText header} (same : first.arguments = next.arguments)
    {before after : Source (J := (raw.restore bounded).category laws) header}
    (one : first.resolve raw bounded laws = some before) (two : next.resolve raw bounded laws = some after) :
    before.arguments = after.arguments := by
  unfold ModuleText.resolve at one two
  obtain ⟨firstDomains, firstReads, one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨nextDomains, nextReads, two⟩ := Option.bind_eq_some_iff.mp two
  have reads : firstDomains = nextDomains := Option.some.inj (firstReads.symm.trans (by
    change ConstructorOperands.Finite.tables _ (fun i =>
      readDomain raw header bounded laws (operationSpine header ((operationLayout header).slot i))
        (first.arguments ((operationLayout header).slot i))) = _
    rw [same]
    exact nextReads))
  subst nextDomains
  obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
  cases Option.some.inj one
  cases Option.some.inj two
  rfl

/-- A common written sparse domain section yields literal equality of
    the ordinary raw domains, independently of the accompanying
    indexed and cell laws. -/
theorem same_sparse_domains (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
    {first next : Written (Label := Label) (Var := Var) (Token := Token) (Root := Root)}
    (same : first.overrides = next.overrides)
    {before after : Source (J := (raw.restore bounded).category laws) header}
    (one : first.resolve header raw bounded laws = some before)
    (two : next.resolve header raw bounded laws = some after) :
    before.lower.body.arguments = after.lower.body.arguments := by
  unfold TextModule.resolve at one two
  obtain ⟨oldText, oldRead, firstRead⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨newText, newRead, nextRead⟩ := Option.bind_eq_some_iff.mp two
  have sameWritten := elaborated_domains header same oldRead newRead
  have sameResolved := resolved_domains header raw bounded laws sameWritten firstRead nextRead
  change (fun op => (before.arguments op).lower) = (fun op => (after.arguments op).lower)
  rw [sameResolved]

variable {S : DirectedStages.{m}}
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  {first next : Written (Label := Label) (Var := Var) (Token := Token) (Root := Root)}

/-- Independently accepted numeric written modules with a shared
    header and sparse domains admit the actual ordinary law append.
    Their original indexed and cell addresses are the two injections. -/
theorem accepted_sparse (same : first.overrides = next.overrides)
    (old : raw.Resolved (first.resolve header raw) chain)
    (fresh : raw.Resolved (next.resolve header raw) chain) :
    ∃ compiled : AdaptiveSequential.Compiled (chain old.bounded old.law)
        (raw.restore old.bounded).sortReader (raw.restore old.bounded).sortEquality
        (body old.source.lower.body fresh.source.lower.body),
      AdaptiveSequential.check (body old.source.lower.body fresh.source.lower.body)
        (chain old.bounded old.law) (raw.restore old.bounded).sortReader
        (raw.restore old.bounded).sortEquality = some compiled ∧
        Agreement old.compiled fresh.compiled compiled :=
  accepted old.compiled fresh.compiled
    (same_sparse_domains header raw old.bounded old.law same old.parsed fresh.parsed)

end Sparse

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.NumericWrittenBody.SparseWrittenDomains.LawAppend
