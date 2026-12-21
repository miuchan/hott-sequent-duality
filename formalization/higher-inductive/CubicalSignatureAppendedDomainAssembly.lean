import CubicalSignatureInferredDomainAssembly

namespace NatCubical.Glue.Sections.SignatureAppendedDomainAssembly

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureGeneratedComputations
open SignatureInferredParameters (Classifies Labels PrefixState Trace emittedFit)
open SignatureInferredDomainGuards (Plan Reifies)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {sorts : Names SortLabel J.Obj} {table : Table SortLabel VarLabel Token Root RootLabel}

/-- The symbolic domain plan is tied to the actual inferred parameter
    trace. The table is the scope in which its raw expressions will live. -/
structure DomainPlan (table : Table SortLabel VarLabel Token Root RootLabel) (Γ : Context.{u})
    (parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)) where
  labels : Labels VarLabel
  classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ
  retain : Nat → Synthesized Γ → Bool
  locals : List (Value Γ)
  indices : List Nat
  trace : Trace labels sorts classification retain locals PrefixState.empty indices
  exactParameters : trace.parameters = parameters
  reifies : Reifies (J := J) table Γ
  plan : Plan reifies trace

namespace DomainPlan

variable {Γ : Context.{u}} {parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)}
  (source : DomainPlan table Γ parameters)

/-- Build a raw domain against the actual layout of this result spelling.
    The argument profile is fixed by the original parameter trace. -/
def emit (label : SortLabel) (degree : Nat) : Independent.Domains (J := J) table
    ((parameters.emit (Token := Token) label degree).layout .empty (parameters.rawChoice label degree)) := by
  rcases source with ⟨_, _, _, _, _, _, same, _, plan⟩
  subst parameters
  exact plan.emit label degree .empty .empty

noncomputable def named (header : Table.Checked sorts table) :
    DeclarativeRaw.Named.Telescope VarLabel header.names parameters.inputs := by
  rcases source with ⟨_, _, _, _, _, _, same, _, plan⟩
  subst parameters
  exact plan.named header .empty

theorem lowered (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj) (label : SortLabel) (degree : Nat) :
    (source.emit label degree).lower header sortEq Assembly.classical (emittedFit sorts parameters label degree .empty) =
      some (source.named header) := by
  rcases source with ⟨_, _, _, _, _, _, same, _, plan⟩
  subst parameters
  exact plan.emit_lower header sortEq label degree

end DomainPlan

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  {Index : Type m} (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

abbrev NewTable := Allocated.table (Token := Token) sites
abbrev JoinedTable := Table.append earlier.table (NewTable (Token := Token) sites)
abbrev NewHeaders := Allocated.checked (Token := Token) sites
abbrev JoinedHeader := Allocated.appendedHeader sites earlier.compiled.headers

set_option hygiene false in
local notation "NewRaw" => NewTable (Token := Token) sites
set_option hygiene false in
local notation "After" => NewHeaders (Token := Token) sites
set_option hygiene false in
local notation "Joined" => JoinedHeader earlier sites
set_option hygiene false in
local notation "WholeTable" => JoinedTable earlier sites

abbrev Plans := ∀ position : Index, DomainPlan (sorts := sorts) (JoinedTable earlier sites)
  (sites position).context (sites position).parameters

variable (plans : Plans earlier sites)

private theorem raw_complete (raw : (NewRaw).RawOperation) : Allocated.rawOp (Token := Token) sites raw.1 = raw := by
  have typed := Allocated.op_complete sites ((After).typedOperation raw)
  have through := congrArg (After).rawOperation typed
  change (After).rawOperation (Allocated.op sites raw.1) = (After).rawOperation ((After).typedOperation raw) at through
  exact (Allocated.original_address sites raw.1).symm.trans (through.trans ((After).raw_typed_inverse raw))

/-- The new raw argument declarations can mention old and new names in
    the joined table. Each declaration comes from its allocated source. -/
def rawDomains (raw : (NewRaw).RawOperation) : Independent.Domains (J := J) WholeTable ((NewRaw).rawLayout raw) :=
  let layout := congrArg (Table.rawLayout NewRaw) (raw_complete (Token := Token) sites raw)
  layout ▸ (plans raw.1).emit (sites raw.1).resultToken (sites raw.1).degree

theorem raw_at (position : Index) :
    rawDomains earlier sites plans (Allocated.rawOp sites position) =
      (plans position).emit (sites position).resultToken (sites position).degree := rfl

/-- Only the genuinely new index laws and cells remain to be supplied.
    Their original operation names may refer to either namespace. -/
structure Clauses where
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Independent.Equation WholeTable i d
  Identity : Type m
  identity : Identity → Independent.Cell (J := J) WholeTable

variable (clauses : Clauses earlier sites)

def additions : Independent.Additions (J := J) earlier.table NewRaw :=
  ⟨rawDomains earlier sites plans, clauses.IndexLaw, clauses.index, clauses.Identity, clauses.identity⟩

def request : AdaptiveSequential.Request earlier :=
  Allocated.request sites earlier (additions earlier sites plans clauses)

private theorem described (op : (After).signature.Operation) :
    (Joined).signature.head (newTyped earlier.compiled.headers (After) op) =
      ⟨(sites op.1).parameters.inputs, (sites op.1).resultSort, (sites op.1).degree⟩ := by
  have origin := Allocated.op_complete sites op
  exact (congrArg (fun value => (Joined).signature.head (newTyped earlier.compiled.headers (After) value)) origin).symm.trans
    (Allocated.appended_head_exact sites earlier.compiled.headers op.1)

/-- The joined scope is used even for arguments of a single fresh
    operation, so a dependency on a retained old constructor is visible. -/
noncomputable def namedDomain (op : (After).signature.Operation) :
    DeclarativeRaw.Named.Telescope VarLabel (Joined).names ((Joined).signature.head (newTyped earlier.compiled.headers (After) op)).inputs :=
  (congrArg Head.inputs (described earlier sites op)).symm ▸ (plans op.1).named (Joined)

private theorem raw_address (op : (After).signature.Operation) :
    (Joined).rawOperation (newTyped earlier.compiled.headers (After) op) =
      Table.newRaw earlier.table (NewRaw) (Allocated.rawOp sites op.1) := by
  have selected := Allocated.op_complete sites op
  exact (congrArg (fun value => (Joined).rawOperation (newTyped earlier.compiled.headers (After) value)) selected).symm.trans
    (Allocated.appended_address sites earlier.compiled.headers op.1)

private theorem copied_raw (op : (After).signature.Operation) :
    newDomain earlier.compiled.headers (After) (additions earlier sites plans clauses) op =
      (congrArg (Table.rawLayout (WholeTable)) (raw_address earlier sites op)).symm ▸
        (plans op.1).emit (sites op.1).resultToken (sites op.1).degree := by
  rw [← newDomain_eq earlier.compiled.headers (After) (additions earlier sites plans clauses) earlier.body op]
  let canonical := Table.newRaw earlier.table (NewRaw) (Allocated.rawOp sites op.1)
  have exactAt (raw : (WholeTable).RawOperation) (address : raw = canonical) :
      (request earlier sites plans clauses).written.arguments raw =
        (congrArg (Table.rawLayout (WholeTable)) address).symm ▸
          (plans op.1).emit (sites op.1).resultToken (sites op.1).degree := by
    subst raw
    exact raw_at earlier sites plans op.1
  exact exactAt _ (raw_address earlier sites op)

private theorem lower_transport {layout nextLayout : Layout.{m}} {arity nextArity : Arity J}
    (layoutEq : layout = nextLayout) (arityEq : arity = nextArity)
    (fit : Layout.Fits J layout arity) (nextFit : Layout.Fits J nextLayout nextArity)
    (raw : Independent.Domains (J := J) WholeTable layout) (named : DeclarativeRaw.Named.Telescope VarLabel (Joined).names arity)
    (reading : raw.lower (Joined) sortEq Assembly.classical fit = some named) :
    Independent.Domains.lower (Joined) sortEq Assembly.classical nextFit (layoutEq ▸ raw) = some (arityEq ▸ named) := by
  subst nextLayout
  subst nextArity
  obtain rfl : nextFit = fit := Subsingleton.elim _ _
  exact reading

/-- The raw domains supplied to the actual append reader lower to the
    inferred argument telescope in the joined table's scope. -/
theorem domain_lower (op : (After).signature.Operation) :
    Independent.Domains.lower (Joined) sortEq Assembly.classical
      ((Joined).inputFit (newTyped earlier.compiled.headers (After) op))
      (newDomain earlier.compiled.headers (After) (additions earlier sites plans clauses) op) =
        some (namedDomain earlier sites plans op) := by
  rw [copied_raw earlier sites plans clauses op]
  exact lower_transport earlier sites (congrArg (Table.rawLayout (WholeTable)) (raw_address earlier sites op)).symm
    (congrArg Head.inputs (described earlier sites op)).symm _ ((Joined).inputFit (newTyped earlier.compiled.headers (After) op))
    _ _ ((plans op.1).lowered (Joined) sortEq (sites op.1).resultToken (sites op.1).degree)

private def retagCheck {first next : Arity J} (same : first = next)
    {named : DeclarativeRaw.Named.Telescope VarLabel (Joined).names first} (checked : named.Checked) :
    DeclarativeRaw.Named.Telescope.Checked (same ▸ named) := by
  subst next
  exact checked

/-- Run the original named scope checker on every fresh plan over the
    combined header, with no scoped target supplied in advance. -/
noncomputable def checkPlans : Option (∀ position, ((plans position).named (Joined)).Checked) :=
  DeclarativeRaw.Named.Assembly.collect Assembly.classical
    (fun position => ((plans position).named (Joined)).check sortEq Assembly.classical)

variable (planRead : ∀ position, ((plans position).named (Joined)).Checked)

theorem checkPlans_replay : checkPlans earlier sites plans = some planRead :=
  DeclarativeRaw.Named.Assembly.collect_of_exact Assembly.classical Assembly.classical_complete planRead
    (fun position => DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete (planRead position))

noncomputable def checkedDomain (op : (After).signature.Operation) : (namedDomain earlier sites plans op).Checked :=
  retagCheck earlier sites (congrArg Head.inputs (described earlier sites op)).symm (planRead op.1)

noncomputable def domainResult (op : (After).signature.Operation) :
    NewRead.DomainResult earlier.compiled.headers (After) (additions earlier sites plans clauses) sortEq Assembly.classical op :=
  ⟨namedDomain earlier sites plans op, domain_lower earlier sites plans clauses op, checkedDomain earlier sites plans planRead op⟩

theorem readDomain_exact (op : (After).signature.Operation) :
    NewRead.readDomain earlier.compiled.headers (After) (additions earlier sites plans clauses) sortEq Assembly.classical op =
      some (domainResult earlier sites plans clauses planRead op) := by
  let accepted := domainResult earlier sites plans clauses planRead op
  unfold NewRead.readDomain
  rw [Option.attach_eq_some _ ⟨accepted.named, accepted.lowered⟩]
  change (accepted.named.check sortEq Assembly.classical).map _ = _
  rw [DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete accepted.checked]
  rfl

/-- Fresh laws contribute only their own readings in the actual joined
    scope. The generated domains supply the other half of NewRead. -/
structure ClauseReadings where
  equation : ∀ entry : (i : J.Obj) × (d : Nat) × clauses.IndexLaw i d,
    NewRead.EquationResult earlier.compiled.headers (After) (additions earlier sites plans clauses) sortEq entry
  cell : ∀ name : clauses.Identity, ((clauses.identity name).lower (Joined)).Checked

variable (lawRead : ClauseReadings earlier sites plans clauses)

noncomputable def newRead :
    NewRead earlier.compiled.headers (After) (additions earlier sites plans clauses) sortEq Assembly.classical where
  domain := namedDomain earlier sites plans
  domainLower := domain_lower earlier sites plans clauses
  domainScope := checkedDomain earlier sites plans planRead
  equation entry := (lawRead.equation entry).named
  equationLower entry := (lawRead.equation entry).lowered
  equationScope entry := (lawRead.equation entry).checked
  cellScope := lawRead.cell

theorem read_replays :
    NewRead.check earlier.compiled.headers (After) (additions earlier sites plans clauses) sortEq Assembly.classical =
      some (newRead earlier sites plans clauses planRead lawRead) :=
  NewRead.replay _ _ _ _ _ Assembly.classical_complete _

private theorem same_context {arity : Arity J} {first next : DeclarativeRaw.Named.Telescope VarLabel (Joined).names arity}
    (same : first = next) (firstRead : first.Checked) (nextRead : next.Checked) : firstRead.context = nextRead.context := by
  subst next
  have initial := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete firstRead
  have final := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete nextRead
  exact congrArg DeclarativeRaw.Named.Telescope.Checked.context (Option.some.inj (initial.symm.trans final))

/-- The enlarged scope computes the same domain as the separate fresh
    reader. This identifies precisely the context used by adaptive guards. -/
theorem new_context (op : (After).signature.Operation) :
    let actual := AdaptiveSequential.scopedAppend earlier (After) (additions earlier sites plans clauses)
      (newRead earlier sites plans clauses planRead lawRead)
    actual.scope.domains.context (newTyped earlier.compiled.headers (After) op) =
      (checkedDomain earlier sites plans planRead op).context := by
  let actual := AdaptiveSequential.scopedAppend earlier (After) (additions earlier sites plans clauses)
    (newRead earlier sites plans clauses planRead lawRead)
  let atOp := newTyped earlier.compiled.headers (After) op
  obtain ⟨arguments, _, readings, _, source⟩ := (request earlier sites plans clauses).written.lower_exact
    (Joined) sortEq Assembly.classical actual.lowered
  have found : Independent.Domains.lower (Joined) sortEq Assembly.classical ((Joined).inputFit atOp)
      ((request earlier sites plans clauses).written.arguments ((Joined).rawOperation atOp)) =
        some (actual.named.arguments atOp) := by
    rw [source]
    exact readings atOp
  have observed := (congrArg (Independent.Domains.lower (Joined) sortEq Assembly.classical ((Joined).inputFit atOp))
    (newDomain_eq earlier.compiled.headers (After) (additions earlier sites plans clauses) earlier.body op)).symm.trans found
  exact same_context earlier sites (Option.some.inj (observed.symm.trans (domain_lower earlier sites plans clauses op)))
    (actual.scope.arguments atOp) (checkedDomain earlier sites plans planRead op)

section Companions

variable (originalPlans : ∀ position : Index,
  DomainPlan (sorts := sorts) (JoinedTable earlier (withCompanions sites))
    (sites position).context (sites position).parameters)

/-- Both rank variants use the same inferred plan over the joined table. -/
def companionPlans : Plans earlier (withCompanions sites)
  | .inl position => originalPlans position
  | .inr position => originalPlans position.val

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "FullyJoined" => JoinedHeader earlier Expanded

variable (position : {position : Index // (sites position).source.IsBeta})

set_option hygiene false in
local notation "BetaOp" => Allocated.op (Token := Token) Expanded (.inl position.val)
set_option hygiene false in
local notation "CompanionOp" => Allocated.op (Token := Token) Expanded (.inr position)
set_option hygiene false in
local notation "AtJoined" => newTyped earlier.compiled.headers (NewHeaders (Token := Token) Expanded)

theorem companion_inputs :
    ((FullyJoined).signature.head (AtJoined CompanionOp)).inputs = ((FullyJoined).signature.head (AtJoined BetaOp)).inputs :=
  (congrArg Head.inputs (described earlier Expanded CompanionOp)).trans
    (congrArg Head.inputs (described earlier Expanded BetaOp)).symm

private theorem same_named_transport {first next origin : Arity J}
    (before : origin = first) (after : origin = next) (through : first = next)
    (source : DeclarativeRaw.Named.Telescope VarLabel (FullyJoined).names origin) :
    (through ▸ (before ▸ source : DeclarativeRaw.Named.Telescope VarLabel (FullyJoined).names first)) = (after ▸ source) := by
  subst first
  subst next
  rfl

theorem companion_named :
    (companion_inputs earlier sites position ▸
      namedDomain earlier Expanded (companionPlans earlier sites originalPlans) CompanionOp) =
    namedDomain earlier Expanded (companionPlans earlier sites originalPlans) BetaOp :=
  same_named_transport earlier sites _ _ _ ((originalPlans position.val).named (FullyJoined))

private theorem checked_transport {first next : Arity J}
    (agree : first = next)
    {source : DeclarativeRaw.Named.Telescope VarLabel (FullyJoined).names first}
    {target : DeclarativeRaw.Named.Telescope VarLabel (FullyJoined).names next}
    (names : (agree ▸ source) = target) (sourceRead : source.Checked) (targetRead : target.Checked) :
    (agree ▸ sourceRead.context) = targetRead.context := by
  subst next
  exact same_context earlier Expanded names sourceRead targetRead

variable (expandedRead : ∀ tag, (((companionPlans earlier sites originalPlans) tag).named (FullyJoined)).Checked)

theorem companion_context :
    (companion_inputs earlier sites position ▸
      (checkedDomain earlier Expanded (companionPlans earlier sites originalPlans) expandedRead CompanionOp).context) =
    (checkedDomain earlier Expanded (companionPlans earlier sites originalPlans) expandedRead BetaOp).context :=
  checked_transport earlier sites (companion_inputs earlier sites position)
    (companion_named earlier sites originalPlans position)
    (checkedDomain earlier Expanded (companionPlans earlier sites originalPlans) expandedRead CompanionOp)
    (checkedDomain earlier Expanded (companionPlans earlier sites originalPlans) expandedRead BetaOp)

variable (expandedClauses : Clauses earlier Expanded)
  (expandedLaws : ClauseReadings earlier Expanded (companionPlans earlier sites originalPlans) expandedClauses)

/-- The copied dependent domain equality holds in the actual scope of
    the append compiler, including all retained old clauses. -/
theorem companion_scoped_context :
    let fresh := companionPlans earlier sites originalPlans
    let additions := additions earlier Expanded fresh expandedClauses
    let read := newRead earlier Expanded fresh expandedClauses expandedRead expandedLaws
    let actual := AdaptiveSequential.scopedAppend earlier (NewHeaders (Token := Token) Expanded) additions read
    (companion_inputs earlier sites position ▸ actual.scope.domains.context (AtJoined CompanionOp)) =
      actual.scope.domains.context (AtJoined BetaOp) := by
  dsimp only
  rw [new_context earlier Expanded (companionPlans earlier sites originalPlans) expandedClauses expandedRead expandedLaws CompanionOp,
    new_context earlier Expanded (companionPlans earlier sites originalPlans) expandedClauses expandedRead expandedLaws BetaOp]
  exact companion_context earlier sites originalPlans position expandedRead

end Companions

end NatCubical.Glue.Sections.SignatureAppendedDomainAssembly
