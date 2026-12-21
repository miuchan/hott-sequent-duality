import CubicalSignatureInferredDomainAssembly

namespace NatCubical.Glue.Sections.SignatureAppendedComputationGuards

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (callArguments call_argument)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration
open BoundSides (CubeSub)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

set_option hygiene false in
local notation "FreshTable" => Allocated.table (Token := Token) sites
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) sites
set_option hygiene false in
local notation "TableOf" => Table.append earlier.table (FreshTable)
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader sites earlier.compiled.headers

private def taggedRaw (position : Index) :
    (TableOf).RawReference (Table.newName (OldLabel := earlier.Label) (Allocated.name (Token := Token) position)) :=
  let original := Allocated.rawReference (Token := Token) sites position
  ⟨Table.newRaw earlier.table (FreshTable) original.val,
    (Table.lookup_new_raw earlier.table (FreshTable) (Allocated.name position)).trans
      (congrArg (fun lookup => lookup.map (Table.newRaw earlier.table (FreshTable))) original.property)⟩

variable (pair : Pairing sites) (naming : NamesAtBeta (Token := Token) sites pair)

set_option hygiene false in
local notation "Beta" => Allocated.appendedOp sites earlier.compiled.headers pair.beta
set_option hygiene false in
local notation "Lower" => Allocated.appendedOp sites earlier.compiled.headers pair.companion
set_option hygiene false in
local notation "BetaName" => Table.newName (OldLabel := earlier.Label) (Allocated.name (Token := Token) pair.beta)

private theorem raw_same {name : Table.HeadName (RootLabel := earlier.Label ⊕ Index) (Token := Token)}
    (first next : (TableOf).RawReference name) : first = next :=
  Subtype.ext (Option.some.inj (first.property.symm.trans next.property))

private def retypeNames {A B : Type m} (same : A = B) (base : Names VarLabel A)
    (spelling : ∀ slot, {name : VarLabel // base.denotes name slot}) :
    (names : Names VarLabel B) × (∀ slot, {name : VarLabel // names.denotes name slot}) := by
  subst B
  exact ⟨base, spelling⟩

private def namesAt (actual : (TableOf).RawReference (BetaName)) :
    (names : Names VarLabel ((TableOf).rawLayout actual.val).Slot) × (∀ slot, {name : VarLabel // names.denotes name slot}) :=
  retypeNames (congrArg (fun (ref : (TableOf).RawReference (BetaName)) =>
    ((TableOf).rawLayout ref.val).Slot) (raw_same earlier sites (taggedRaw earlier sites pair.beta) actual))
    naming.names naming.token

private def namesFor (actual : (TableOf).RawReference (BetaName)) : Names VarLabel ((TableOf).rawLayout actual.val).Slot :=
  (namesAt earlier sites pair naming actual).1

def betaReference : (Joined).names.Reference (BetaName) :=
  Allocated.appended_reference sites earlier.compiled.headers pair.beta

noncomputable def variables : Names VarLabel ((Joined).signature.head (Beta)).inputs.scope.Variable :=
  ((Joined).inputFit (Beta)).bindings (namesFor earlier sites pair naming
    ((Joined).rawReference (betaReference earlier sites pair)))

noncomputable def variableNamed (slot : ((Joined).signature.head (Beta)).inputs.scope.Variable) :
    {name : VarLabel // (variables earlier sites pair naming).denotes name slot} :=
  (namesAt earlier sites pair naming ((Joined).rawReference (betaReference earlier sites pair))).2
    (((Joined).inputFit (Beta)).decode slot)

private theorem inputEq :
    ((Joined).signature.head (Lower)).inputs = ((Joined).signature.head (Beta)).inputs :=
  pair.inputEq (Token := Token)

private def forwardArgument {headers : Table.Checked sorts (TableOf)} {first next : Arity J}
    (same : first = next) (variables : Names VarLabel next.scope.Variable)
    (name : ∀ slot, {token : VarLabel // variables.denotes token slot}) (slot : first.scope.Variable) :
    Symbolic headers variables (first.scope.sort slot) (first.scope.cube slot) := by
  subst next
  exact Symbolic.ofVariable (name slot).val slot (name slot).property

private def forwardCode {first next : Arity J} (same : first = next) (slot : first.scope.Variable) :
    Signature.Code (Joined).signature next.scope (first.scope.sort slot) (first.scope.cube slot) := by
  subst next
  exact .var slot

private theorem argument_exact {first next : Arity J} (same : first = next)
    (variables : Names VarLabel next.scope.Variable)
    (name : ∀ slot, {token : VarLabel // variables.denotes token slot}) (slot : first.scope.Variable) :
    (forwardArgument earlier sites (headers := Joined) same variables name slot).code = forwardCode earlier sites same slot := by
  subst next
  rfl

/-- The lower face calls the actual tagged companion with the caller's
entire original input tuple. The raw call and the typed code agree. -/
noncomputable def lower :
    Symbolic (Joined) (variables earlier sites pair naming)
      ((Joined).signature.head (Lower)).sort ((Joined).signature.head (Lower)).cube :=
  let ref := Allocated.appended_reference sites earlier.compiled.headers pair.companion
  let args := forwardArgument earlier sites (headers := Joined) (inputEq (Token := Token) earlier sites pair)
    (variables earlier sites pair naming) (variableNamed earlier sites pair naming)
  { term := .call _ (callArguments (Joined) ref (fun slot => (args slot).term))
    code := .apply (Lower) fun slot => (args slot).code
    read := .call ref fun slot => by
      change DeclarativeRaw.Named.Reads (variables earlier sites pair naming)
        ((callArguments (Joined) ref (fun slot => (args slot).term) _ _).lower (Joined)) (args slot).code
      rw [call_argument]
      exact (args slot).read }

theorem lower_code :
    (lower earlier sites pair naming).code =
      .apply (Lower) (forwardCode earlier sites (inputEq (Token := Token) earlier sites pair)) := by
  apply congrArg (Signature.Code.apply (Lower))
  funext slot
  exact argument_exact earlier sites _ _ _ slot

variable (upper : Symbolic (Joined) (variables earlier sites pair naming) pair.sort pair.degree)

/-- The upper body is checked in the joined namespace, where its
method may call a constructor of the previous signature. -/
noncomputable def signedCell : Independent.Cell (J := J) (TableOf) where
  subject := BetaName
  dimension := pair.degree
  names := namesFor earlier sites pair naming
  endpoint _ side := if side then upper.term else (lower earlier sites pair naming).term

noncomputable def checkedCell : ((signedCell earlier sites pair naming upper).lower (Joined)).Checked := by
  let betaSort := congrArg Head.sort (Allocated.appended_head_exact (Token := Token) sites earlier.compiled.headers pair.beta)
  refine ⟨betaReference earlier sites pair, ?_⟩
  intro side
  cases side with
  | false =>
    exact (show DeclarativeRaw.Named.Checked (variables earlier sites pair naming)
        ((lower earlier sites pair naming).term.lower (Joined)) ((Joined).signature.head (Lower)).sort
        ((Joined).signature.head (Lower)).cube from
        ⟨(lower earlier sites pair naming).code, (lower earlier sites pair naming).read⟩).cast
      (pair.outputSort.trans betaSort.symm) pair.outputCube
  | true =>
    exact (show DeclarativeRaw.Named.Checked (variables earlier sites pair naming) (upper.term.lower (Joined)) pair.sort pair.degree
      from ⟨upper.code, upper.read⟩).cast betaSort.symm rfl

section Family

variable {Family : Type m} (pairs : Family → Pairing sites)
  (spellings : ∀ position, NamesAtBeta (Token := Token) sites (pairs position))
  (methods : ∀ position, Symbolic (Joined) (variables earlier sites (pairs position) (spellings position))
    (pairs position).sort (pairs position).degree)
  (domains : ∀ op : (FreshTable).RawOperation, Independent.Domains (J := J) (TableOf) ((FreshTable).rawLayout op))

/-- Only the fresh sites introduce new domains and cells. The actual
append retains the original table and includes it in every new scope. -/
noncomputable def additions : Additions (J := J) earlier.table (FreshTable) where
  arguments := domains
  IndexLaw _ _ := PEmpty
  index name := nomatch name
  Identity := Family
  identity position := signedCell earlier sites (pairs position) (spellings position) (methods position)

noncomputable def request : AdaptiveSequential.Request earlier :=
  Allocated.request sites earlier (additions earlier sites pairs spellings methods domains)

set_option hygiene false in
local notation "Added" => additions earlier sites pairs spellings methods domains

variable (domainRead : ∀ op : (Fresh).signature.Operation,
  NewRead.DomainResult earlier.compiled.headers (Fresh) (Added) sortEq Assembly.classical op)

/-- The actual fresh named reader uses the supplied argument readings
and the generated scoped derivations of both endpoints. -/
noncomputable def read : NewRead earlier.compiled.headers (Fresh) (Added) sortEq Assembly.classical where
  domain op := (domainRead op).named
  domainLower op := (domainRead op).lowered
  domainScope op := (domainRead op).checked
  equation name := nomatch name.2.2
  equationLower name := nomatch name.2.2
  equationScope name := nomatch name.2.2
  cellScope position := checkedCell earlier sites (pairs position) (spellings position) (methods position)

theorem read_replay :
    NewRead.check earlier.compiled.headers (Fresh) (Added) sortEq Assembly.classical =
      some (read earlier sites pairs spellings methods domains domainRead) :=
  NewRead.replay _ _ _ _ _ Assembly.classical_complete _

set_option hygiene false in
local notation "Read" => read earlier sites pairs spellings methods domains domainRead
set_option hygiene false in
local notation "Whole" => AdaptiveSequential.scopedAppend earlier (Fresh) (Added) (Read)

private theorem same_named_context {arity : Arity J}
    {before after : DeclarativeRaw.Named.Telescope VarLabel (Joined).names arity}
    (sortEq : DecidableEq J.Obj) (same : before = after) (first : before.Checked) (next : after.Checked) :
    first.context = next.context := by
  subst after
  exact congrArg DeclarativeRaw.Named.Telescope.Checked.context
    (Option.some.inj ((DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete first).symm.trans
      (DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete next)))

/-- The actual widened context of a fresh operation is the checked
argument telescope supplied by its independent domain reader. -/
theorem fresh_context (op : (Fresh).signature.Operation) :
    (Whole).scope.domains.context (newTyped earlier.compiled.headers (Fresh) op) = (domainRead op).checked.context := by
  let address := newTyped earlier.compiled.headers (Fresh) op
  let body := (request earlier sites pairs spellings methods domains).written
  obtain ⟨_, _, arguments, _, source⟩ := body.lower_exact (Joined) sortEq Assembly.classical (Whole).lowered
  have entered :
      Independent.Domains.lower (Joined) sortEq Assembly.classical ((Joined).inputFit address)
        (body.arguments ((Joined).rawOperation address)) = some ((Whole).named.arguments address) := by
    rw [source]
    exact arguments address
  have joinRead := (congrArg (Independent.Domains.lower (Joined) sortEq Assembly.classical
    ((Joined).inputFit address)) (newDomain_eq earlier.compiled.headers (Fresh) (Added) earlier.body op)).symm.trans entered
  exact same_named_context earlier sites sortEq (Option.some.inj (joinRead.symm.trans (domainRead op).lowered))
    ((Whole).scope.arguments address) (domainRead op).checked

private theorem cell_addresses :
    (Whole).named.Identity = (earlier.body.Identity ⊕ Family) := by
  let body := (request earlier sites pairs spellings methods domains).written
  obtain ⟨_, _, _, _, source⟩ := body.lower_exact (Joined) sortEq Assembly.classical (Whole).lowered
  exact congrArg (fun named => named.Identity) source

/-- A new cell has the canonical right-tag address in the actual
named package returned by scope assembly. -/
noncomputable def freshName (position : Family) : (Whole).named.Identity :=
  cast (cell_addresses earlier sites pairs spellings methods domains domainRead).symm (Sum.inr position)

theorem fresh_named_cell (position : Family) :
    let name := freshName earlier sites pairs spellings methods domains domainRead position
    (⟨(Whole).named.dimension name, (Whole).named.identity name⟩ :
      (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d) =
      ⟨(pairs position).degree,
        (signedCell earlier sites (pairs position) (spellings position) (methods position)).lower (Joined)⟩ := by
  let body := (request earlier sites pairs spellings methods domains).written
  obtain ⟨_, _, _, _, source⟩ := body.lower_exact (Joined) sortEq Assembly.classical (Whole).lowered
  have atName : ∀ {first next : DeclarativeRaw.Named.Source VarLabel (Joined).names}
      (same : first = next) (tag : next.Identity),
      (⟨first.dimension ((congrArg (fun src => src.Identity) same).symm ▸ tag),
        first.identity ((congrArg (fun src => src.Identity) same).symm ▸ tag)⟩ :
        (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d) =
        ⟨next.dimension tag, next.identity tag⟩ := by
    rintro first _ rfl tag
    rfl
  exact atName source (.inr position)

private theorem same_cell_checked {before after : (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d}
    (same : before = after) (first : before.2.Checked) (next : after.2.Checked) :
    HEq first next := by
  subst after
  exact heq_of_eq (Option.some.inj ((before.2.check_replay sortEq Assembly.classical Assembly.classical_complete first).symm.trans
    (before.2.check_replay sortEq Assembly.classical Assembly.classical_complete next)))

theorem fresh_cell_exact (position : Family) :
    HEq ((Whole).scope.cells (freshName earlier sites pairs spellings methods domains domainRead position))
      (checkedCell earlier sites (pairs position) (spellings position) (methods position)) :=
  same_cell_checked earlier sites (fresh_named_cell earlier sites pairs spellings methods domains domainRead position)
    ((Whole).scope.cells _) _

theorem fresh_dimension (position : Family) :
    (Whole).scope.direct.dimension (freshName earlier sites pairs spellings methods domains domainRead position) =
      (pairs position).degree :=
  congrArg Sigma.fst (fresh_named_cell earlier sites pairs spellings methods domains domainRead position)

theorem fresh_subject (position : Family) :
    (Whole).scope.direct.cell (freshName earlier sites pairs spellings methods domains domainRead position) =
      Allocated.appendedOp sites earlier.compiled.headers (pairs position).beta := by
  have readSubject :
      ∀ {first next : (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d},
        first = next → ∀ (a : first.2.Checked) (b : next.2.Checked), HEq a b → a.op.val = b.op.val := by
    rintro _ _ rfl a b same
    exact congrArg (fun (checked : _ ) => checked.op.val) (eq_of_heq same)
  exact readSubject (fresh_named_cell earlier sites pairs spellings methods domains domainRead position)
    ((Whole).scope.cells _) _ (fresh_cell_exact earlier sites pairs spellings methods domains domainRead position)

private def cellCondition (scopeDomains : Signature.Domains (Joined).signature)
    (shape : (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d) (selected : shape.2.Checked) : Prop :=
  ((Joined).signature.head selected.op.val).cube = shape.1 + 1 ∧
    ∀ side, (selected.ends side).code.Licensed scopeDomains C
      (AdaptiveGuards.Writer (scopeDomains.context selected.op.val))

private theorem same_cellCondition (scopeDomains : Signature.Domains (Joined).signature)
    {a b : (d : Nat) × DeclarativeRaw.Named.Cell VarLabel (Joined).names d}
    (same : a = b) {first : a.2.Checked} {next : b.2.Checked} (sameRead : HEq first next) :
    cellCondition earlier sites scopeDomains a first ↔ cellCondition earlier sites scopeDomains b next := by
  subst b
  obtain rfl := eq_of_heq sameRead
  rfl

private theorem cast_licensed_iff {sig : Signature J} {labels : Type m} {headNames : Names labels sig.Operation}
    {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable} {raw : DeclarativeRaw.Named.Raw VarLabel headNames}
    {i k : J.Obj} {d e : Nat} (scopeDomains : Signature.Domains sig)
    (available : DemandTest (sig.profile C) scope → Prop) (code : DeclarativeRaw.Named.Checked vars raw i d)
    (sort : i = k) (cube : d = e) :
    (code.cast sort cube).code.Licensed scopeDomains C available ↔ code.code.Licensed scopeDomains C available := by
  subst k
  subst e
  exact Iff.rfl

private theorem cast_licensed {sig : Signature J} {labels : Type m} {headNames : Names labels sig.Operation}
    {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable} {raw : DeclarativeRaw.Named.Raw VarLabel headNames}
    {i k : J.Obj} {d e : Nat} (scopeDomains : Signature.Domains sig)
    (available : DemandTest (sig.profile C) scope → Prop) (code : DeclarativeRaw.Named.Checked vars raw i d)
    (sort : i = k) (cube : d = e) (licensed : code.code.Licensed scopeDomains C available) :
    (code.cast sort cube).code.Licensed scopeDomains C available :=
  (cast_licensed_iff scopeDomains available code sort cube).mpr licensed

variable (prefixes : ∀ op : (Fresh).signature.Operation,
  AdaptiveGuards.PrefixReads (C := C) (Whole).scope.domains (domainRead op).checked.context)

/-- Check equality of the complete fresh decoded contexts. Old
declarations still participate in the index terms of these contexts. -/
def Copied (position : Family) : Prop :=
  (inputEq (Token := Token) earlier sites (pairs position) ▸
    (domainRead (Allocated.op sites (pairs position).companion)).checked.context) =
    (domainRead (Allocated.op sites (pairs position).beta)).checked.context

variable (copied : ∀ position, Copied earlier sites pairs spellings methods domains domainRead position)
  (upperLicensed : ∀ position, (methods position).code.Licensed (Whole).scope.domains C
    (AdaptiveGuards.Writer ((Whole).scope.domains.context
      (Allocated.appendedOp sites earlier.compiled.headers (pairs position).beta))))

include prefixes copied upperLicensed in
/-- Only the fresh prefix guards and the upper method need licenses.
The companion's lower call reuses every guard of the copied context,
and the existing append theorem reuses the preceding signature. -/
theorem checks : AdaptiveSequential.AddedChecks earlier (Fresh) (Added) (Read) where
  prefixes op := (fresh_context earlier sites pairs spellings methods domains domainRead op).symm ▸ prefixes op
  indices name := nomatch name
  cells position := by
    let name := freshName earlier sites pairs spellings methods domains domainRead position
    let pair := pairs position
    let expected := checkedCell earlier sites pair (spellings position) (methods position)
    change cellCondition earlier sites (Whole).scope.domains
      ⟨(Whole).named.dimension name, (Whole).named.identity name⟩ ((Whole).scope.cells name)
    apply (same_cellCondition earlier sites _ (fresh_named_cell earlier sites pairs spellings methods domains domainRead position)
      (fresh_cell_exact earlier sites pairs spellings methods domains domainRead position)).mpr
    change cellCondition earlier sites (Whole).scope.domains
      ⟨pair.degree, (signedCell earlier sites pair (spellings position) (methods position)).lower (Joined)⟩ expected
    have width : ((Joined).signature.head (Beta)).cube = pair.degree + 1 :=
      (Allocated.appended_rank (Token := Token) sites earlier.compiled.headers pair.beta).symm.trans pair.beta_degree
    have scopeCopy : (inputEq (Token := Token) earlier sites pair ▸ (Whole).scope.domains.context (Lower)) =
        (Whole).scope.domains.context (Beta) := by
      change (inputEq (Token := Token) earlier sites pair ▸
        (Whole).scope.domains.context (newTyped earlier.compiled.headers (Fresh) (Allocated.op sites pair.companion))) =
        (Whole).scope.domains.context (newTyped earlier.compiled.headers (Fresh) (Allocated.op sites pair.beta))
      rw [fresh_context earlier sites pairs spellings methods domains domainRead,
        fresh_context earlier sites pairs spellings methods domains domainRead]
      exact copied position
    have lowerLicensed : (lower earlier sites pair (spellings position)).code.Licensed (Whole).scope.domains C
        (AdaptiveGuards.Writer ((Whole).scope.domains.context (Beta))) := by
      rw [lower_code]
      exact SignatureDependentComputationGuards.copied_call_licensed (Whole).scope.domains (Lower)
        (inputEq (Token := Token) earlier sites pair) _ scopeCopy
    refine ⟨width, ?_⟩
    intro side
    let betaSort := congrArg Head.sort (Allocated.appended_head_exact (Token := Token) sites earlier.compiled.headers pair.beta)
    cases side with
    | false =>
      exact cast_licensed (Whole).scope.domains (AdaptiveGuards.Writer ((Whole).scope.domains.context (Beta)))
        ⟨(lower earlier sites pair (spellings position)).code, (lower earlier sites pair (spellings position)).read⟩
        (pair.outputSort.trans betaSort.symm) pair.outputCube lowerLicensed
    | true =>
      exact cast_licensed (Whole).scope.domains (AdaptiveGuards.Writer ((Whole).scope.domains.context (Beta)))
        ⟨(methods position).code, (methods position).read⟩ betaSort.symm rfl (upperLicensed position)

noncomputable def accepted :
    (request earlier sites pairs spellings methods domains).Evidence :=
  ⟨Read, checks earlier sites pairs spellings methods domains domainRead prefixes copied upperLicensed⟩

theorem admit_replay :
    (request earlier sites pairs spellings methods domains).admit =
      some (accepted earlier sites pairs spellings methods domains domainRead prefixes copied upperLicensed) :=
  (request earlier sites pairs spellings methods domains).admit_replay _

theorem compiled_replay :
    AdaptiveSequential.check (request earlier sites pairs spellings methods domains).written C sorts sortEq =
      some ((request earlier sites pairs spellings methods domains).next
        (accepted earlier sites pairs spellings methods domains domainRead prefixes copied upperLicensed)).compiled :=
  (request earlier sites pairs spellings methods domains).whole_replay _

include copied in
/-- For the checked fresh readers, the actual append accepts exactly
the licensed fresh prefixes and upper methods. The lower tests follow
from the copied domains, and the old checks come from the prior stage. -/
theorem admit_iff :
    (request earlier sites pairs spellings methods domains).admit.isSome ↔
      (∀ op : (Fresh).signature.Operation,
        AdaptiveGuards.PrefixReads (C := C) (Whole).scope.domains (domainRead op).checked.context) ∧
      ∀ position, (methods position).code.Licensed (Whole).scope.domains C
        (AdaptiveGuards.Writer ((Whole).scope.domains.context
          (Allocated.appendedOp sites earlier.compiled.headers (pairs position).beta))) := by
  constructor
  · intro admitted
    let actual := (request earlier sites pairs spellings methods domains).admit.get admitted
    have same : actual.read = Read := Option.some.inj
      ((NewRead.replay _ _ _ _ _ Assembly.classical_complete actual.read).symm.trans
        (read_replay earlier sites pairs spellings methods domains domainRead))
    obtain ⟨detected, actualChecks⟩ := actual
    change detected = Read at same
    subst detected
    refine ⟨fun op => (fresh_context earlier sites pairs spellings methods domains domainRead op) ▸ actualChecks.prefixes op, ?_⟩
    intro position
    let name := freshName earlier sites pairs spellings methods domains domainRead position
    let pair := pairs position
    have listed : cellCondition earlier sites (Whole).scope.domains
        ⟨(Whole).named.dimension name, (Whole).named.identity name⟩ ((Whole).scope.cells name) :=
      actualChecks.cells position
    have parsed := (same_cellCondition earlier sites _
      (fresh_named_cell earlier sites pairs spellings methods domains domainRead position)
      (fresh_cell_exact earlier sites pairs spellings methods domains domainRead position)).mp listed
    let betaSort := congrArg Head.sort (Allocated.appended_head_exact (Token := Token) sites earlier.compiled.headers pair.beta)
    exact (cast_licensed_iff (Whole).scope.domains (AdaptiveGuards.Writer ((Whole).scope.domains.context (Beta)))
      ⟨(methods position).code, (methods position).read⟩ betaSort.symm rfl).mp (parsed.2 true)
  · rintro ⟨prefixes, upper⟩
    exact Option.isSome_of_eq_some (admit_replay earlier sites pairs spellings methods domains domainRead prefixes copied upper)

end Family

end NatCubical.Glue.Sections.SignatureAppendedComputationGuards
