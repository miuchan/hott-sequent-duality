import CubicalSignatureGeneratedComputationGuards

namespace NatCubical.Glue.Sections.SignatureDependentComputationGuards

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw (PrefixAssumptions Assembly)
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta lowerCode lowerCode_evaluates_iff forwardedInputs)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

private theorem substitute_vars {scope : DemandScope.{m,m,m} J} {i d}
    (term : DemandTerm (sig.profile C) scope i d) :
    term.substitutePositive (fun slot => DemandTerm.var (scope := scope) slot) = term := by
  induction term with
  | var _ => rfl
  | restrict sub child step =>
    exact congrArg (DemandTerm.restrict sub) step
  | project arrow child step =>
    exact congrArg (DemandTerm.project arrow) step
  | call op children step =>
    exact congrArg (DemandTerm.call op) (funext step)

private theorem test_vars {scope : DemandScope.{m,m,m} J}
    (test : DemandTest (sig.profile C) scope) :
    test.substitutePositive (fun slot => DemandTerm.var (scope := scope) slot) = test := by
  cases test with
  | defined term => exact congrArg DemandTest.defined (substitute_vars term)
  | equal first next =>
    exact (congrArg (fun term => DemandTest.equal term
      (next.substitutePositive fun slot => DemandTerm.var slot)) (substitute_vars first)).trans
      (congrArg (DemandTest.equal first) (substitute_vars next))

theorem written_guard {arity : Arity J} (context : Signature.Context sig arity) (guard : context.Guard) :
    AdaptiveGuards.Writer context (context.test C guard) := by
  cases same : context.test C guard with
  | defined term => exact ⟨guard, same⟩
  | equal first next =>
    exact .edge ⟨.equal first next, ⟨guard, same⟩, Or.inl rfl⟩

private def forwardCode {old new : Arity J} (arity : old = new) (slot : old.scope.Variable) :
    Signature.Code sig new.scope (old.scope.sort slot) (old.scope.cube slot) := by
  subst new
  exact .var slot

/-- A companion call forwards the variables themselves. When its
dependent context is the caller's copied context, every instantiated
guard has its exact written premise in that caller. -/
theorem copied_call_licensed (domains : Signature.Domains sig) (companion : sig.Operation)
    {arity : Arity J} (sameArity : (sig.head companion).inputs = arity)
    (caller : Signature.Context sig arity)
    (copied : (sameArity ▸ domains.context companion) = caller) :
    (Signature.Code.apply companion (forwardCode sameArity)).Licensed domains C (AdaptiveGuards.Writer caller) := by
  subst arity
  subst caller
  exact .apply companion _ (fun slot => .var slot) fun guard =>
    (test_vars ((domains.context companion).test C guard)).symm ▸ written_guard (domains.context companion) guard

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (pair : Pairing sites)

set_option hygiene false in
local notation "Headers" => Allocated.checked (Token := Token) sites

set_option hygiene false in
local notation "Beta" => Allocated.op (Token := Token) sites pair.beta

set_option hygiene false in
local notation "Lower" => Allocated.op (Token := Token) sites pair.companion

/-- A copy compares complete typed contexts, including the expected
index expressions at every retained input. -/
def Copied (domains : Signature.Domains (Headers).signature) : Prop :=
  ((pair.inputEq (Token := Token)) ▸ domains.context (Lower)) = domains.context (Beta)

theorem lower_licensed (domains : Signature.Domains (Headers).signature)
    (copied : Copied sites pair domains) :
    (lowerCode sites pair).Licensed domains C (AdaptiveGuards.Writer (domains.context (Beta))) :=
  copied_call_licensed domains (Lower) (pair.inputEq (Token := Token)) (domains.context (Beta)) copied

variable {Y : Diagram.{m,m,m} J}
  (domains : Signature.Domains (Headers).signature)
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Headers).signature.profile C) Y)

private theorem move_valid {first next : Arity J} (same : first = next)
    (old : Signature.Context (Headers).signature first) (new : Signature.Context (Headers).signature next)
    (copied : (same ▸ old) = new) (input : next.scope.Env Y) :
    old.Valid rows (same.symm ▸ input) ↔ new.Valid rows input := by
  subst next
  subst new
  rfl

theorem forwarded_valid (copied : Copied sites pair domains)
    (input : ((Headers).signature.head (Beta)).inputs.scope.Env Y) :
    (domains.context (Lower)).Valid rows (forwardedInputs sites pair input) ↔ (domains.context (Beta)).Valid rows input :=
  move_valid sites rows (pair.inputEq (Token := Token)) _ _ copied input

/-- In a full interpretation, the lower term computes exactly on the
same valid dependent tuples as the beta operation. -/
theorem lower_defined_iff (copied : Copied sites pair domains) (full : FullTarget rows (domains.templates C))
    (input : ((Headers).signature.head (Beta)).inputs.scope.Env Y) :
    (∃ value, DemandTerm.Eval rows input ((lowerCode sites pair).lower C) value) ↔
      (domains.context (Beta)).Valid rows input := by
  constructor
  · rintro ⟨value, evaluated⟩
    obtain ⟨row, actual, _⟩ := (lowerCode_evaluates_iff sites pair rows input value).mp evaluated
    have exactInputs : (fun slot => rows.input row slot) = forwardedInputs sites pair input := funext actual
    have valid := ((domains.context (Lower)).valid_iff_checks rows full.functional _).mpr (full.reverse row)
    exact (forwarded_valid sites pair domains rows copied input).mp (exactInputs ▸ valid)
  · intro valid
    have available := ((domains.context (Lower)).valid_iff_checks rows full.functional _).mp
      ((forwarded_valid sites pair domains rows copied input).mpr valid)
    obtain ⟨row, actual⟩ := full.eligible _ available
    exact ⟨rows.output row, (lowerCode_evaluates_iff sites pair rows input _).mpr ⟨row, actual, rfl⟩⟩

section Compilation

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureGeneratedComputationGuards (Address UpperMethod)

private theorem cast_checked_licensed_iff {headers : Signature J}
    {HeadName : Type m} {headNames : Names HeadName headers.Operation}
    {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {raw : DeclarativeRaw.Named.Raw VarLabel headNames} {i k : J.Obj} {d e : Nat}
    (arguments : Signature.Domains headers) (known : DemandTest (headers.profile C) scope → Prop)
    (checked : DeclarativeRaw.Named.Checked variables raw i d) (sort : i = k) (rank : d = e) :
    (checked.cast sort rank).code.Licensed arguments C known ↔ checked.code.Licensed arguments C known := by
  cases sort
  cases rank
  exact Iff.rfl

private theorem cast_checked_licensed {headers : Signature J}
    {HeadName : Type m} {headNames : Names HeadName headers.Operation}
    {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {raw : DeclarativeRaw.Named.Raw VarLabel headNames} {i k : J.Obj} {d e : Nat}
    (arguments : Signature.Domains headers) (known : DemandTest (headers.profile C) scope → Prop)
    (checked : DeclarativeRaw.Named.Checked variables raw i d) (sort : i = k) (rank : d = e)
    (licensed : checked.code.Licensed arguments C known) :
    (checked.cast sort rank).code.Licensed arguments C known :=
  (cast_checked_licensed_iff arguments known checked sort rank).mpr licensed

variable {Family : Type m} (pairs : Family → Pairing sites)
  (names : ∀ position, NamesAtBeta (Token := Token) sites (pairs position))
  (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "TableOf" => Allocated.table (Token := Token) sites

abbrev RawDomains :=
  ∀ op : (TableOf).RawOperation, Independent.Domains (J := J) (TableOf) ((TableOf).rawLayout op)

variable (sources : RawDomains (Token := Token) sites)

/-- The inferred raw domains are read by the actual named telescope
checker. Prefix licensing is about those same checked contexts. -/
structure DomainRead where
  named : ∀ op : (Headers).signature.Operation,
    DeclarativeRaw.Named.Telescope VarLabel (Headers).names ((Headers).signature.head op).inputs
  lowered : ∀ op, (sources ((Headers).rawOperation op)).lower (Headers) sortEq Assembly.classical
    ((Headers).inputFit op) = some (named op)
  checked : ∀ op, DeclarativeRaw.Named.Telescope.Checked (named op)

namespace DomainRead

variable {sites sortEq sources} (reading : DomainRead sites sortEq sources)

abbrev decoded : Signature.Domains (Headers).signature :=
  ⟨fun op => (reading.checked op).context⟩

include sortEq in
private theorem named_context_unique {first next : Arity J} (arity : first = next)
    (before : DeclarativeRaw.Named.Telescope VarLabel (Headers).names first)
    (after : DeclarativeRaw.Named.Telescope VarLabel (Headers).names next)
    (copy : (arity ▸ before) = after)
    (firstRead : before.Checked) (nextRead : after.Checked) :
    (arity ▸ firstRead.context) = nextRead.context := by
  subst next
  subst after
  have first := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete firstRead
  have next := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete nextRead
  exact congrArg DeclarativeRaw.Named.Telescope.Checked.context (Option.some.inj (first.symm.trans next))

/-- Equal named argument telescopes give equal checked dependent
contexts by determinism of the actual telescope checker. -/
theorem copied_of_named (pair : Pairing sites)
    (copy : ((pair.inputEq (Token := Token)) ▸ reading.named (Allocated.op sites pair.companion)) =
      reading.named (Allocated.op sites pair.beta)) :
    Copied sites pair reading.decoded :=
  named_context_unique (sortEq := sortEq) (pair.inputEq (Token := Token)) _ _ copy (reading.checked _) (reading.checked _)

end DomainRead

variable (reading : DomainRead sites sortEq sources)

noncomputable def lowerBody : Independent.Body (J := J) (TableOf) :=
  {SignatureGeneratedComputationGuards.body sites pairs names with arguments := sources}

private noncomputable def lowerNamed {i d} (address : Address sites pairs i d) :
    DeclarativeRaw.Named.Equation VarLabel (Headers).names i d := by
  obtain ⟨position, sort, cube⟩ := address
  subst i
  subst d
  exact SignatureGeneratedComputationGuards.namedLower sites (pairs position) (names position)

private noncomputable def lowerSource : DeclarativeRaw.Named.Source VarLabel (Headers).names where
  arguments := reading.named
  IndexLaw := Address sites pairs
  index := lowerNamed sites pairs names
  Identity := (lowerBody sites pairs names sources).Identity
  dimension name := ((lowerBody sites pairs names sources).identity name).dimension
  identity name := ((lowerBody sites pairs names sources).identity name).lower (Headers)

private noncomputable def lowerScoped : (lowerSource sites pairs names sortEq sources reading).Scoped where
  arguments := reading.checked
  indices address := by
    obtain ⟨i, d, position, sort, cube⟩ := address
    subst i
    subst d
    exact SignatureGeneratedComputationGuards.checkedLower sites (pairs position) (names position)
  cells name := nomatch name

private theorem lowers_exact :
    (lowerBody sites pairs names sources).lower (Headers) sortEq Assembly.classical =
      some (lowerSource sites pairs names sortEq sources reading) := by
  apply Independent.Body.lower_replay (lowerBody sites pairs names sources) (Headers) sortEq Assembly.classical
    Assembly.classical_complete reading.named (fun address => lowerNamed sites pairs names address.2.2)
    reading.lowered
  intro address
  obtain ⟨i, d, position, sort, cube⟩ := address
  subst i
  subst d
  exact SignatureGeneratedComputationGuards.lowerEquation_exact sites (pairs position) (names position) sortEq

variable (prefixes : ∀ op, AdaptiveGuards.PrefixReads (C := C) reading.decoded (reading.decoded.context op))
  (copied : ∀ position, Copied sites (pairs position) reading.decoded)

/-- The actual adaptive certificate for generated false faces and
arbitrary copied, licensed dependent input telescopes. -/
noncomputable def lowerCompiled : AdaptiveSequential.Compiled C sorts sortEq (lowerBody sites pairs names sources) where
  headers := Headers
  named := lowerSource sites pairs names sortEq sources reading
  read := lowers_exact sites pairs names sortEq sources reading
  scope := lowerScoped sites pairs names sortEq sources reading
  guards := by
    refine ⟨prefixes, ?_, (fun name => nomatch name), (fun cell => nomatch cell.1)⟩
    intro address
    obtain ⟨i, d, position, sort, cube⟩ := address
    subst i
    subst d
    let pair := pairs position
    exact cast_checked_licensed reading.decoded (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites pair.beta)))
      ⟨lowerCode sites pair, SignatureGeneratedComputationGuards.lowerTerm_reads sites pair (names position)⟩
      pair.outputSort pair.outputCube (lower_licensed sites pair reading.decoded (copied position))

theorem lower_compile_replay :
    AdaptiveSequential.check (lowerBody sites pairs names sources) C sorts sortEq =
      some (lowerCompiled sites pairs names sortEq sources reading prefixes copied) :=
  AdaptiveSequential.check_replay _ _

variable (methods : ∀ position, UpperMethod sites (pairs position) (names position))

noncomputable def signedBody : Independent.Body (J := J) (TableOf) :=
  {SignatureGeneratedComputationGuards.signedBody sites pairs names methods with arguments := sources}

private def signedLaws
    (address : (i : J.Obj) × (d : Nat) × (signedBody sites pairs names sources methods).IndexLaw i d) :
    DeclarativeRaw.Named.Equation VarLabel (Headers).names address.1 address.2.1 :=
  nomatch address.2.2

private noncomputable def signedSource : DeclarativeRaw.Named.Source VarLabel (Headers).names where
  arguments := reading.named
  IndexLaw := (signedBody sites pairs names sources methods).IndexLaw
  index {i d} name := signedLaws sites pairs names sources methods ⟨i, d, name⟩
  Identity := (signedBody sites pairs names sources methods).Identity
  dimension name := ((signedBody sites pairs names sources methods).identity name).dimension
  identity name := ((signedBody sites pairs names sources methods).identity name).lower (Headers)

private noncomputable def signedScoped : (signedSource sites pairs names sortEq sources reading methods).Scoped where
  arguments := reading.checked
  indices address := nomatch address.2.2
  cells position := SignatureGeneratedComputationGuards.checkedCell sites (pairs position) (names position) (methods position)

private theorem signed_exact :
    (signedBody sites pairs names sources methods).lower (Headers) sortEq Assembly.classical =
      some (signedSource sites pairs names sortEq sources reading methods) :=
  Independent.Body.lower_replay (signedBody sites pairs names sources methods) (Headers) sortEq Assembly.classical
    Assembly.classical_complete reading.named
      (signedLaws sites pairs names sources methods) reading.lowered (fun address => nomatch address.2.2)

variable (upper : ∀ position,
  (methods position).result.body.code.Licensed reading.decoded C
    (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites (pairs position).beta))))

/-- The signed computation cell keeps all copied argument guards.
The actual upper method is checked in this same dependent context. -/
noncomputable def signedCompiled : AdaptiveSequential.Compiled C sorts sortEq (signedBody sites pairs names sources methods) where
  headers := Headers
  named := signedSource sites pairs names sortEq sources reading methods
  read := signed_exact sites pairs names sortEq sources reading methods
  scope := signedScoped sites pairs names sortEq sources reading methods
  guards := by
    refine ⟨prefixes, (fun address => nomatch address.2.2), ?_, ?_⟩
    · intro position
      exact (Allocated.rank (Token := Token) sites (pairs position).beta).symm.trans (pairs position).beta_degree
    · rintro ⟨position, side⟩
      let pair := pairs position
      let sort := congrArg Head.sort (Allocated.head_exact (Token := Token) sites pair.beta)
      cases side with
      | false =>
        exact cast_checked_licensed reading.decoded (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites pair.beta)))
          ⟨lowerCode sites pair, SignatureGeneratedComputationGuards.lowerTerm_reads sites pair (names position)⟩
          (pair.outputSort.trans sort.symm) pair.outputCube (lower_licensed sites pair reading.decoded (copied position))
      | true =>
        exact cast_checked_licensed reading.decoded (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites pair.beta)))
          ⟨(methods position).result.body.code, (methods position).result.body.read⟩
          sort.symm rfl (upper position)

theorem signed_compile_replay :
    AdaptiveSequential.check (signedBody sites pairs names sources methods) C sorts sortEq =
      some (signedCompiled sites pairs names sortEq sources reading prefixes copied methods upper) :=
  AdaptiveSequential.check_replay _ _

include copied in
/-- For fixed checked domain readings, acceptance of a signed family
is equivalent to the actual prefix and upper-method tests. The copied
lower-face tests are already implied by the caller's written guards. -/
theorem signed_compile_iff :
    (AdaptiveSequential.check (signedBody sites pairs names sources methods) C sorts sortEq).isSome ↔
      (∀ op, AdaptiveGuards.PrefixReads (C := C) reading.decoded (reading.decoded.context op)) ∧
        ∀ position, (methods position).result.body.code.Licensed reading.decoded C
          (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites (pairs position).beta))) := by
  constructor
  · intro accepted
    let actual := (AdaptiveSequential.check (signedBody sites pairs names sources methods) C sorts sortEq).get accepted
    have headerEq : actual.headers = Headers := Option.some.inj
      ((Table.check_replay sorts _ Assembly.classical Assembly.classical_complete actual.headers).symm.trans
        (Allocated.check_replay sites Assembly.classical Assembly.classical_complete))
    obtain ⟨header, named, read, scopedRead, guards⟩ := actual
    change header = Headers at headerEq
    subst header
    let exactNamed := signedSource sites pairs names sortEq sources reading methods
    have namedEq : named = exactNamed := Option.some.inj (read.symm.trans
      (signed_exact sites pairs names sortEq sources reading methods))
    subst named
    let expectedScope := signedScoped sites pairs names sortEq sources reading methods
    have scopeEq : scopedRead = expectedScope := Option.some.inj
      ((exactNamed.scope_replay sortEq Assembly.classical Assembly.classical_complete scopedRead).symm.trans
        (exactNamed.scope_replay sortEq Assembly.classical Assembly.classical_complete expectedScope))
    subst scopedRead
    refine ⟨guards.1, ?_⟩
    intro position
    let pair := pairs position
    let sort := congrArg Head.sort (Allocated.head_exact (Token := Token) sites pair.beta)
    exact (cast_checked_licensed_iff reading.decoded
      (AdaptiveGuards.Writer (reading.decoded.context (Allocated.op sites pair.beta)))
      ⟨(methods position).result.body.code, (methods position).result.body.read⟩ sort.symm rfl).mp
      (guards.2.2.2 (position, true))
  · rintro ⟨prefixes, upper⟩
    exact Option.isSome_of_eq_some (signed_compile_replay sites pairs names sortEq sources reading prefixes copied methods upper)

end Compilation

end NatCubical.Glue.Sections.SignatureDependentComputationGuards
