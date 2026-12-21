import CubicalSignatureCompleteSignature
import CubicalSignatureAdaptiveAppendChains

namespace NatCubical.Glue.Sections.SignatureLexicalGuardCertification

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureDeclarationTelescope (Telescope)
open PrincipalMatching
open PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe u v w m

/-- A declaration carries its constructor notation and its original lexical type. -/
structure Declaration (TermSyntax : Type v) (Binder : Type w) where
  binder : Binder
  type : SignatureLargeFormations.Raw TermSyntax

variable {TermSyntax : Type v} {Binder : Type w}
  {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m}
  {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- Lowering may inspect the original declaration and its actual elaborated
    type. The output is a raw append request over the current accepted prefix. -/
abbrev Lowerer (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (VarLabel Token : Type m) (TermSyntax : Type v) (Binder : Type w) :=
  (Γ : Context.{u}) → Locals Γ → Declaration TermSyntax Binder → TypeForm Γ →
    (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq) →
      Option (AdaptiveSequential.Request earlier)

variable (host : TypeHost.{u,v} TermSyntax)
  (lower : Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder)

/-- Each transition identifies the original type formation, actual fresh raw
    request and adaptive admission at the same prefix. The tail is indexed
    by precisely the resulting lexical context and raw guarded stage. -/
inductive Trace : (Γ : Context.{u}) → Locals Γ → Stage → List (Declaration TermSyntax Binder) →
    Telescope Locals Γ → Stage → Type (max (u + 2) (m + 1) v w) where
  | empty {Γ locals earlier} : Trace Γ locals earlier [] .empty earlier
  | extend {Γ locals earlier first rest terminal} (formed : TypeForm Γ)
      (formation : SignatureCompleteSignature.Types.Derives host Γ locals first.type formed)
      (request : AdaptiveSequential.Request earlier)
      (lowered : lower Γ locals first formed earlier = some request) (evidence : request.Evidence)
      {tail : Telescope Locals (SignatureCompleteSignature.bind locals formed).formation.total}
      (next : Trace (SignatureCompleteSignature.bind locals formed).formation.total
        (SignatureCompleteSignature.bind locals formed).locals (request.next evidence) rest tail terminal) :
      Trace Γ locals earlier (first :: rest) (.extend (SignatureCompleteSignature.bind locals formed) tail) terminal

namespace Trace

variable {host lower}
  {Γ : Context.{u}} {locals : Locals Γ} {earlier terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}

/-- The actual admitted raw requests form the existing adaptive append chain. -/
noncomputable def chain : ∀ {Γ : Context.{u}} {locals : Locals Γ} {earlier terminal : Stage}
    {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ},
    Trace host lower Γ locals earlier written telescope terminal → AdaptiveSequential.Chain earlier terminal
  | _, _, _, _, _, _, .empty => .nil
  | _, _, _, _, _, _, .extend _ _ request _ evidence next =>
    (AdaptiveSequential.Chain.snoc .nil ⟨request, evidence⟩).concat (chain next)

/-- Erasing constructor notation replays the original lexical check with its
    complete dependent contexts and bound variables. -/
theorem lexical (accepted : Trace host lower Γ locals earlier written telescope terminal) :
    SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule host)
      Γ locals (written.map Declaration.type) telescope := by
  induction accepted with
  | empty => exact .empty _ _
  | extend formed formation _ _ _ _ ih => exact .extend ⟨formed, formation, rfl⟩ ih

theorem lexical_replay (accepted : Trace host lower Γ locals earlier written telescope terminal) :
    SignatureCompleteSignature.elaborate host Γ locals (written.map Declaration.type) = some telescope :=
  (SignatureCompleteSignature.elaborate_iff host).mpr accepted.lexical

theorem length (accepted : Trace host lower Γ locals earlier written telescope terminal) :
    accepted.chain.length = written.length := by
  induction accepted with
  | empty => rfl
  | extend _ _ _ _ _ _ ih =>
    rw [chain, AdaptiveSequential.Chain.concat_length, ih]
    simp [AdaptiveSequential.Chain.length, Nat.add_comm]

end Trace

/-- An entry selected by its written position retains its exact state before
    the declaration, the adaptive evidence for its new clauses, and all
    subsequent raw embeddings into the final source. -/
structure Entry (terminal : Stage) (written : Declaration TermSyntax Binder) where
  context : Context.{u}
  locals : Locals context
  earlier : Stage
  formed : TypeForm context
  formation : SignatureCompleteSignature.Types.Derives host context locals written.type formed
  request : AdaptiveSequential.Request earlier
  lowered : lower context locals written formed earlier = some request
  evidence : request.Evidence
  suffix : AdaptiveSequential.Chain (request.next evidence) terminal

namespace Trace

variable {host lower}

/-- Position lookup follows the actual compiler trace in declaration order. -/
noncomputable def entry : ∀ {Γ : Context.{u}} {locals : Locals Γ} {earlier terminal : Stage}
    {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ},
    Trace host lower Γ locals earlier written telescope terminal →
    (position : Fin written.length) → Entry host lower terminal written[position]
  | _, _, _, _, _, _, .empty, position => Fin.elim0 position
  | _, _, _, _, _, _, .extend formed formation request lowered evidence next, position =>
    Fin.cases ⟨_, _, _, formed, formation, request, lowered, evidence, next.chain⟩
      (fun address => entry next address) position

end Trace

private theorem same_named_context {sig : Signature J} {H : Type m}
    {heads : Names H sig.Operation} {arity : Arity J}
    {first next : DeclarativeRaw.Named.Telescope VarLabel heads arity}
    (sortEq : DecidableEq J.Obj) (same : first = next) (before : first.Checked) (after : next.Checked) :
    before.context = after.context := by
  subst next
  have initial := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete before
  have final := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete after
  exact congrArg DeclarativeRaw.Named.Telescope.Checked.context (Option.some.inj (initial.symm.trans final))

section NamedAddresses

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  {header : Table.Checked sorts table} {body : Body (J := J) table}
  {named : DeclarativeRaw.Named.Source VarLabel header.names}

private theorem named_index_read
    (read : body.lower header sortEq Assembly.classical = some named)
    {i d : _} (same : named.IndexLaw i d = body.IndexLaw i d) (address : body.IndexLaw i d) :
    (body.index address).lower header sortEq = some (named.index (cast same.symm address)) := by
  obtain ⟨_, _, _, laws, exactNamed⟩ := body.lower_exact header sortEq Assembly.classical read
  subst named
  exact laws ⟨i, d, address⟩

private theorem named_cell_read
    (read : body.lower header sortEq Assembly.classical = some named)
    (same : named.Identity = body.Identity) (address : body.Identity) :
    let name := cast same.symm address
    (⟨named.dimension name, named.identity name⟩ : (d : Nat) × DeclarativeRaw.Named.Cell VarLabel header.names d) =
      ⟨(body.identity address).dimension, (body.identity address).lower header⟩ := by
  obtain ⟨_, _, _, _, exactNamed⟩ := body.lower_exact header sortEq Assembly.classical read
  subst named
  rfl

end NamedAddresses

namespace Entry

variable {host lower} {terminal : Stage} {written : Declaration TermSyntax Binder}
  (entry : Entry host lower terminal written)

noncomputable abbrev admitted := entry.request.next entry.evidence

abbrev freshOperation (op : entry.request.headers.signature.Operation) : entry.admitted.signature.Operation :=
  newTyped entry.earlier.compiled.headers entry.request.headers op

noncomputable abbrev operation (op : entry.request.headers.signature.Operation) : terminal.signature.Operation :=
  entry.suffix.embedOperation (entry.freshOperation op)

theorem operation_origin (op : entry.request.headers.signature.Operation) :
    entry.suffix.origin (entry.operation op) = some (entry.freshOperation op) :=
  entry.suffix.origin_embed (entry.freshOperation op)

theorem domain_lower (op : entry.request.headers.signature.Operation) :
    Domains.lower entry.request.joined sortEq Assembly.classical (entry.request.joined.inputFit (entry.freshOperation op))
      (newDomain entry.earlier.compiled.headers entry.request.headers entry.request.addition op) =
        some (entry.evidence.read.domain op) :=
  entry.evidence.read.domainLower op

theorem domain_in_admitted (op : entry.request.headers.signature.Operation) :
    entry.admitted.written.domains.context (entry.freshOperation op) = (entry.evidence.read.domainScope op).context := by
  let address : entry.request.joined.signature.Operation :=
    newTyped entry.earlier.compiled.headers entry.request.headers op
  obtain ⟨arguments, _, readings, _, named⟩ := entry.admitted.body.lower_exact
    entry.admitted.compiled.headers sortEq Assembly.classical entry.admitted.compiled.read
  have actual : Domains.lower entry.request.joined sortEq Assembly.classical (entry.request.joined.inputFit address)
      (entry.request.written.arguments (entry.request.joined.rawOperation address)) =
        some (entry.admitted.compiled.named.arguments address) := by
    rw [named]
    exact readings address
  have actualDomain := (congrArg (Domains.lower entry.request.joined sortEq Assembly.classical
    (entry.request.joined.inputFit address)) (newDomain_eq _ _ _ entry.earlier.body op)).symm.trans actual
  exact same_named_context sortEq (Option.some.inj (actualDomain.symm.trans (entry.domain_lower op)))
    (entry.admitted.compiled.scope.arguments address) (entry.evidence.read.domainScope op)

theorem domain_in_final (op : entry.request.headers.signature.Operation) :
    terminal.written.domains.context (entry.operation op) =
      cast (congrArg (Signature.Context terminal.signature)
        (congrArg (fun head => head.inputs) (entry.suffix.head_embed (entry.freshOperation op))))
        (entry.suffix.widenContext (arity := (entry.admitted.signature.head (entry.freshOperation op)).inputs)
          (entry.evidence.read.domainScope op).context) := by
  rw [← entry.domain_in_admitted op]
  exact entry.suffix.inherited_context (entry.freshOperation op)

/-- The actual guard derivation for every prefix of these inputs follows
    the same widening as the checked context itself. -/
theorem prefix_guards_in_final (op : entry.request.headers.signature.Operation) :
    AdaptiveGuards.PrefixReads (C := C) terminal.written.domains
      (entry.suffix.widenContext (arity := (entry.admitted.signature.head (entry.freshOperation op)).inputs)
        (entry.evidence.read.domainScope op).context) := by
  rw [← entry.domain_in_admitted op]
  exact entry.suffix.transport_prefixes _ (entry.admitted.compiled.guards.1 (entry.freshOperation op))

theorem equation_lower (address : (i : J.Obj) × (d : Nat) × entry.request.addition.IndexLaw i d) :
    (entry.request.addition.index address.2.2).lower entry.request.joined sortEq =
      some (entry.evidence.read.equation address) :=
  entry.evidence.read.equationLower address

def cell_scope (address : entry.request.addition.Identity) :
    ((entry.request.addition.identity address).lower entry.request.joined).Checked :=
  entry.evidence.read.cellScope address

private theorem index_addresses {i d} :
    entry.admitted.written.IndexLaw i d = entry.request.written.IndexLaw i d := by
  obtain ⟨_, _, _, _, named⟩ := entry.admitted.body.lower_exact
    entry.admitted.compiled.headers sortEq Assembly.classical entry.admitted.compiled.read
  exact congrArg (fun source => source.IndexLaw i d) named

private theorem cell_addresses :
    entry.admitted.written.Identity = entry.request.written.Identity := by
  obtain ⟨_, _, _, _, named⟩ := entry.admitted.body.lower_exact
    entry.admitted.compiled.headers sortEq Assembly.classical entry.admitted.compiled.read
  exact congrArg (fun source => source.Identity) named

/-- Tagged insertion of a fresh raw address into the admitted presentation. -/
noncomputable def indexAddress {i d} (address : entry.request.addition.IndexLaw i d) :
    entry.admitted.written.IndexLaw i d :=
  cast entry.index_addresses.symm (Sum.inr address)

/-- Tagged insertion of a fresh raw cell address into the admitted presentation. -/
noncomputable def cellAddress (address : entry.request.addition.Identity) : entry.admitted.written.Identity :=
  cast entry.cell_addresses.symm (Sum.inr address)

theorem admitted_index_exact {i d} (address : entry.request.addition.IndexLaw i d) :
    entry.admitted.compiled.named.index (entry.indexAddress address) = entry.evidence.read.equation ⟨i, d, address⟩ :=
  Option.some.inj ((named_index_read entry.admitted.compiled.read entry.index_addresses (Sum.inr address)).symm.trans
    (entry.equation_lower ⟨i, d, address⟩))

theorem admitted_cell_exact (address : entry.request.addition.Identity) :
    let name := entry.cellAddress address
    (⟨entry.admitted.compiled.named.dimension name, entry.admitted.compiled.named.identity name⟩ :
      (d : Nat) × DeclarativeRaw.Named.Cell VarLabel entry.request.joined.names d) =
        ⟨(entry.request.addition.identity address).dimension,
          (entry.request.addition.identity address).lower entry.request.joined⟩ :=
  named_cell_read entry.admitted.compiled.read entry.cell_addresses (Sum.inr address)

theorem index_in_final {i d} (address : entry.request.addition.IndexLaw i d) :
    ∃ final : terminal.written.Law i d, terminal.written.equation final =
      entry.suffix.widenEquation (entry.admitted.written.indexEquation (entry.indexAddress address)) :=
  entry.suffix.inherited_equation (.index (entry.indexAddress address))

theorem cell_endpoint_in_final (address : entry.request.addition.Identity) (side : Bool) :
    let name := entry.cellAddress address
    ∃ final : terminal.written.Law (entry.admitted.signature.head (entry.admitted.written.cell name)).sort
        (entry.admitted.written.dimension name), terminal.written.equation final =
      entry.suffix.widenEquation (entry.admitted.written.equation (.endpoint name side)) :=
  entry.suffix.inherited_equation (.endpoint (entry.cellAddress address) side)

end Entry

structure Checked (Γ : Context.{u}) (locals : Locals Γ) (earlier : Stage)
    (written : List (Declaration TermSyntax Binder)) where
  terminal : Stage
  telescope : Telescope Locals Γ
  trace : Trace host lower Γ locals earlier written telescope terminal

namespace Checked

variable {host lower}
  {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage} {written : List (Declaration TermSyntax Binder)}
  (accepted : Checked host lower Γ locals earlier written)

noncomputable abbrev chain := accepted.trace.chain

noncomputable abbrev entry (position : Fin written.length) := accepted.trace.entry position

theorem lexical_replay :
    SignatureCompleteSignature.elaborate host Γ locals (written.map Declaration.type) = some accepted.telescope :=
  accepted.trace.lexical_replay

theorem adaptive_replay :
    AdaptiveSequential.check accepted.terminal.body C sorts sortEq = some accepted.terminal.compiled :=
  accepted.terminal.replays

theorem source_exact :
    SignatureCompleteSignature.elaborate host Γ locals (written.map Declaration.type) = some accepted.telescope ∧
    AdaptiveSequential.check accepted.terminal.body C sorts sortEq = some accepted.terminal.compiled ∧
    accepted.chain.length = written.length :=
  ⟨accepted.lexical_replay, accepted.adaptive_replay, accepted.trace.length⟩

end Checked

/-- Each declaration flows through the lexical type reader, lowering, and
    the fresh raw reader and adaptive guard check before elaboration continues. -/
noncomputable def compile : ∀ (Γ : Context.{u}) (locals : Locals Γ) (earlier : Stage)
    (written : List (Declaration TermSyntax Binder)), Option (Checked host lower Γ locals earlier written)
  | _, _, earlier, [] => some ⟨earlier, .empty, .empty⟩
  | Γ, locals, earlier, first :: rest =>
    match (SignatureCompleteSignature.Types.elaborate host Γ locals first.type).attach with
    | none => none
    | some formed =>
      match (lower Γ locals first formed.val earlier).attach with
      | none => none
      | some request =>
        match request.val.admit with
        | none => none
        | some evidence =>
          let step := SignatureCompleteSignature.bind locals formed.val
          (compile step.formation.total step.locals (request.val.next evidence) rest).map (fun next =>
            ⟨next.terminal, .extend step next.telescope,
              .extend formed.val ((SignatureCompleteSignature.Types.elaborate_iff host).mp formed.property)
                request.val request.property evidence next.trace⟩)

namespace Trace

variable {host lower}
  {Γ : Context.{u}} {locals : Locals Γ} {earlier terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}

theorem replays (accepted : Trace host lower Γ locals earlier written telescope terminal) :
    compile host lower Γ locals earlier written = some ⟨terminal, telescope, accepted⟩ := by
  induction accepted with
  | empty => rfl
  | @extend Γ locals earlier first rest terminal formed formation request lowered evidence tail next ih =>
    have lexical := (SignatureCompleteSignature.Types.elaborate_iff host).mpr formation
    rw [compile]
    simp only [Option.attach_eq_some _ ⟨formed, lexical⟩, Option.attach_eq_some _ ⟨request, lowered⟩,
      request.admit_replay evidence, ih, Option.map_some]

end Trace

theorem compile_replay {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration TermSyntax Binder)} (accepted : Checked host lower Γ locals earlier written) :
    compile host lower Γ locals earlier written = some accepted :=
  accepted.trace.replays

theorem compile_iff {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration TermSyntax Binder)} :
    (compile host lower Γ locals earlier written).isSome ↔
      Nonempty (Checked host lower Γ locals earlier written) :=
  ⟨fun found => ⟨Option.get _ found⟩,
    fun ⟨accepted⟩ => Option.isSome_of_eq_some (compile_replay host lower accepted)⟩

end NatCubical.Glue.Sections.SignatureLexicalGuardCertification
