import CubicalSignatureKaposiKovacsConstructorBoundaryBridge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

open Signature (Context Code Domains)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (domains : Domains sig)

/-- Addresses of the actual guards consumed by a code. A nested
    address retains its dependent operand slot. -/
def GuardSites {scope : DemandScope.{m,m,m} J} : ∀ {i d}, Code sig scope i d → Type m
  | _, _, .var _ => PEmpty
  | _, _, .restrict _ body => GuardSites body
  | _, _, .project _ body => GuardSites body
  | _, _, .apply op children => (domains.context op).Guard ⊕ ((slot : _) × GuardSites (children slot))

def guardAt (C : DiagramChain.{m,m,m,m} S J) {scope : DemandScope.{m,m,m} J} :
    ∀ {i d} (code : Code sig scope i d), GuardSites domains code → DemandTest (sig.profile C) scope
  | _, _, .var _, site => site.elim
  | _, _, .restrict _ body, site => guardAt C body site
  | _, _, .project _ body, site => guardAt C body site
  | _, _, .apply op children, site =>
    match (show (domains.context op).Guard ⊕ ((slot : _) × GuardSites domains (children slot)) from site) with
    | .inl guard => ((domains.context op).test C guard).substitutePositive (fun slot => (children slot).lower C)
    | .inr ⟨slot, path⟩ => guardAt C (children slot) path

theorem licensed_iff_sites {scope : DemandScope.{m,m,m} J} {available : DemandTest (sig.profile C) scope → Prop}
    {i d} (body : Code sig scope i d) : body.Licensed domains C available ↔
      ∀ site, available (guardAt domains C body site) := by
  constructor
  · intro licensed
    induction licensed with
    | var name => intro address; cases address
    | restrict _ _ proof => exact proof
    | project _ _ proof => exact proof
    | apply _ _ _ guards children =>
      rintro (guard | ⟨slot, address⟩)
      · exact guards guard
      · exact children slot address
  · induction body with
    | var slot => exact fun _ => .var slot
    | restrict sub _ proof => exact fun checked => .restrict sub (proof checked)
    | project arrow _ proof => exact fun checked => .project arrow (proof checked)
    | apply op children proof =>
      exact fun checked => .apply op children (fun slot => proof slot (fun address => checked (.inr ⟨slot, address⟩)))
        (fun guard => checked (.inl guard))

/-- Assembly of actual term guards only demands a finite written basis
    for each address, even when the address family is infinite. -/
theorem licensed_iff_finite_sites {arity : Arity J} (context : Context sig arity)
    {i d} (body : Code sig arity.scope i d) :
    body.Licensed domains C (Writer context) ↔
      ∀ site : GuardSites domains body,
        Nonempty (Witness (DeclarativeRaw.PrefixAssumptions C context) (guardAt domains C body site)) :=
  (licensed_iff_sites domains body).trans (forall_congr' fun _ => (witness_iff _ _).symm)

theorem checkCode_iff_finite_sites {arity : Arity J} (context : Context sig arity)
    (solver : DeclarativeRaw.Assembly.{m}) (complete : solver.Complete) {i d} (body : Code sig arity.scope i d) :
    (checkCode (C := C) context domains solver body).isSome ↔
      ∀ site : GuardSites domains body,
        Nonempty (Witness (DeclarativeRaw.PrefixAssumptions C context) (guardAt domains C body site)) :=
  (checkCode_iff context domains solver complete body).trans (licensed_iff_finite_sites domains context body)

/-- The condition concerns only operations actually used by the clause.
    Its enclosing context may contain dependent guards. -/
abbrev CallsWithoutGuards {scope : DemandScope.{m,m,m} J} {i d} (body : Code sig scope i d) : Prop :=
  ∀ _ : GuardSites domains body, False

theorem license_without_guards {scope : DemandScope.{m,m,m} J} {available : DemandTest (sig.profile C) scope → Prop}
    {i d} {body : Code sig scope i d} (calls : CallsWithoutGuards domains body) : body.Licensed domains C available :=
  (licensed_iff_sites domains body).mpr fun address => (calls address).elim

theorem license_in_empty_basis_iff {scope : DemandScope.{m,m,m} J} {i d} (body : Code sig scope i d) :
    body.Licensed domains C (fun _ => False) ↔ CallsWithoutGuards domains body :=
  licensed_iff_sites domains body

/-- Collect the syntactic check in the actual prefix of each optional
    dependent field. An absent field creates no program to check. -/
def PrefixCallsWithoutGuards : ∀ {arity : Arity J}, Context sig arity → Prop
  | _, .empty => True
  | _, .extend prior fields => PrefixCallsWithoutGuards prior ∧
      ∀ slot : {slot // (fields slot).isSome}, CallsWithoutGuards domains ((fields slot.val).get slot.property).expected

theorem prefix_reads_without_guards {arity : Arity J} (context : Context sig arity)
    (calls : PrefixCallsWithoutGuards domains context) : PrefixReads (C := C) domains context := by
  induction context with
  | empty => exact True.intro
  | extend prior fields earlier => exact ⟨earlier calls.1, fun slot => license_without_guards domains (calls.2 slot)⟩

/-- A prefix address keeps the optional field and the precise operand
    position of the guard used in that field's earlier context. -/
def PrefixGuardSites : ∀ {arity : Arity J}, Context sig arity → Type m
  | _, .empty => PEmpty
  | _, .extend prior fields => PrefixGuardSites prior ⊕
      ((slot : {slot // (fields slot).isSome}) × GuardSites domains ((fields slot.val).get slot.property).expected)

def prefixSiteHasWitness (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {arity : Arity J} (context : Context sig arity), PrefixGuardSites domains context → Prop
  | _, .empty, address => address.elim
  | _, .extend prior fields, address =>
    match (show PrefixGuardSites domains prior ⊕
      ((slot : {slot // (fields slot).isSome}) × GuardSites domains ((fields slot.val).get slot.property).expected) from address) with
    | .inl old => prefixSiteHasWitness C prior old
    | .inr ⟨slot, used⟩ => Nonempty (Witness (DeclarativeRaw.PrefixAssumptions C prior)
        (guardAt domains C ((fields slot.val).get slot.property).expected used))

theorem prefix_reads_iff_finite_sites {arity : Arity J} (context : Context sig arity) :
    PrefixReads (C := C) domains context ↔ ∀ site, prefixSiteHasWitness domains C context site := by
  induction context with
  | empty =>
    exact ⟨fun _ site => site.elim, fun _ => True.intro⟩
  | extend prior fields previous =>
    constructor
    · rintro ⟨licensed, next⟩ (left | ⟨slot, used⟩)
      · exact previous.mp licensed left
      · exact (licensed_iff_finite_sites domains prior _).mp (next slot) used
    · intro checked
      exact ⟨previous.mpr fun site => checked (.inl site),
        fun slot => (licensed_iff_finite_sites domains prior _).mpr fun used => checked (.inr ⟨slot, used⟩)⟩

namespace Scoped

variable {source : DeclarativeRaw.Source sig} (shape : source.Scoped)

/-- Read addresses from the actual decoded prefix, index equation or
    signed endpoint. Each address selects a local finite proof basis. -/
inductive Site : Type m where
  | prefix (op : sig.Operation) (use : PrefixGuardSites shape.domains (shape.domains.context op))
  | index (name : source.IndexAddress) (use : GuardSites shape.domains (shape.index name))
  | endpoint (name : source.Cell) (side : Bool) (use : GuardSites shape.domains (shape.endpoint name side))

def siteHasWitness (C : DiagramChain.{m,m,m,m} S J) : Site shape → Prop
  | .prefix _ use => prefixSiteHasWitness shape.domains C _ use
  | .index name use => Nonempty (Witness (DeclarativeRaw.PrefixAssumptions C
      (shape.domains.context (source.index name.2.2).op)) (guardAt shape.domains C (shape.index name) use))
  | .endpoint name side use => Nonempty (Witness (DeclarativeRaw.PrefixAssumptions C
      (shape.domains.context (source.cell name))) (guardAt shape.domains C (shape.endpoint name side) use))

theorem conditions_iff_finite_sites : Conditions shape C ↔
    (∀ name, (sig.head (source.cell name)).cube = source.dimension name + 1) ∧
      ∀ used : Site shape, siteHasWitness shape C used := by
  constructor
  · rintro ⟨prefixes, indices, dimensions, ends⟩
    refine ⟨dimensions, ?_⟩
    rintro (⟨op, used⟩ | ⟨name, used⟩ | ⟨name, side, used⟩)
    · exact (prefix_reads_iff_finite_sites shape.domains _).mp (prefixes op) used
    · exact (licensed_iff_finite_sites shape.domains _ _).mp (indices name) used
    · exact (licensed_iff_finite_sites shape.domains _ _).mp (ends (name, side)) used
  · rintro ⟨dimensions, covered⟩
    exact ⟨fun op => (prefix_reads_iff_finite_sites shape.domains _).mpr (fun used => covered (.prefix op used)),
      fun name => (licensed_iff_finite_sites shape.domains _ _).mpr (fun used => covered (.index name used)), dimensions,
      fun tag => (licensed_iff_finite_sites shape.domains _ _).mpr (fun used => covered (.endpoint tag.1 tag.2 used))⟩

structure StructuralChecks where
  prefixes : ∀ op, PrefixCallsWithoutGuards shape.domains (shape.domains.context op)
  indices : ∀ name : source.IndexAddress, CallsWithoutGuards shape.domains (shape.index name)
  dimensions : ∀ name, (sig.head (source.cell name)).cube = source.dimension name + 1
  endpoints : ∀ name (side : Bool), CallsWithoutGuards shape.domains (shape.endpoint name side)

/-- Structural clauses generate the actual adaptive conditions, including
    both signed ends in the selected scopes. -/
theorem StructuralChecks.derive (found : StructuralChecks shape) : Conditions shape C :=
  ⟨fun op => prefix_reads_without_guards shape.domains _ (found.prefixes op),
    fun name => license_without_guards shape.domains (found.indices name), found.dimensions,
    fun tag => license_without_guards shape.domains (found.endpoints tag.1 tag.2)⟩

end Scoped
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Request

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AdaptiveGuards.Scoped (StructuralChecks Site siteHasWitness conditions_iff_finite_sites)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (request : Request earlier)
  (read : NewRead earlier.compiled.headers request.headers request.addition sortEq Assembly.classical)

abbrev guardShape := (scopedAppend earlier request.headers request.addition read).scope.directShape

def evidenceFromSites
    (dimensions : ∀ name, (request.joined.signature.head
      ((scopedAppend earlier request.headers request.addition read).scope.direct.cell name)).cube =
        (scopedAppend earlier request.headers request.addition read).scope.direct.dimension name + 1)
    (covered : ∀ used : Site (request.guardShape read), siteHasWitness (request.guardShape read) C used) : request.Evidence :=
  ⟨read, (scope_conditions_iff earlier request.headers request.addition read).mp
    ((conditions_iff_finite_sites (C := C) (request.guardShape read)).mpr ⟨dimensions, covered⟩)⟩

/-- A successful append is characterized by its scoped reading, its
    actual cell dimensions, and finite guard derivations at the actual
    occurrences of the widened source. -/
theorem admit_iff_finite_sites : request.admit.isSome ↔
    ∃ read : NewRead earlier.compiled.headers request.headers request.addition sortEq Assembly.classical,
      (∀ name, (request.joined.signature.head
        ((scopedAppend earlier request.headers request.addition read).scope.direct.cell name)).cube =
          (scopedAppend earlier request.headers request.addition read).scope.direct.dimension name + 1) ∧
      ∀ used : Site (request.guardShape read), siteHasWitness (request.guardShape read) C used := by
  constructor
  · intro accepted
    let evidence := request.admit.get accepted
    have typed := (scope_conditions_iff earlier request.headers request.addition evidence.read).mpr evidence.guards
    exact ⟨evidence.read, (conditions_iff_finite_sites (C := C) _).mp typed⟩
  · rintro ⟨read, dimensions, covered⟩
    exact Option.isSome_of_eq_some (request.admit_replay (request.evidenceFromSites read dimensions covered))

/-- Read the actual enlarged source, then generate guard evidence for a
    structurally checked append with no guarded calls in its clauses. -/
def generatedEvidence
    (checked : StructuralChecks (scopedAppend earlier request.headers request.addition read).scope.directShape) : request.Evidence :=
  ⟨read, (scope_conditions_iff earlier request.headers request.addition read).mp
    (StructuralChecks.derive (C := C) _ checked)⟩

theorem admit_generated
    (checked : StructuralChecks (scopedAppend earlier request.headers request.addition read).scope.directShape) :
    request.admit = some (request.generatedEvidence read checked) :=
  request.admit_replay (request.generatedEvidence read checked)

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Request

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries.PointwiseReady

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open AdaptiveSequential (Stage scopedAppend)
open AdaptiveGuards.Scoped (StructuralChecks)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (source : AppendSource earlier) (typed : PointwiseReady source)

private abbrev request := (typed.selected source).request

/-- The actual intrinsic source and its structural guard generation
    replay the ordinary lowering and append admissions together. -/
theorem admits_structural
    (read : NewRead earlier.compiled.headers (request source typed).headers (request source typed).addition sortEq Assembly.classical)
    (checked : StructuralChecks (scopedAppend earlier (request source typed).headers
      (request source typed).addition read).scope.directShape) :
    source.lower = some (request source typed) ∧
      (request source typed).admit = some ((request source typed).generatedEvidence read checked) :=
  typed.admits source ((request source typed).generatedEvidence read checked)

end
end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries.PointwiseReady
