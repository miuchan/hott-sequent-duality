import CubicalSignatureComputedBranchAddresses

namespace NatCubical.Glue.Sections.SignatureGeneratedClauseCells

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open GeneratedProfiles (ConstructorTable CellType)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureKaposiKovacsExternalAtlas (terminalAt)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint annotationAt)
open SignatureKaposiKovacsDeclarativeProvenance (elaborate_iff)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureComputedBranchAddresses (Address operationNames)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureLexicalBoundaryLowering (joinedHeader HeadNames)
open SignatureIntrinsicBoundaries (ScopeBindings Local Extension Clause Cell CellReady Related Realizes)

universe m u

noncomputable section

section Local

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (header : Table.Checked sorts table)
  {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable)
  (registry : HeadResolution.Registry header.interleaved)

/-- Only the local lexical environment of an actual endpoint is
supplied. The generated clause chooses its original source itself. -/
structure LocalScope where
  locals : List (Option (Local header names))
  binds : ScopeBindings header names locals
  extension : Extension header names registry

def LocalScope.clause (reading : LocalScope header names registry) (source : SignatureCompleteTerms.Raw registry) :
    Clause header names registry :=
  ⟨reading.locals, reading.binds, source, reading.extension⟩

end Local

section Atlas

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)

set_option hygiene false in
local notation "AtlasToken" => ULift.{m,0} Nat
set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate
set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := AtlasToken) C sorts sortEq

variable (earlier : Stage) (header : Table.Checked sorts (Fresh))

set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)

variable {op : (Fresh).RawOperation} (branch : Address atlas op)

set_option hygiene false in
local notation "Reference" => branch.reference earlier header
set_option hygiene false in
local notation "ResultCell" => atlas.constructorType.resultAt (atlas.encodeChoice branch.choice)
set_option hygiene false in
local notation "ResultHead" => (Joined).signature.head (Reference).val
set_option hygiene false in
local notation "Terminal" => terminalAt recipe chart branch.choice

/-- The checked branch's head and all its retained slots have the
profile of the original atlas result. -/
theorem result_profile :
    ∃ (slots : Type m) (names : Names VarLabel slots) (prior : Prefix J slots),
      prior.arity = (ResultHead).inputs ∧ (ResultCell).Reads sorts names prior ((ResultHead).sort, (ResultHead).cube) := by
  let generated : ConstructorTable SortLabel VarLabel AtlasToken PUnit PUnit RawTerm :=
    ⟨(Fresh).names, fun _ => atlas.constructorType⟩
  let prior := header.typedOperation op
  let moved := newTyped earlier.compiled.headers header prior
  have exactRaw : (Joined).rawOperation moved = Table.newRaw earlier.table (Fresh) op :=
    (rawOperation_new earlier.compiled.headers header prior).trans
      (congrArg (Table.newRaw earlier.table (Fresh)) (header.raw_typed_inverse op))
  have selected : (Reference).val = moved :=
    (congrArg (Joined).typedOperation exactRaw.symm).trans ((Joined).typed_raw_inverse moved)
  have head : (ResultHead) = header.signature.head prior :=
    (congrArg (Joined).signature.head selected).trans rfl
  rw [head]
  obtain ⟨slots, names, site, inputs, checked⟩ := generated.checked_result header prior
  have sameResult : generated.resultAt (header.rawOperation prior) = (ResultCell) :=
    congrArg generated.resultAt ((header.raw_typed_inverse op).trans branch.same.symm)
  exact ⟨slots, names, site, inputs, sameResult ▸ checked⟩

theorem positive_head (positive : 0 < (ResultCell).identityDepth) : 0 < (ResultHead).cube := by
  obtain ⟨_, names, prior, _, checked⟩ := result_profile atlas earlier header branch
  obtain ⟨depth, _, grade⟩ := CellType.identity_grade sorts names prior checked
  change (ResultHead).cube = depth + (ResultCell).identityDepth at grade
  omega

/-- Recover one actual original native member, in its independently
checked written annotation, at either sign of any identity layer. -/
structure NativeFace (layer : Fin (ResultCell).identityDepth) (side : Bool) where
  original : RawTerm
  written : (Terminal).written = .decode original
  annotation : RawTerm
  domain : Term (Terminal).scope.total russellUniverse.{u}
  atLayer : annotationAt original layer.val = some annotation
  domainRead : RawTerm.code host (Terminal).scope annotation = some domain
  endpoint : Endpoint host (Terminal).scope ((ResultCell).endpointAt layer side) domain

def nativeFace (layer : Fin (ResultCell).identityDepth) (side : Bool) : NativeFace atlas branch layer side :=
  Classical.choice (by
    obtain ⟨source, written, each⟩ := atlas.terminal_faces branch.choice layer
    obtain ⟨annotation, domain, atLayer, domainRead, ⟨endpoint⟩⟩ := each side
    exact ⟨⟨source, written, annotation, domain, atLayer, domainRead, endpoint⟩⟩)

abbrev scopeNames (reference : (Joined).names.Reference (branch.subject earlier)) :=
  ((Joined).inputFit reference.val).bindings (operationNames (Together) ((Joined).rawReference reference).val)

private theorem reference_unique (reference : (Joined).names.Reference (branch.subject earlier)) :
    (Reference) = reference := by
  have first := ((Joined).names.exact _ _).mpr (Reference).property
  have next := ((Joined).names.exact _ _).mpr reference.property
  exact Subtype.ext (Option.some.inj (first.symm.trans next))

variable (registry : HeadResolution.Registry (Joined).interleaved)
  (translate : RawTerm → SignatureCompleteTerms.Raw registry)
  (positive : 0 < (ResultCell).identityDepth)
  (localScope : Bool → LocalScope (Joined) (scopeNames atlas earlier header branch (Reference)) registry)

set_option hygiene false in
local notation "Outer" => (⟨0, positive⟩ : Fin (ResultCell).identityDepth)
set_option hygiene false in
local notation "FaceDim" => (ResultHead).cube - 1

/-- The checked branch computes the subject, slot names, face rank,
and both original terms of its actual outer identity. -/
def cell : Cell (Joined) registry where
  subject := branch.subject earlier
  dimension := FaceDim
  names := fun raw => operationNames (Together) raw.val
  endpoint reference side :=
    cast (congrArg (fun ref => Clause (Joined) (scopeNames atlas earlier header branch ref) registry)
      (reference_unique atlas earlier header branch reference))
      ((localScope side).clause (Joined) _ registry (translate ((ResultCell).endpointAt Outer side)))

theorem native_endpoint_read (side : Bool) :
    let native := nativeFace atlas branch Outer side
    (RawTerm.elaborate host (Terminal).scope ((ResultCell).endpointAt Outer side)).bind
        (host.atMember native.domain) = some native.endpoint.member :=
  (nativeFace atlas branch Outer side).endpoint.checked

theorem cell_source (side : Bool) :
    ((cell atlas earlier header branch registry translate positive localScope).endpoint (Reference) side).source =
      translate ((ResultCell).endpointAt Outer side) := rfl

theorem cell_rank :
    (cell atlas earlier header branch registry translate positive localScope).dimension + 1 = (ResultHead).cube := by
  have live := positive_head atlas earlier header branch positive
  change FaceDim + 1 = (ResultHead).cube
  omega

variable (heads : HeadNames (Joined) registry)

/-- The local clause checker supplies both endpoint judgments. The
native origin, addressed constructor and grade have already been
fixed by the computed atlas. -/
theorem cell_ready
    (checked : ∀ side,
      (((cell atlas earlier header branch registry translate positive localScope).endpoint (Reference) side).check
        heads (ResultHead).sort FaceDim).isSome) :
    CellReady heads (cell atlas earlier header branch registry translate positive localScope) := by
  refine ⟨Reference, (Joined).names.read_exact (Reference), fun side => ?_⟩
  exact (((cell atlas earlier header branch registry translate positive localScope).endpoint (Reference) side).check_iff
    heads (ResultHead).sort FaceDim).mp (checked side)

theorem lower_available
    (checked : ∀ side,
      (((cell atlas earlier header branch registry translate positive localScope).endpoint (Reference) side).check
        heads (ResultHead).sort FaceDim).isSome) :
    ((cell atlas earlier header branch registry translate positive localScope).lower heads).isSome :=
  (SignatureIntrinsicBoundaries.cellReady_iff heads _).mp
    (cell_ready atlas earlier header branch registry translate positive localScope heads checked)


/-- Invert the actual lowering at both signs and recover the original
native checks alongside the emitted independent terms. -/
theorem lower_signed_exact {output : Independent.Cell (J := J) (Together)}
    (accepted : (cell atlas earlier header branch registry translate positive localScope).lower heads =
      some output) :
    output.subject = branch.subject earlier ∧ output.dimension + 1 = (ResultHead).cube ∧
      ∀ side, ∃ checked,
        ((cell atlas earlier header branch registry translate positive localScope).endpoint
          (Reference) side).check heads (ResultHead).sort FaceDim = some checked ∧
        (∀ raw, output.endpoint raw side = checked.body.term) ∧
        let native := nativeFace atlas branch Outer side
        (RawTerm.elaborate host (Terminal).scope ((ResultCell).endpointAt Outer side)).bind
          (host.atMember native.domain) = some native.endpoint.member := by
  obtain ⟨picked, _, endpoints, _, exactOutput, each⟩ :=
    (cell atlas earlier header branch registry translate positive localScope).lower_exact heads accepted
  have selected : Reference = picked := reference_unique atlas earlier header branch picked
  subst picked
  subst output
  exact ⟨rfl, cell_rank atlas earlier header branch registry translate positive localScope,
    fun side => ⟨endpoints ⟨side⟩, each side, fun _ => rfl,
      native_endpoint_read atlas branch positive side⟩⟩

end Atlas

section Variable

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {variables : DemandScope.{m,m,m} J} {names : Names VarLabel variables.Variable}
  {registry : HeadResolution.Registry header.interleaved}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}

/-- A retained endpoint variable has the same native and symbolic value in the related prefix. -/
theorem variable_endpoint_realizes
    {host : Host.{u}} {scope : Scope.{u}} {index : Nat}
    {domain : Term scope.total russellUniverse.{u}}
    (endpoint : Endpoint host scope (.variable index) domain)
    (environment : InfinitaryEnvironment.{m,u} domains rows) (valuation : variables.Env Y)
    {heads : HeadNames header registry} {localScope : LocalScope header names registry} {i : J.Obj} {d : Nat}
    (checked : SignatureIntrinsicBoundaries.Checked header names registry heads localScope.extension
      localScope.locals (.localVar index) i d)
    (related : Related header names environment scope.total valuation localScope.locals scope.locals) :
    Realizes header names environment scope.total valuation checked.body endpoint.value := by
  have native : scope.locals[index]? = some endpoint.value := elaborate_iff.mpr endpoint.derives
  cases checked with
  | mk body derives =>
    cases derives with
    | localVar found =>
      obtain ⟨value, exactAt, realizes⟩ := related _ _ found
      exact Option.some.inj (exactAt.symm.trans native) ▸ realizes
    | extension allowed _ => cases allowed

end Variable

end

end NatCubical.Glue.Sections.SignatureGeneratedClauseCells
