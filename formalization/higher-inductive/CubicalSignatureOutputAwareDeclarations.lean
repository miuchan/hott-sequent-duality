import CubicalSignatureKaposiKovacsConstructorTelescopeBridge
import CubicalSignatureInfinitaryIndexedResults

namespace NatCubical.Glue.Sections.SignatureOutputAwareDeclarations

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (TypeHost Locals)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureDeclarationTelescope (Telescope)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

universe u v w m

noncomputable section

section TypeReplay

variable {TermSyntax : Type v} {old : TypeHost.{u,v} TermSyntax} (next : TypeHost.{u,v} TermSyntax)

/-- A new output policy can recheck an ordinary-compatible type using
    only its original selected code in each actual binding scope. -/
inductive TypeAgreement : ∀ {Γ : Context.{u}} {locals : Locals Γ} {written : SignatureLargeFormations.Raw TermSyntax}
    {formed : TypeForm Γ}, SignatureCompleteSignature.Types.Derives old Γ locals written formed → Prop where
  | universeType (Γ : Context.{u}) (locals : Locals Γ) :
      TypeAgreement (.universeType Γ locals)
  | decode {Γ : Context.{u}} {locals : Locals Γ} {term : TermSyntax}
      {code : SignatureSurface.Term Γ russellUniverse.{u}} {read : old.code Γ locals term = some code} :
      next.code Γ locals term = some code → TypeAgreement (.decode read)
  | identity {Γ : Context.{u}} {locals : Locals Γ} {first last : TermSyntax}
      {a b : SignatureSurface.Term Γ russellUniverse.{u}}
      {left : old.code Γ locals first = some a} {right : old.code Γ locals last = some b} :
      next.code Γ locals first = some a → next.code Γ locals last = some b → TypeAgreement (.identity left right)
  | positive {Γ : Context.{u}} {locals : Locals Γ} {term : TermSyntax}
      {body : SignatureLargeFormations.Raw TermSyntax} {code : SignatureSurface.Term Γ russellUniverse.{u}}
      {read : old.code Γ locals term = some code} {codomain : TypeForm (Russell.decodeFibrant code.name).family.total}
      {tail : SignatureCompleteSignature.Types.Derives old (Russell.decodeFibrant code.name).family.total
        (SignatureCompleteSignature.extendDecoded code locals) body codomain} :
      next.code Γ locals term = some code → TypeAgreement tail → TypeAgreement (.inductiveProduct read tail)
  | external {Γ : Context.{u}} {locals : Locals Γ} {token : Nat}
      {body : SignatureLargeFormations.Raw TermSyntax} {domain : Fibrant.{u+1,u} Γ}
      {read : old.external Γ token = some domain} {codomain : TypeForm domain.family.total}
      {tail : SignatureCompleteSignature.Types.Derives old domain.family.total
        (locals.map (Value.weaken domain.family.projection)) body codomain} :
      next.external Γ token = some domain → TypeAgreement tail → TypeAgreement (.externalProduct read tail)

theorem typeAgreement_exact {Γ : Context.{u}} {locals : Locals Γ} {written : SignatureLargeFormations.Raw TermSyntax}
    {formed : TypeForm Γ} (original : SignatureCompleteSignature.Types.Derives old Γ locals written formed) :
    TypeAgreement next original ↔ SignatureCompleteSignature.Types.Derives next Γ locals written formed := by
  constructor
  · intro agreeing
    induction agreeing with
    | universeType => exact .universeType _ _
    | decode selected => exact .decode selected
    | identity left right => exact .identity left right
    | positive selected _ tail => exact .inductiveProduct selected tail
    | external selected _ tail => exact .externalProduct selected tail
  · intro agreeing
    induction original with
    | universeType => exact .universeType _ _
    | decode read =>
      cases agreeing with | decode selected => exact .decode (read := read) selected
    | identity oldLeft oldRight =>
      cases agreeing with | identity left right => exact .identity (left := oldLeft) (right := oldRight) left right
    | inductiveProduct read _ ih =>
      cases agreeing with | inductiveProduct domain body => exact .positive (read := read) domain (ih body)
    | externalProduct read _ ih =>
      cases agreeing with | externalProduct domain body => exact .external (read := read) domain (ih body)

theorem typeAgreement_replays {Γ : Context.{u}} {locals : Locals Γ} {written : SignatureLargeFormations.Raw TermSyntax}
    {formed : TypeForm Γ} (original : SignatureCompleteSignature.Types.Derives old Γ locals written formed) :
    TypeAgreement next original ↔ SignatureCompleteSignature.Types.elaborate next Γ locals written = some formed :=
  (typeAgreement_exact next original).trans (SignatureCompleteSignature.Types.elaborate_iff next).symm

end TypeReplay

section TraceReplay

variable {TermSyntax : Type v} {Binder : Type w}
  {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {old : TypeHost.{u,v} TermSyntax} (next : TypeHost.{u,v} TermSyntax)
  {lower : SignatureLexicalGuardCertification.Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

open SignatureLexicalGuardCertification (Declaration Trace Checked)

/-- Compatibility is sampled on the actual typed source of each
    accepted prefix. It preserves the written append request because
    the original lexical context and chosen formation are unchanged. -/
def TraceAgreement : ∀ {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ} {terminal : Stage},
    Trace old lower Γ locals earlier written telescope terminal → Prop
  | _, _, _, _, _, _, .empty => True
  | _, _, _, _, _, _, .extend _ native _ _ _ rest => TypeAgreement next native ∧ TraceAgreement rest

def rehostTrace : ∀ {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ} {terminal : Stage}
    (original : Trace old lower Γ locals earlier written telescope terminal),
    TraceAgreement next original → Trace next lower Γ locals earlier written telescope terminal
  | _, _, _, _, _, _, .empty, _ => .empty
  | _, _, _, _, _, _, .extend formed native request lowered guards rest, agrees =>
    .extend formed ((typeAgreement_exact next native).mp agrees.1) request lowered guards (rehostTrace rest agrees.2)

variable {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ} {terminal : Stage}

theorem rehostTrace_chain (original : Trace old lower Γ locals earlier written telescope terminal)
    (agrees : TraceAgreement next original) :
    (rehostTrace next original agrees).chain = original.chain := by
  induction original with
  | empty => rfl
  | extend _ _ _ _ _ _ ih =>
    simp only [rehostTrace, Trace.chain, ih agrees.2]

def rehostChecked (original : Checked old lower Γ locals earlier written)
    (agrees : TraceAgreement next original.trace) : Checked next lower Γ locals earlier written :=
  ⟨original.terminal, original.telescope, rehostTrace next original.trace agrees⟩

theorem rehost_compiles (original : Checked old lower Γ locals earlier written)
    (agrees : TraceAgreement next original.trace) :
    SignatureLexicalGuardCertification.compile next lower Γ locals earlier written = some (rehostChecked next original agrees) :=
  SignatureLexicalGuardCertification.compile_replay next lower (rehostChecked next original agrees)

theorem rehost_model (original : Checked old lower Γ locals earlier written)
    (agrees : TraceAgreement next original.trace) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    (rehostChecked next original agrees).freeModel seed = original.freeModel seed := by
  exact congrArg (fun chain : AdaptiveSequential.Chain earlier original.terminal =>
    (⟨original.terminal.compiled.Free (chain.seedRows seed), chain.freeStrictRows seed⟩ :
      AdaptiveSequential.Chain.Model original.terminal)) (rehostTrace_chain next original.trace agrees)

theorem rehost_compilesFree (original : Checked old lower Γ locals earlier written)
    (agrees : TraceAgreement next original.trace) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    SignatureLexicalGuardCertification.compileFree next lower Γ locals earlier written seed =
      some ⟨rehostChecked next original agrees, original.freeModel seed⟩ :=
  (SignatureLexicalGuardCertification.compileFree_iff seed (rehostChecked next original agrees) _).mpr
    (rehost_model next original agrees seed).symm

end TraceReplay

section Host

open SignatureCompleteSignature (fullHost termAdapter)
open SignatureCompleteTerms (Raw Supplier OutputReader elaborateWithOutput)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open LedgerIteration

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value)

set_option hygiene false in
local notation "ActualAdapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

/-- The actual declaration host uses the output-aware recursive term
    reader at every code occurrence and the unchanged external domain
    reader in each external binder. -/
def fullHostWithOutput (output : OutputReader environment Value) : TypeHost (Raw registry) :=
  ⟨elaborateWithOutput registry environment external full supplier ActualAdapter output, external.domain⟩

variable {Γ : Context.{u}} (locals : Locals Γ)

/-- The ordinary specialization retains the old host itself, including
    all term failure results and external domain readings. -/
theorem fullHostWithOutput_ordinary :
    fullHostWithOutput registry environment external full supplier
      (SignatureCompleteTerms.ordinaryOutput environment full ActualAdapter) =
      fullHost registry environment external full supplier :=
  congrArg (fun term => (⟨term, external.domain⟩ : TypeHost (Raw registry)))
    (funext fun Γ => funext fun locals => funext fun written =>
      SignatureCompleteTerms.elaborateWithOutput_ordinary registry environment external full supplier ActualAdapter Γ locals written)



theorem ordinary_types (written : SignatureLargeFormations.Raw (Raw registry)) :
    SignatureCompleteSignature.Types.elaborate
        (fullHostWithOutput registry environment external full supplier
          (SignatureCompleteTerms.ordinaryOutput environment full ActualAdapter)) Γ locals written =
      SignatureCompleteSignature.Types.elaborate (fullHost registry environment external full supplier) Γ locals written := by
  rw [fullHostWithOutput_ordinary]

theorem ordinary_declarations (written : List (SignatureLargeFormations.Raw (Raw registry))) :
    SignatureCompleteSignature.elaborate
        (fullHostWithOutput registry environment external full supplier
          (SignatureCompleteTerms.ordinaryOutput environment full ActualAdapter)) Γ locals written =
      SignatureCompleteSignature.elaborate (fullHost registry environment external full supplier) Γ locals written := by
  rw [fullHostWithOutput_ordinary]

variable (output : OutputReader environment Value)

theorem term_eq (source : Raw registry) :
    (fullHostWithOutput registry environment external full supplier output).term Γ locals source =
      elaborateWithOutput registry environment external full supplier ActualAdapter output Γ locals source :=
  rfl

theorem code_eq (source : Raw registry) :
    (fullHostWithOutput registry environment external full supplier output).code Γ locals source =
      ((fullHostWithOutput registry environment external full supplier output).term Γ locals source).bind (fun value =>
        value.eraseCore.bind (fun entry => match entry with
        | .code code => some code
        | _ => none)) := by
  unfold TypeHost.code
  rfl

variable (head : Nat) (labels : List Nat) (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)

set_option hygiene false in
local notation "Reader" => (fullHostWithOutput registry environment external full supplier output).term Γ locals

set_option hygiene false in
local notation "CallSite" =>
  SignatureInfinitaryIndexedResults.Checked registry environment supplier ActualAdapter locals head labels operands Reader

/-- The recursive host returns a result only from the actual resolved
    branch, its actual recursive operand reads, and the chosen output
    on that very certificate. -/
theorem call_iff {result : Value Γ} :
    Reader (.call head labels operands) = some result ↔
      ∃ checked : CallSite, output checked.certificate = some result := by
  change elaborateWithOutput registry environment external full supplier ActualAdapter output Γ locals
    (.call head labels operands) = some result ↔ _
  rw [elaborateWithOutput]
  constructor
  · intro accepted
    obtain ⟨selected, resolved, operandsAt⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨certificate, supplied, emitted⟩ := Option.bind_eq_some_iff.mp operandsAt
    exact ⟨⟨selected, resolved, certificate, supplied⟩, emitted⟩
  · rintro ⟨selected, emitted⟩
    exact Option.bind_eq_some_iff.mpr ⟨selected.selected, selected.resolved,
      Option.bind_eq_some_iff.mpr ⟨selected.certificate, selected.supplied, emitted⟩⟩

end Host

section IndexedReads

open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureCompleteSignature (termAdapter)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved)
open SignatureFiniteIndexedResults (ResultArrow)
open SignatureInfinitaryIndexedResults (indexedOutputReader indexedName callWithOutput)
open InfinitaryOperands (Slot Inputs)
open LedgerIteration

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,m} domains rows)
  (external : SignatureExternalProducts.Host.{m}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value)
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow Y (signature.lower.head op).sort))

/-- Require the supplied indexed output declaration at the selected
    operation. The result uses its canonical row and preserves its
    ordinary name as a dependent member of the selected fibre. -/
def indexedOutput : OutputReader environment Value :=
  fun {Γ operation _} certificate =>
    (indexedOutputReader environment Γ indices operation (certificate.row full).val).map Value.core

abbrev indexedHost : TypeHost (Raw registry) :=
  fullHostWithOutput registry environment external full supplier (indexedOutput environment full indices)

variable {Γ : Context.{m}} (locals : Locals Γ)
  (head : Nat) (labels : List Nat) (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)

set_option hygiene false in
local notation "IndexedHost" => indexedHost registry environment external full supplier indices
set_option hygiene false in
local notation "ActualAdapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Checked" => SignatureInfinitaryIndexedResults.Checked registry environment supplier ActualAdapter locals head labels operands ((IndexedHost).term Γ locals)

/-- The indexed declaration reader delegates to the very same isolated
    arbitrary-arity cut, with children read recursively by this host. -/
theorem indexed_call_eq :
    (IndexedHost).term Γ locals (.call head labels operands) =
      callWithOutput registry environment supplier ActualAdapter locals head labels operands ((IndexedHost).term Γ locals)
        full (indexedOutputReader environment Γ indices) := by
  rw [SignatureInfinitaryIndexedResults.call_eq_bind]
  change SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier ActualAdapter
    (indexedOutput environment full indices) Γ locals (.call head labels operands) = _
  rw [SignatureCompleteTerms.elaborateWithOutput]
  rfl

theorem indexed_call_iff {result : Value Γ} :
    (IndexedHost).term Γ locals (.call head labels operands) = some result ↔
      ∃ (checked : Checked) (chosen : ResultArrow Y (signature.lower.head checked.selected.val).sort),
        indices checked.selected.val = some chosen ∧
          result = .core (indexedName environment Γ checked.selected.val (checked.row full) chosen) := by
  rw [indexed_call_eq]
  exact SignatureInfinitaryIndexedResults.indexed_call_eq_some_iff registry environment Γ indices supplier ActualAdapter
    locals head labels operands ((IndexedHost).term Γ locals) full result

/-- Indexed support is additional to the real domain guard and operand
    checks, and concerns precisely the same selected operation. -/
theorem indexed_call_supported (complete : supplier.Complete) :
    ((IndexedHost).term Γ locals (.call head labels operands)).isSome ↔
      ∃ selected : Resolved registry head labels,
        registry.check head labels = some selected ∧ (indices selected.val).isSome ∧
        ∃ values : Inputs (Y := Y) selected.val,
          (∀ slot, ∃ core, SignatureInfinitaryIndexedResults.children registry ActualAdapter head labels operands
              ((IndexedHost).term Γ locals) selected slot = some core ∧ (environment.host Γ).operand core (values slot)) ∧
          (domains.context selected.val).Valid rows values := by
  rw [indexed_call_eq]
  exact SignatureInfinitaryIndexedResults.indexed_call_iff_fibres registry environment Γ indices supplier ActualAdapter
    locals head labels operands ((IndexedHost).term Γ locals) full complete

/-- A direct indexed call produces a member, so a code premise needs an
    actual code expression rather than that member itself. -/
theorem indexed_call_not_code :
    (IndexedHost).code Γ locals (.call head labels operands) = none := by
  unfold TypeHost.code
  cases found : (IndexedHost).term Γ locals (.call head labels operands) with
  | none => rfl
  | some result =>
    obtain ⟨checked, chosen, _, rfl⟩ :=
      (indexed_call_iff registry environment external full supplier indices locals head labels operands).mp found
    rfl

end IndexedReads

section GuardCompilation

open SignatureCompleteSignature (fullHost)
open SignatureCompleteTerms (Raw Supplier OutputReader ordinaryOutput)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureIntrinsicBoundaries (BinderSource compileWithIntrinsicBodies)
open SignatureLexicalGuardCertification (Declaration Lowerer)
open SignatureKaposiKovacsConstructorTelescopeBridge (Constructor Certificate)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open LedgerIteration

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value)
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "OldHost" => fullHost registry environment external full supplier
set_option hygiene false in
local notation "OrdinaryPolicy" =>
  ordinaryOutput environment full (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external)
set_option hygiene false in
local notation "OrdinaryHost" => fullHostWithOutput registry environment external full supplier OrdinaryPolicy

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

theorem ordinary_guard_compile {Binder : Type w}
    (lower : Lowerer.{u} C sorts sortEq VarLabel Token (Raw registry) Binder)
    (Γ : Context.{u}) (locals : Locals Γ) (earlier : Stage) (written : List (Declaration (Raw registry) Binder)) :
    SignatureLexicalGuardCertification.compile OrdinaryHost lower Γ locals earlier written =
      (fullHostWithOutput_ordinary registry environment external full supplier).symm ▸
        SignatureLexicalGuardCertification.compile OldHost lower Γ locals earlier written := by
  cases fullHostWithOutput_ordinary registry environment external full supplier
  rfl

variable (output : OutputReader environment Value)

set_option hygiene false in
local notation "SelectedHost" => fullHostWithOutput registry environment external full supplier output

set_option hygiene false in
local notation "IntrinsicBinder" =>
  BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)

/-- The actual intrinsic constructor entry uses the output-aware lexical
    host throughout the declaration and append checks. -/
def compileIntrinsicWithOutput (Γ : Context.{u}) (locals : Locals Γ) (earlier : Stage)
    (written : List (Declaration (Raw registry) IntrinsicBinder)) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :=
  compileWithIntrinsicBodies SelectedHost Γ locals earlier written seed

theorem ordinary_intrinsic_compile (Γ : Context.{u}) (locals : Locals Γ) (earlier : Stage)
    (written : List (Declaration (Raw registry) IntrinsicBinder)) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    compileIntrinsicWithOutput registry environment external full supplier OrdinaryPolicy Γ locals earlier written seed =
      (fullHostWithOutput_ordinary registry environment external full supplier).symm ▸
        compileWithIntrinsicBodies OldHost Γ locals earlier written seed := by
  unfold compileIntrinsicWithOutput
  cases fullHostWithOutput_ordinary registry environment external full supplier
  rfl

/-- A native two-zone constructor telescope whose selected lexical
    code reads agree with this policy reaches the real intrinsic
    compiler and retains its exact terminal model. -/
theorem native_certificate_compiles
    {native : SignatureKaposiKovacsSyntax.Host.{u}} {translate : RawTerm → Raw registry}
    {scope finish : Scope.{u}} {earlier terminal : Stage}
    {written : List (Constructor (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))}
    (cert : Certificate native SelectedHost translate scope earlier written finish terminal)
    {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    compileIntrinsicWithOutput registry environment external full supplier output scope.total scope.locals earlier
        (written.map (Constructor.lexical translate)) seed =
      some ⟨cert.accepted, cert.accepted.freeModel seed⟩ :=
  cert.compiles seed

end GuardCompilation

end

end NatCubical.Glue.Sections.SignatureOutputAwareDeclarations
