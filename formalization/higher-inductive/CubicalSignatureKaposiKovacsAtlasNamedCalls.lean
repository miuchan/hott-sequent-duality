import CubicalSignatureKaposiKovacsExternalAtlas
import CubicalSignatureKaposiKovacsScopedConstructorNames
import CubicalSignatureGuardSubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsAtlasNamedCalls

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureDeclarationTelescope (Telescope)
open SignatureLexicalGuardCertification (Declaration Trace Lowerer)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas
  (Profiles Choices ReadsChoice readChoice readChoice_exact terminalAt terminalProjection terminal_over)
open SignatureKaposiKovacsScopedConstructorNames
  (ScopedLabel printLabel printLabel_injective headNames fresh_lookup
    slotNames forwardingCall forwarding_call_reads fresh_slot_key_exact fresh_head fresh_raw_layout)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names Reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CodeRef)
open SignatureKaposiKovacsConstructorBoundaryBridge (Result checkedTypeRecipe)
open InfinitaryOperands (Slot)

universe m u v w

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "AtlasToken" => ULift.{m,0} Nat

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := AtlasToken) C sorts sortEq

section Choose

variable {Root Label : Type m} (table : Table SortLabel VarLabel AtlasToken Root Label)
  (root : Root) {body : Written SortLabel VarLabel AtlasToken PEmpty}
  (alignment : table.declare root = body)

private def originalRaw (choice : body.Choice) : table.RawOperation :=
  ⟨root, Eq.ndrec (motive := fun written : Written SortLabel VarLabel AtlasToken PEmpty => written.Choice) choice alignment.symm⟩

private theorem raw_read (label : Label) (named : table.names.lookup label = some root)
    (tokens : List AtlasToken) (choice : body.Choice) (reads : body.readChoice tokens = some choice) :
    table.rawLookup (label, tokens) = some (originalRaw table root alignment choice) := by
  subst body
  unfold Table.rawLookup
  rw [named, Option.bind_some, reads]
  rfl

private theorem typed_read (header : Table.Checked sorts table)
    (label : Label) (named : table.names.lookup label = some root)
    (tokens : List AtlasToken) (choice : body.Choice) (reads : body.readChoice tokens = some choice) :
    header.names.lookup (label, tokens) = some (header.typedOperation (originalRaw table root alignment choice)) := by
  have raw := raw_read table root alignment label named tokens choice reads
  obtain ⟨actual, found, same⟩ := Option.map_eq_some_iff.mp ((header.raw_lookup_iff (label, tokens)).trans raw)
  exact found.trans (congrArg some ((header.typed_raw_inverse actual).symm.trans (congrArg header.typedOperation same)))

end Choose

section Forward

variable {TermSyntax : Type v} {Binder : Type w} {lexical : TypeHost.{u,v} TermSyntax}
  {lower : Lowerer.{u} C sorts sortEq VarLabel AtlasToken TermSyntax Binder}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}
  (trace : Trace lexical lower Γ locals seed written telescope terminal)
  (position : Fin written.length)

set_option hygiene false in
local notation "Field" => trace.entry position

variable (label : (Field).request.Label) (root : (Field).request.Root)
  {native : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {source : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe native scope source formed} {chart : Map B scope.base}
  (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart PEmpty)
  (alignment : (Field).request.table.declare root = profiles.constructorType.generate)

abbrev originalOperation (choice : Choices.{u,m} recipe chart) : (Field).request.headers.signature.Operation :=
  (Field).request.headers.typedOperation (originalRaw (Field).request.table root alignment (profiles.encodeChoice choice))

abbrev qualifiedKey (tokens : List Nat) : ScopedLabel trace × List AtlasToken :=
  (Sum.inr ⟨position, label⟩, tokens.map ULift.up)

/-- The single call record joins the selected original branch,
    the exact terminal name, the corresponding constructor, and
    the named and guarded forwarding derivations. -/
structure Forwarded (tokens : List Nat) (choice : Choices.{u,m} recipe chart) where
  branchRead : ReadsChoice recipe chart tokens choice
  originalRead : (Field).request.headers.names.lookup (label, tokens.map ULift.up) =
    some (originalOperation trace position root profiles alignment choice)
  reference : (headNames trace).Reference (qualifiedKey trace position label tokens)
  operation : reference.val = (Field).operation (originalOperation trace position root profiles alignment choice)
  referenceRead : (headNames trace).lookup (qualifiedKey trace position label tokens) = some reference.val
  distinctName : ∀ other : ScopedLabel trace × List AtlasToken,
    (printLabel trace other.1, other.2) =
      (printLabel trace (qualifiedKey trace position label tokens).1, (qualifiedKey trace position label tokens).2) →
      other = qualifiedKey trace position label tokens
  forwards : Reads (slotNames terminal.compiled.headers reference.val)
    (forwardingCall terminal.compiled.headers (headNames trace) reference)
    (.apply reference.val (fun slot => .var slot))
  licensed : (Signature.Code.apply reference.val (fun slot => .var slot)).Licensed
    terminal.written.domains C (AdaptiveGuards.Writer (terminal.written.domains.context reference.val))
  slots :
    let original := originalOperation trace position root profiles alignment choice
    let inherited := (Field).operation original
    ∀ slot : Slot original,
      (terminal.compiled.headers.inputFit inherited).decode
        (congrArg (fun arity => arity.scope.Variable) (congrArg Head.inputs (fresh_head trace position original)) ▸ slot) =
        (congrArg Layout.Slot (fresh_raw_layout trace position original) ▸
          ((Field).request.headers.inputFit original).decode slot)
  result : let final := terminalAt recipe chart choice
    ∃ (written : RawTerm) (code : Term final.scope.total russellUniverse.{u})
      (classify : Nat → Option (CodeRef SortLabel VarLabel)),
      final.written = .decode written ∧ final.type = .decoded code ∧
        Result native final.scope classify written code (profiles.constructorType.resultAt (profiles.encodeChoice choice))
  chartOver : (terminalAt recipe chart choice).chart.thenMap (terminalProjection recipe chart choice) = chart

variable (registered : (Field).request.table.names.lookup label = some root)

include registered in
/-- Assemble the one generated forwarding call for the exact
    independently checked host branch. -/
def forwardChecked (tokens : List Nat) (choice : Choices.{u,m} recipe chart)
    (checked : ReadsChoice recipe chart tokens choice) :
    Forwarded trace position label root profiles alignment tokens choice := by
  let original := originalOperation trace position root profiles alignment choice
  have raw : profiles.constructorType.generate.readChoice (tokens.map ULift.up) =
      some (profiles.encodeChoice choice) := by
    rw [profiles.generated_read, (readChoice_exact recipe chart tokens choice).mpr checked]
    rfl
  have selected := typed_read (Field).request.table root alignment (Field).request.headers label registered
    (tokens.map ULift.up) (profiles.encodeChoice choice) raw
  have widened : (headNames trace).lookup (qualifiedKey trace position label tokens) =
      some ((Field).operation original) :=
    (fresh_lookup trace position label (tokens.map ULift.up)).trans
      (congrArg (Option.map (Field).operation) selected)
  let ref : (headNames trace).Reference (qualifiedKey trace position label tokens) :=
    ⟨(Field).operation original, ((headNames trace).exact _ _).mp widened⟩
  exact ⟨checked, selected, ref, rfl, widened, fun _ same =>
    Prod.ext (printLabel_injective trace (congrArg Prod.fst same)) (congrArg (fun key : terminal.Label × List AtlasToken => key.2) same),
    forwarding_call_reads terminal.compiled.headers (headNames trace) ref,
    AdaptiveGuards.GuardedSubstitution.licenses_call
      (AdaptiveGuards.GuardedSubstitution.identity (domains := terminal.written.domains) (terminal.written.domains.context ref.val)),
    fresh_slot_key_exact trace position original,
    profiles.terminal_checked choice, terminal_over recipe chart choice⟩

include registered in
/-- Run the original atlas reader, then generate the exact named call at
    the actual accepted declaration's trace position. -/
def forwardTape (tokens : List Nat) :
    Option ((choice : Choices.{u,m} recipe chart) × Forwarded trace position label root profiles alignment tokens choice) :=
  (readChoice recipe chart tokens).attach.map fun chosen =>
    ⟨chosen.val, forwardChecked trace position label root profiles alignment registered tokens chosen.val
      ((readChoice_exact recipe chart tokens chosen.val).mp chosen.property)⟩

theorem forward_tape_replays (tokens : List Nat) (choice : Choices.{u,m} recipe chart)
    (checked : ReadsChoice recipe chart tokens choice) :
    forwardTape trace position label root profiles alignment registered tokens =
      some ⟨choice, forwardChecked trace position label root profiles alignment registered tokens choice checked⟩ := by
  unfold forwardTape
  rw [Option.attach_eq_some _ ⟨choice, (readChoice_exact recipe chart tokens choice).mpr checked⟩]
  rfl

theorem forward_tape_rejects (tokens : List Nat) :
    forwardTape trace position label root profiles alignment registered tokens = none ↔
      ∀ choice : Choices.{u,m} recipe chart, ¬ ReadsChoice recipe chart tokens choice := by
  unfold forwardTape
  rw [Option.map_eq_none_iff, Option.attach_eq_none_iff]
  exact SignatureKaposiKovacsExternalAtlas.readChoice_rejects recipe chart tokens

end Forward

section CheckedKK

open SignatureKaposiKovacsConstructorTelescopeBridge (Certificate Constructor)

set_option hygiene false in
local notation "ConstructorDecl" => Constructor (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := AtlasToken)

variable {TermSyntax : Type v} {native : Host.{u}} {lexical : TypeHost.{u,v} TermSyntax}
  {translate : RawTerm → TermSyntax} {start finish : Scope.{u}} {seed terminal : Stage}
  {written : List ConstructorDecl}
  (accepted : Certificate native lexical translate start seed written finish terminal)
  (position : Fin written.length)

abbrev originalRecipe := checkedTypeRecipe (accepted.sample position).field.type

abbrev tracePosition : Fin (written.map (Constructor.lexical translate)).length :=
  ⟨position.val, by simpa only [List.length_map] using position.isLt⟩

set_option hygiene false in
local notation "CheckedField" => accepted.trace.entry (tracePosition (translate := translate) position)

variable {B : Context.{u}} (chart : Map B (accepted.sample position).scope.base)
  (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) (originalRecipe accepted position) chart PEmpty)
  (label : (CheckedField).request.Label) (root : (CheckedField).request.Root)
  (alignment : (CheckedField).request.table.declare root = profiles.constructorType.generate)
  (registered : (CheckedField).request.table.names.lookup label = some root)

/-- The real declaration's independently checked tags select its atlas
    branch and generate one scoped forwarding call. The returned record
    supplies the original result and its chart, exact dependent keys,
    the collision-free terminal name, and the guarded named derivation. -/
theorem checked_external_call_forwarded (tokens : List Nat)
    (choice : Choices.{u,m} (originalRecipe accepted position) chart)
    (checked : ReadsChoice (originalRecipe accepted position) chart tokens choice) :
    forwardTape accepted.trace (tracePosition (translate := translate) position) label root profiles alignment registered tokens =
      some ⟨choice, forwardChecked accepted.trace (tracePosition (translate := translate) position)
        label root profiles alignment registered tokens choice checked⟩ :=
  forward_tape_replays accepted.trace (tracePosition (translate := translate) position)
    label root profiles alignment registered tokens choice checked

end CheckedKK

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsAtlasNamedCalls
