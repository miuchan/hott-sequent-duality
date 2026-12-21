import CubicalSignatureGeneratedDeclarationProgramScope
import CubicalSignatureOutputAwareDeclarations
import CubicalSignatureOutputComputationReadings

namespace NatCubical.Glue.Sections.SignatureOutputDeclarationScope

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals)
open SignatureComputationScopes (State ReadsWithOutput followWithOutput)
open SignatureGeneratedComputations (Position Occurrence ReadingWithOutput readWithOutput readWithOutput_exact)
open SignatureGeneratedDeclarationProgram (CheckedRoot DeclarationAddress followDeclarations)
open SignatureDeclarationTelescope (Telescope)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget records (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

set_option hygiene false in
local notation "Reads" => ReadsWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output

variable {written : List (SignatureLargeFormations.Raw Raw)} {root node : Raw}

/-- A declaration address replays its actual prefix and intervening type
    binders, and retains the universe code checked at the selected root. -/
structure LocatedRoot (initial : State.{u} Value) (address : DeclarationAddress written root) where
  scope : State.{u} Value
  followed : followDeclarations Host initial address = some scope
  checked : CheckedRoot Host scope root

theorem LocatedRoot.reads {initial : State.{u} Value} {address : DeclarationAddress written root}
    (located : LocatedRoot registry environment external full supplier output initial address) :
    Reads located.scope root :=
  ⟨located.checked.value, located.checked.read⟩

theorem locateRoot_checked (initial : State.{u} Value) (address : DeclarationAddress written root)
    {telescope : Telescope Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    Nonempty (LocatedRoot registry environment external full supplier output initial address) := by
  obtain ⟨active, followed, ⟨checked⟩⟩ :=
    SignatureGeneratedDeclarationProgram.locate_checked Host address initial accepted
  exact ⟨⟨active, followed, checked⟩⟩

/-- Follow the declaration address and then the term's own lexical path,
    using the same output policy at every type and term binder. -/
noncomputable def locate (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root node) : Option (State.{u} Value) :=
  (followDeclarations Host initial address).bind fun active => Follow active position

/-- A located occurrence records the exact checker value in the state
    reached through the written declaration and term paths. -/
structure LocatedOccurrence (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root node) where
  declaration : LocatedRoot registry environment external full supplier output initial address
  scope : State.{u} Value
  followed : Follow declaration.scope position = some scope
  value : Value scope.context
  checked : SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
    scope.context scope.locals node = some value

theorem LocatedOccurrence.reads {initial : State.{u} Value} {address : DeclarationAddress written root}
    {position : Position root node}
    (located : LocatedOccurrence registry environment external full supplier output initial address position) :
    Reads located.scope node :=
  ⟨located.value, located.checked⟩

theorem LocatedOccurrence.replays {initial : State.{u} Value} {address : DeclarationAddress written root}
    {position : Position root node}
    (located : LocatedOccurrence registry environment external full supplier output initial address position) :
    locate registry environment external full supplier output initial address position = some located.scope :=
  Option.bind_eq_some_iff.mpr ⟨located.declaration.scope, located.declaration.followed, located.followed⟩

/-- Every scoped term position in a checked declaration is checked by
    the original output-aware reader in the state selected by `locate`. -/
theorem locateOccurrence_checked (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root node) {telescope : Telescope Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    Nonempty (LocatedOccurrence registry environment external full supplier output initial address position) := by
  obtain ⟨declaration⟩ := locateRoot_checked registry environment external full supplier output initial address accepted
  obtain ⟨scope, followed, value, checked⟩ := SignatureComputationScopes.follow_checkedWithOutput
    registry environment external full supplier Adapter output declaration.scope position declaration.reads
  exact ⟨⟨declaration, scope, followed, value, checked⟩⟩

theorem locateOccurrence_of_derives (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root node) {telescope : Telescope Locals initial.context}
    (checked : SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule Host)
      initial.context initial.locals written telescope) :
    Nonempty (LocatedOccurrence registry environment external full supplier output initial address position) :=
  locateOccurrence_checked registry environment external full supplier output initial address position
    ((SignatureCompleteSignature.elaborate_iff Host).mpr checked)

variable {occurrence : Occurrence registry}

/-- The generated computation reader inverts the very value already
    checked at the located J or beta occurrence. -/
theorem LocatedOccurrence.computation {initial : State.{u} Value} {address : DeclarationAddress written root}
    {position : Position root occurrence.raw}
    (located : LocatedOccurrence registry environment external full supplier output initial address position) :
    ∃ reading : ReadingWithOutput environment external full supplier Adapter output located.scope.locals occurrence,
      readWithOutput environment external full supplier Adapter output located.scope.locals occurrence = some reading ∧
      reading.lexicalValue = located.value := by
  have computed := readWithOutput_exact environment external full supplier Adapter output located.scope.locals occurrence
  rw [located.checked] at computed
  exact Option.map_eq_some_iff.mp computed

/-- Recover the generated computation together with the state needed
    to type its actual arguments, motive, and kernel result. -/
noncomputable def locateComputation (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root occurrence.raw) :
    Option (Σ scope : State.{u} Value,
      ReadingWithOutput environment external full supplier Adapter output scope.locals occurrence) :=
  (locate registry environment external full supplier output initial address position).bind fun scope =>
    (readWithOutput environment external full supplier Adapter output scope.locals occurrence).map fun reading => ⟨scope, reading⟩

theorem locateComputation_checked (initial : State.{u} Value) (address : DeclarationAddress written root)
    (position : Position root occurrence.raw) {telescope : Telescope Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    ∃ located : LocatedOccurrence registry environment external full supplier output initial address position,
      ∃ reading : ReadingWithOutput environment external full supplier Adapter output located.scope.locals occurrence,
        locateComputation registry environment external full supplier output initial address position =
          some ⟨located.scope, reading⟩ ∧ reading.lexicalValue = located.value := by
  obtain ⟨located⟩ := locateOccurrence_checked registry environment external full supplier output initial address position accepted
  obtain ⟨reading, checked, same⟩ := located.computation
  exact ⟨located, reading, Option.bind_eq_some_iff.mpr ⟨located.scope, located.replays, by rw [checked]; rfl⟩, same⟩

end NatCubical.Glue.Sections.SignatureOutputDeclarationScope
