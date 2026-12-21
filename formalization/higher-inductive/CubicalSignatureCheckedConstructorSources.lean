import CubicalSignatureKaposiKovacsAtlasNamedCalls
import CubicalSignatureKaposiKovacsConstructorTelescopeBridge

namespace NatCubical.Glue.Sections.SignatureCheckedConstructorSources

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureIntrinsicBoundaries (AppendSource BinderSource Domains Equation Cell lowerer lowerer_exact)
open SignatureLexicalBoundaryLowering (HeadNames joinedHeader freshFit)
open SignatureLexicalGuardCertification (Trace Declaration)
open SignatureDeclarationTelescope (Telescope)

universe m u v

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
set_option hygiene false in
local notation "Binder" => BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := Token)

variable (constructor : Written SortLabel VarLabel Token PEmpty)

/-- A declaration's local name is canonical. The precise source
declaration supplies all external branch keys. Distinct declarations
are qualified later by their checked trace position. -/
def singletonTable : Table SortLabel VarLabel Token PUnit PUnit :=
  ⟨⟨fun _ _ => True, fun _ => some PUnit.unit, fun _ root => by cases root; simp⟩,
    fun _ => constructor⟩

variable (earlier : Stage) (header : Table.Checked sorts (singletonTable constructor))

set_option hygiene false in
local notation "Fresh" => singletonTable constructor
set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header

/-- Local clauses are checked against the generated header. They
cannot replace its constructor, retained arity or external readers. -/
structure Clauses where
  registry : HeadResolution.Registry (Joined).interleaved
  heads : HeadNames (Joined) registry
  arguments : ∀ op : (Fresh).RawOperation,
    Domains (Joined) registry (freshFit earlier (Fresh) header op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation (Joined) registry i d
  Identity : Type m
  identity : Identity → Cell (Joined) registry

def Clauses.appendSource (clauses : Clauses constructor earlier header) : AppendSource earlier :=
  ⟨PUnit, PUnit, Fresh, header, clauses.registry, clauses.heads, clauses.arguments,
    clauses.IndexLaw, clauses.index, clauses.Identity, clauses.identity⟩

abbrev Builder :=
  ∀ (Γ : Context.{u}), Locals Γ → TypeForm Γ → (earlier : Stage) →
    (header : Table.Checked sorts (Fresh)) → Option (Clauses constructor earlier header)

/-- Run the native header checker on the generated table before asking
for the symbolic domain and boundary clauses at the reached scope. -/
def generatedBinder (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) constructor) : Binder :=
  fun Γ locals formed earlier =>
    (Table.check sorts (Fresh) Assembly.classical).bind fun header =>
      (build Γ locals formed earlier header).map (Clauses.appendSource constructor earlier header)

theorem generatedBinder_exact (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) constructor)
    (Γ : Context.{u}) (locals : Locals Γ) (formed : TypeForm Γ) (earlier : Stage)
    (source : AppendSource earlier) :
    generatedBinder constructor build Γ locals formed earlier = some source ↔
      ∃ header, Table.check sorts (singletonTable constructor) Assembly.classical = some header ∧
        ∃ clauses, build Γ locals formed earlier header = some clauses ∧
          clauses.appendSource constructor earlier header = source := by
  unfold generatedBinder
  rw [Option.bind_eq_some_iff]
  exact exists_congr fun header => and_congr_right fun _ => Option.map_eq_some_iff

structure RootReading {earlier : Stage} (request : AdaptiveSequential.Request earlier) where
  label : request.Label
  root : request.Root
  declaration : request.table.declare root = constructor
  registered : request.table.names.lookup label = some root

variable {TermSyntax : Type v} {lexical : TypeHost.{u,v} TermSyntax}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : Stage}
  {written : List (Declaration TermSyntax Binder)} {telescope : Telescope Locals Γ}
  (trace : Trace lexical lowerer Γ locals seed written telescope terminal)
  (position : Fin written.length)

set_option hygiene false in
local notation "Selected" => trace.entry position

/-- Recover actual registration from the compiler's returned request.
A written generated binder can be inspected after successful lowering,
with no supplied table alignment or registration equation. -/
theorem root_of_generated
    (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) constructor)
    (origin : written[position].binder = generatedBinder constructor build) :
    Nonempty (RootReading constructor (Selected).request) := by
  obtain ⟨source, read, accepted, same⟩ := lowerer_exact.mp (Selected).lowered
  change written[position].binder (Selected).context (Selected).locals (Selected).formed (Selected).earlier = some source at read
  rw [origin] at read
  unfold generatedBinder at read

  obtain ⟨header, _, produced⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨clauses, _, sourceEq⟩ := Option.map_eq_some_iff.mp produced
  subst source
  have root : RootReading constructor accepted.request := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  exact ⟨same ▸ root⟩

def selectedRoot (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) constructor)
    (origin : written[position].binder = generatedBinder constructor build) :
    RootReading constructor (Selected).request :=
  Classical.choice (root_of_generated constructor trace position build origin)

section Atlas

open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (Profiles Choices ReadsChoice terminalAt)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint Result annotationAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CodeRef)
open SignatureSurface (Term)
open SignatureKaposiKovacsAtlasNamedCalls (Forwarded forwardChecked)

set_option hygiene false in
local notation "AtlasToken" => ULift.{m,0} Nat
set_option hygiene false in
local notation "AtlasStage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := AtlasToken) C sorts sortEq
set_option hygiene false in
local notation "AtlasBinder" => BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := AtlasToken)

variable {TermSyntax : Type v} {lexical : TypeHost.{u,v} TermSyntax}
  {Γ : Context.{u}} {locals : Locals Γ} {seed terminal : AtlasStage}
  {written : List (Declaration TermSyntax AtlasBinder)} {telescope : Telescope Locals Γ}
  (trace : Trace lexical lowerer Γ locals seed written telescope terminal)
  (position : Fin written.length)
  {native : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {rawType : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe native scope rawType formed} {chart : Map B scope.base}
  (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart PEmpty)

set_option hygiene false in
local notation "Generated" => profiles.constructorType.generate

variable (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) (Generated))
  (origin : written[position].binder = generatedBinder (Generated) build)

set_option hygiene false in
local notation "Root" => selectedRoot (Generated) trace position build origin
set_option hygiene false in
local notation "Forward" tokens:arg choice:arg =>
  Forwarded trace position (Root).label (Root).root profiles (Root).declaration tokens choice

/-- The actual atlas lookup at this trace position uses the root
recovered from the successful generated binder. -/
def forwardGenerated (tokens : List Nat) :
    Option ((choice : Choices.{u,m} recipe chart) × Forward tokens choice) :=
  SignatureKaposiKovacsAtlasNamedCalls.forwardTape trace position (Root).label (Root).root
    profiles (Root).declaration (Root).registered tokens

/-- A native checked tape provides the actual forwarded call, with
no supplied alignment or name registration. -/
theorem forwardGenerated_replays (tokens : List Nat) (choice : Choices.{u,m} recipe chart)
    (checked : ReadsChoice recipe chart tokens choice) :
    forwardGenerated trace position profiles build origin tokens =
      some ⟨choice, forwardChecked trace position (Root).label (Root).root profiles
        (Root).declaration (Root).registered tokens choice checked⟩ :=
  SignatureKaposiKovacsAtlasNamedCalls.forward_tape_replays trace position (Root).label (Root).root
    profiles (Root).declaration (Root).registered tokens choice checked

/-- Each signed face of each visible identity layer comes from the
actual native annotation in the selected original branch. The same
forwarded record retains every typed argument slot. -/
theorem forwarded_faces {tokens : List Nat} {choice : Choices.{u,m} recipe chart}
    (selected : Forward tokens choice)
    (layer : Fin (profiles.constructorType.resultAt (profiles.encodeChoice choice)).identityDepth) :
    let result := terminalAt recipe chart choice
    let cell := profiles.constructorType.resultAt (profiles.encodeChoice choice)
    ∃ (written : RawTerm) (code : Term result.scope.total russellUniverse.{u})
      (classify : Nat → Option (CodeRef SortLabel VarLabel)),
      result.written = .decode written ∧ result.type = .decoded code ∧
      Result native result.scope classify written code cell ∧
      ∀ side, ∃ (annotation : RawTerm) (domain : Term result.scope.total russellUniverse.{u}),
        annotationAt written layer.val = some annotation ∧ RawTerm.code native result.scope annotation = some domain ∧
          Nonempty (Endpoint native result.scope (cell.endpointAt layer side) domain) := by
  obtain ⟨written, code, classify, source, formed, result⟩ := selected.result
  exact ⟨written, code, classify, source, formed, result, fun side => result.endpoint layer side⟩


end Atlas

section NativeCertificate

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalAtlas (Profiles)
open SignatureKaposiKovacsConstructorTelescopeBridge (Certificate Constructor)
open SignatureKaposiKovacsAtlasNamedCalls (originalRecipe tracePosition)

set_option hygiene false in
local notation "NativeConstructor" => Constructor (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := ULift.{m,0} Nat)
set_option hygiene false in
local notation "NativeStage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) C sorts sortEq

variable {TermSyntax : Type v} {native : Host.{u}} {lexical : TypeHost.{u,v} TermSyntax}
  {translate : RawTerm → TermSyntax} {start finish : Scope.{u}} {seed terminal : NativeStage}
  {written : List NativeConstructor}
  (accepted : Certificate native lexical translate start seed written finish terminal)
  (position : Fin written.length)
  {B : Context.{u}} {chart : Map B (accepted.sample position).scope.base}
  (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) (originalRecipe accepted position) chart PEmpty)
  (build : Builder (C := C) (sorts := sorts) (sortEq := sortEq) profiles.constructorType.generate)
  (origin : written[position].binder = generatedBinder profiles.constructorType.generate build)

include origin in
private theorem lexicalBinder_origin :
    (written.map (Constructor.lexical translate))[tracePosition (translate := translate) position].binder =
      generatedBinder profiles.constructorType.generate build := by
  change ((written.map (Constructor.lexical translate))[position.val]'(by
    simpa only [List.length_map] using position.isLt)).binder = _
  rw [List.getElem_map]
  exact origin

/-- Use the recipe of the actual constructor-telescope sample and
forward its original external tape in the checked terminal header. -/
def forwardCertificate (tokens : List Nat) :=
  forwardGenerated accepted.trace (tracePosition (translate := translate) position) profiles build
    (lexicalBinder_origin accepted position profiles build origin) tokens

open SignatureKaposiKovacsExternalAtlas (Choices ReadsChoice)

/-- The checked constructor certificate runs the original host tape
and emits its proven terminal call. -/
theorem forwardCertificate_replays (tokens : List Nat)
    (choice : Choices.{u,m} (originalRecipe accepted position) chart)
    (checked : ReadsChoice (originalRecipe accepted position) chart tokens choice) :
    ∃ forwarded, forwardCertificate accepted position profiles build origin tokens = some ⟨choice, forwarded⟩ :=
  ⟨_, forwardGenerated_replays accepted.trace (tracePosition (translate := translate) position) profiles build
    (lexicalBinder_origin accepted position profiles build origin) tokens choice checked⟩


end NativeCertificate

end

end NatCubical.Glue.Sections.SignatureCheckedConstructorSources
