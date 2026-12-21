import CubicalSignatureOutputComputationAppend
import CubicalSignatureDynamicComputationSource

namespace NatCubical.Glue.Sections.SignatureOutputDeclarationAppend

open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureGeneratedDeclarationProgram (DeclarationAddress)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputInferredSites (Request ScopedReading inferDeclaration)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u v

noncomputable section

private def inferFamily {Index : Type m} {Entry : Index → Type v}
    (infer : ∀ position, Option (Entry position)) : Option (∀ position, Entry position) := by
  classical
  exact if ready : ∀ position, (infer position).isSome then
    some (fun position => (infer position).get (ready position)) else none

private theorem inferFamily_replay {Index : Type m} {Entry : Index → Type v}
    (infer : ∀ position, Option (Entry position)) (entries : ∀ position, Entry position)
    (checked : ∀ position, infer position = some (entries position)) : inferFamily infer = some entries := by
  classical
  unfold inferFamily
  rw [dite_eq_left (fun position => Option.isSome_of_eq_some (checked position))]
  exact congrArg some (funext fun position => Option.get_of_eq_some _ (checked position))

private theorem inferFamily_exact {Index : Type m} {Entry : Index → Type v}
    (infer : ∀ position, Option (Entry position)) {entries : ∀ position, Entry position}
    (checked : inferFamily infer = some entries) (position : Index) : infer position = some (entries position) := by
  classical
  unfold inferFamily at checked
  split at checked
  · obtain rfl := Option.some.inj checked
    exact (Option.some_get _).symm
  · cases checked

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

set_option hygiene false in
local notation "Scoped" => ScopedReading (external := external) (full := full) (supplier := supplier) (output := output)

/-- Each selected computation is identified by its declaration address
    and its original path inside that declaration's term. -/
structure Location (written : List (SignatureLargeFormations.Raw Raw)) where
  root : Raw
  declaration : DeclarationAddress written root
  source : Occurrence registry
  position : Position root source.raw

variable {written : List (SignatureLargeFormations.Raw Raw)} (initial : State.{u} Value) {Index : Type m}
  (locations : Index → Location current (registry := registry) written)

section AbstractRequests

variable (requests : ∀ position (located : Scoped (locations position).source),
    Request sorts current.carrier VarLabel located.1 located.2)

abbrev Inferred (position : Index) :=
  Σ located : Scoped (locations position).source, (requests position located).Checked

def inferAt (position : Index) : Option (Inferred current locations requests position) :=
  inferDeclaration initial (locations position).declaration (locations position).position (requests position)

abbrev Profiles := ∀ position, Inferred current locations requests position

def inferAll : Option (Profiles current locations requests) :=
  inferFamily (inferAt current initial locations requests)

theorem inferAll_replay (profiles : Profiles current locations requests)
    (checked : ∀ position, inferAt current initial locations requests position = some (profiles position)) :
    inferAll current initial locations requests = some profiles :=
  inferFamily_replay _ profiles checked

theorem inferAll_exact {profiles : Profiles current locations requests}
    (checked : inferAll current initial locations requests = some profiles) (position : Index) :
    inferAt current initial locations requests position = some (profiles position) :=
  inferFamily_exact _ checked position

def sites (profiles : Profiles current locations requests) : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry :=
  fun position => (profiles position).2.site

variable (provides : ∀ position (located : Scoped (locations position).source),
  (requests position located).ProvidesInputs)

abbrev runtime (profiles : Profiles current locations requests) :=
  SignatureOutputComputationAppend.runtimeOfInferred (fun position => (profiles position).1.1)
    (fun position => (profiles position).1.2) (fun position => requests position (profiles position).1)
    (fun position => (profiles position).2) (fun position => provides position (profiles position).1)

variable (guards : ∀ profiles : Profiles current locations requests,
  Additions (J := J) current.stage.table (Allocated.table (Token := Token) (sites current locations requests profiles)))

set_option hygiene false in
local notation "Declare" => SignatureCompleteSignature.elaborate Host initial.context initial.locals written

/-- The accepted append retains the exact declaration telescope, every
    inferred source profile, and the guard-checked next computation stage. -/
structure Accepted where
  telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context
  declared : Declare = some telescope
  profiles : Profiles current locations requests
  inferred : inferAll current initial locations requests = some profiles
  installed : SignatureOutputComputationAppend.Installed (runtime current locations requests provides profiles) (guards profiles)

namespace Accepted

variable {current initial locations requests provides guards}
  (accepted : Accepted current initial locations requests provides guards)

def step : AdaptiveSequential.Step current.stage :=
  accepted.installed.step

theorem inference_replay (position : Index) :
    inferAt current initial locations requests position = some (accepted.profiles position) :=
  inferAll_exact current initial locations requests accepted.inferred position

theorem location_replay (position : Index) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supplier output initial
      (locations position).declaration (locations position).position = some (accepted.profiles position).1 :=
  (SignatureOutputInferredSites.inferDeclaration_eq_some_iff initial (locations position).declaration
    (locations position).position (requests position) (accepted.profiles position).2).mp (accepted.inference_replay position)

theorem readings_exact : accepted.installed.selected = fun position => (accepted.profiles position).1.2 :=
  funext fun position => (accepted.installed.selected position).unique _

end Accepted

def compile : Option (Accepted current initial locations requests provides guards) :=
  match (Declare).attach with
  | none => none
  | some declared =>
    match (inferAll current initial locations requests).attach with
    | none => none
    | some inferred =>
      (SignatureOutputComputationAppend.compile
        (runtime current locations requests provides inferred.val) (guards inferred.val)).map
        fun installed => ⟨declared.val, declared.property, inferred.val, inferred.property, installed⟩

theorem compile_replay (accepted : Accepted current initial locations requests provides guards) :
    compile current initial locations requests provides guards = some accepted := by
  rcases accepted with ⟨telescope, declared, profiles, inferred, installed⟩
  unfold compile
  rw [Option.attach_eq_some _ ⟨telescope, declared⟩]
  dsimp only
  rw [Option.attach_eq_some _ ⟨profiles, inferred⟩]
  dsimp only
  rw [SignatureOutputComputationAppend.compile_replay _ _ installed]
  rfl

theorem compile_iff : (compile current initial locations requests provides guards).isSome ↔
    (Declare).isSome ∧ ∃ profiles : Profiles current locations requests,
      (∀ position, inferAt current initial locations requests position = some (profiles position)) ∧
      ((Allocated.request (sites current locations requests profiles) current.stage (guards profiles)).admit).isSome := by
  constructor
  · intro found
    let accepted := (compile current initial locations requests provides guards).get found
    exact ⟨Option.isSome_of_eq_some accepted.declared, accepted.profiles,
      inferAll_exact current initial locations requests accepted.inferred,
      Option.isSome_of_eq_some ((Allocated.request _ _ _).admit_replay accepted.installed.evidence)⟩
  · rintro ⟨declared, profiles, inferred, admitted⟩
    have installed : (SignatureOutputComputationAppend.compile
        (runtime current locations requests provides profiles) (guards profiles)).isSome :=
      (SignatureOutputComputationAppend.compileInferred_iff _ _ _ _
        (fun position => provides position (profiles position).1) (guards profiles)).mpr admitted
    exact Option.isSome_of_eq_some (compile_replay current initial locations requests provides guards
      ⟨(Declare).get declared, (Option.some_get declared).symm, profiles,
        inferAll_replay current initial locations requests profiles inferred, Option.get _ installed⟩)

end AbstractRequests

namespace Exact

set_option hygiene false in
local notation "Locate" position:arg => SignatureOutputDeclarationScope.locateComputation registry environment external full
  supplier output initial (locations position).declaration (locations position).position

/-- A semantic request is required only for a reading returned by the
    original declaration locator at this particular selected address. -/
abbrev Located (position : Index) :=
  {located : Scoped (locations position).source // Locate position = some located}

set_option hygiene false in
local notation "Place" position:arg => Located current (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) initial locations position

theorem Located.unique {position : Index} (left right : Place position) : left = right :=
  Subtype.ext (Option.some.inj (left.property.symm.trans right.property))

def locateAt (position : Index) : Option (Place position) :=
  (Locate position).attach

theorem locateAt_replay {position : Index} (located : Place position) :
    locateAt current initial locations position = some located :=
  Option.attach_eq_some _ located

theorem located_of_checked (position : Index)
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    Nonempty (Place position) := by
  obtain ⟨located, reading, reached, _⟩ := SignatureOutputDeclarationScope.locateComputation_checked
    registry environment external full supplier output initial (locations position).declaration (locations position).position accepted
  exact ⟨⟨⟨located.scope, reading⟩, reached⟩⟩

variable (requests : ∀ position (located : Place position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)

abbrev Inferred (position : Index) :=
  Σ located : Place position, (requests position located).Checked

def inferAt (position : Index) : Option (Inferred current initial locations requests position) :=
  (locateAt current initial locations position).bind fun located =>
    (requests position located).infer.map fun checked => ⟨located, checked⟩

theorem inferAt_replay {position : Index} (inferred : Inferred current initial locations requests position) :
    inferAt current initial locations requests position = some inferred := by
  rcases inferred with ⟨located, checked⟩
  unfold inferAt
  rw [locateAt_replay current initial locations located, Option.bind_some, (requests position located).infer_replay checked]
  rfl

abbrev Profiles := ∀ position, Inferred current initial locations requests position

def inferAll : Option (Profiles current initial locations requests) :=
  inferFamily (inferAt current initial locations requests)

theorem inferAll_replay (profiles : Profiles current initial locations requests)
    (checked : ∀ position, inferAt current initial locations requests position = some (profiles position)) :
    inferAll current initial locations requests = some profiles :=
  inferFamily_replay _ profiles checked

theorem inferAll_of_profiles (profiles : Profiles current initial locations requests) :
    inferAll current initial locations requests = some profiles :=
  inferAll_replay current initial locations requests profiles
    (fun position => inferAt_replay current initial locations requests (profiles position))

theorem inferAll_exact {profiles : Profiles current initial locations requests}
    (checked : inferAll current initial locations requests = some profiles) (position : Index) :
    inferAt current initial locations requests position = some (profiles position) :=
  inferFamily_exact _ checked position

def sites (profiles : Profiles current initial locations requests) : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry :=
  fun position => (profiles position).2.site

variable (provides : ∀ position (located : Place position), (requests position located).ProvidesInputs)

abbrev runtime (profiles : Profiles current initial locations requests) :=
  SignatureOutputComputationAppend.runtimeOfInferred (fun position => (profiles position).1.val.1)
    (fun position => (profiles position).1.val.2) (fun position => requests position (profiles position).1)
    (fun position => (profiles position).2) (fun position => provides position (profiles position).1)

end Exact

end

end NatCubical.Glue.Sections.SignatureOutputDeclarationAppend
