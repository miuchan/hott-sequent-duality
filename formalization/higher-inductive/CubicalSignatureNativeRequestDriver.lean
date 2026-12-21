import CubicalSignatureOutputLocatedMethodDriver

namespace NatCubical.Glue.Sections.SignatureNativeRequestDriver

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay Profiles inferAll inferAll_of_profiles)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputGeneratedGuardDriver (Reification)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureOutputLocatedMethodDriver (AcceptedWithNumbering compileWithLocatedMethods
  compileWithLocatedMethods_replay_numbered)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations

/-- A local reader supplies a request and licenses its actual input reads at the located term. -/
structure Packet (position : Index) (located : Place position) where
  request : Request sorts current.carrier VarLabel located.val.1 located.val.2
  provides : request.ProvidesInputs

abbrev Reader := ∀ position (located : Place position), Option (Packet current initial locations position located)

variable (read : Reader (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations)

/-- Successful location, request selection and native inference at the same written address. -/
structure Inferred (position : Index) where
  located : Place position
  packet : Packet current initial locations position located
  selected : read position located = some packet
  checked : packet.request.Checked

def inferAt (position : Index) : Option (Inferred current initial locations read position) :=
  (locateAt current initial locations position).bind fun located =>
    (read position located).attach.bind fun selected =>
      selected.val.request.infer.map fun checked => ⟨located, selected.val, selected.property, checked⟩

theorem inferAt_replay {position : Index} (found : Inferred current initial locations read position) :
    inferAt current initial locations read position = some found := by
  rcases found with ⟨located, packet, selected, checked⟩
  unfold inferAt
  rw [locateAt_replay current initial locations located, Option.bind_some,
    Option.attach_eq_some _ ⟨packet, selected⟩, Option.bind_some, packet.request.infer_replay checked]
  rfl

theorem inferAt_presence (position : Index) :
    (inferAt current initial locations read position).isSome ↔
    ∃ (located : Place position) (packet : Packet current initial locations position located),
      read position located = some packet ∧ packet.request.infer.isSome := by
  constructor
  · intro ready
    let found := (inferAt current initial locations read position).get ready
    exact ⟨found.located, found.packet, found.selected,
      Option.isSome_of_eq_some (found.packet.request.infer_replay found.checked)⟩
  · rintro ⟨located, packet, selected, ready⟩
    exact Option.isSome_of_eq_some (inferAt_replay current initial locations read
      ⟨located, packet, selected, packet.request.infer.get ready⟩)

abbrev Ready := ∀ position, Inferred current initial locations read position

namespace Ready

variable {current initial locations read}
  (ready : Ready current initial locations read)

def packetAt (position : Index) (located : Place position) : Packet current initial locations position located :=
  Located.unique current initial locations (ready position).located located ▸ (ready position).packet

theorem selected (position : Index) (located : Place position) :
    read position located = some (ready.packetAt position located) := by
  obtain rfl := Located.unique current initial locations (ready position).located located
  exact (ready position).selected

abbrev requests (position : Index) (located : Place position) := (ready.packetAt position located).request

theorem provides (position : Index) (located : Place position) : (ready.requests position located).ProvidesInputs :=
  (ready.packetAt position located).provides

def profiles : Profiles current initial locations ready.requests :=
  fun position => ⟨(ready position).located, (ready position).checked⟩

theorem native_inferAll : inferAll current initial locations ready.requests = some ready.profiles :=
  inferAll_of_profiles current initial locations ready.requests ready.profiles

end Ready

/-- Supply the ordinary driver's family only if every selected site accepted its original read.
    There is no default request for a rejected site. -/
def prepare : Option (Ready current initial locations read) := by
  classical
  exact if checked : ∀ position, (inferAt current initial locations read position).isSome then
    some (fun position => (inferAt current initial locations read position).get (checked position)) else none

theorem prepare_presence : (prepare current initial locations read).isSome ↔
    ∀ position, (inferAt current initial locations read position).isSome := by
  classical
  unfold prepare
  split <;> simp_all

theorem prepare_replay (ready : Ready current initial locations read) :
    prepare current initial locations read = some ready := by
  classical
  unfold prepare
  rw [dite_eq_left (fun position => Option.isSome_of_eq_some
    (inferAt_replay current initial locations read (ready position)))]
  exact congrArg some (funext fun position => Option.get_of_eq_some _
    (inferAt_replay current initial locations read (ready position)))

variable (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)
  (reify : ∀ (ready : Ready current initial locations read) (profiles : Profiles current initial locations ready.requests),
    Reification current initial locations ready.requests profiles)
  (representations : ∀ (ready : Ready current initial locations read)
    (profiles : Profiles current initial locations ready.requests) position,
    Option (CapturesFor current initial locations ready.requests ready.provides printing registryExact profiles position))
  (finite : FiniteNumberingReader registry)

abbrev Accepted := (ready : Ready current initial locations read) ×
  AcceptedWithNumbering current initial locations ready.requests ready.provides printing registryExact
    (reify ready) (representations ready) finite

theorem Accepted.profiles_exact (found : Accepted current initial locations read printing registryExact reify representations finite) :
    found.2.profiles = found.1.profiles :=
  Option.some.inj (found.2.inferred.symm.trans found.1.native_inferAll)

/-- Run the public method compiler after preparing requests from the actual located computations. -/
def compile : Option (Accepted current initial locations read printing registryExact reify representations finite) :=
  (prepare current initial locations read).bind fun ready =>
    (compileWithLocatedMethods current initial locations ready.requests ready.provides printing registryExact
      (reify ready) (representations ready) (finite := finite)).map fun accepted => ⟨ready, accepted⟩

theorem compile_replay (found : Accepted current initial locations read printing registryExact reify representations finite) :
    compile current initial locations read printing registryExact reify representations finite = some found := by
  rcases found with ⟨ready, accepted⟩
  unfold compile
  rw [prepare_replay current initial locations read ready, Option.bind_some,
    compileWithLocatedMethods_replay_numbered current initial locations ready.requests ready.provides printing
      registryExact (reify ready) (representations ready) finite accepted]
  rfl

theorem compile_rejects_missing_site (position : Index)
    (missing : inferAt current initial locations read position = none) :
    compile current initial locations read printing registryExact reify representations finite = none := by
  have failed : prepare current initial locations read = none := by
    unfold prepare
    split
    · rename_i ready
      have checked := ready position
      rw [missing] at checked
      cases checked
    · rfl
  simp only [compile, failed, Option.bind_none]

end
end NatCubical.Glue.Sections.SignatureNativeRequestDriver
