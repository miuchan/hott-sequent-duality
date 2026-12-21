import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeInstalledCodeArityDescent

namespace NatCubical.Glue.Sections.SignatureNativeBatchedComputedCompilerReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeLocalizedPointSelection (Selection Named)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeInstalledUniverseSpines (Functions Operands Entry reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeInstalledCodeArityDescent (Replay ArgumentShape resolvedTerminal operand readOperand
  readOperand_complete readOperand_sound)
open SignatureNativeUniformArityDescent (ConstantOnFibres)
open SignatureNativeCodeJSpineArguments (Spine readOriginal)
open SignatureNativeBatchedCodeJApplication (Prepare plan shared payload)
open SignatureNativeJointApplicationPlan (Plan)
open SignatureNativeRawComputedJInstallation (Checked)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeAutomaticPointQueries (choices native computedOperand computedNamedLine computed_code_identity_head)
open SignatureNativeRawMemberSlotIdentityCompiler (State resolver readAtState readMemberAtState guardCertificateAt)
open SignatureNativeComputedEndpointIdentityReads (line)
open SignatureNativeRawTapeCompiler (Head readHead compile compile_after_head accepted)

universe u

noncomputable section

section Replay

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {selection : Selection site} {functions : Functions host site} {operands : Operands host site}
  {source : RawTerm} {arguments : List (Cut selection.resolution.toArgument)}

/-- The resolved original application records its literal address,
    argument order, stored program, and its exact strict specialization.
    The original reader determines all of these fields uniquely. -/
theorem replay_unique (first next : Replay selection functions operands source arguments) : first = next := by
  rcases first with ⟨slot, written, before, ordered, entry, installed, entered, consumed⟩
  rcases next with ⟨slot', written', after, ordered', entry', installed', entered', consumed'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (before.symm.trans after))
  have exactEntry := Option.some.inj (installed.symm.trans installed')
  cases exactEntry
  have exactArguments := Option.some.inj (consumed.symm.trans consumed')
  cases exactArguments
  rfl

/-- In addition to existence, the actual reader returns the particular
    native certificate built by descending the uniquely reached program. -/
theorem operand_replays
    {found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source}
    (checked : SignatureNativeResolvedInstalledCode.readWithCuts selection functions operands source arguments = some found)
    (replay : Replay selection functions operands source arguments)
    (terminal : found.native = resolvedTerminal selection replay.entry.program replay.entry.route replay.entered)
    (constant : ConstantOnFibres selection.resolution.toArgument replay.entered) :
    readOperand selection functions operands source arguments =
      some (operand selection replay.entry.program replay.entry.route replay.entered constant found terminal) := by
  obtain ⟨picked, read⟩ := Option.isSome_iff_exists.mp
    (readOperand_complete selection functions operands source arguments checked replay terminal constant)
  obtain ⟨localized, sourceRead, actual, terminal', constant', name⟩ :=
    readOperand_sound selection functions operands source arguments read
  have one := Option.some.inj (sourceRead.symm.trans checked)
  cases one
  have two := replay_unique actual replay
  cases two
  exact read.trans (congrArg some name)

end Replay

section Batched

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (prepare : Prepare host site) (functions : Functions host site) (operands : Operands host site)
  {source : RawTerm} (spine : Spine host scope source)

abbrev planAt := plan prepare spine.plan
abbrev joint := shared (planAt prepare spine).components
abbrev cutsAt := (planAt prepare spine).cuts (payload (planAt prepare spine).components)

variable {entry : Entry host site}
  (entered : Morphism (joint prepare spine).resolution.arity (ArgumentShape entry.program entry.route))
  {code : Term scope.total russellUniverse.{u}}
  (checked : RawTerm.code host scope source = some code)
  (named : Named (joint prepare spine)
    (resolvedTerminal (joint prepare spine) entry.program entry.route entered).endpoint code)
  (constant : ConstantOnFibres (joint prepare spine).resolution.toArgument entered)

/-- The exact terminal family and the exact source code are read
    together before applying strict descent to the actual argument map. -/
def batchedEndpoint : Checked host site source :=
  operand (joint prepare spine) entry.program entry.route entered constant
    ⟨resolvedTerminal (joint prepare spine) entry.program entry.route entered, code, checked, named⟩ rfl

/-- The genuine batched reader returns the original-arity endpoint
    with precisely the certificate from this checked installed replay. -/
theorem batched_replays
    (recognized : readOriginal host scope source = some spine)
    (nonempty : (planAt prepare spine).components.isEmpty = false)
    (stored : functions.atAddress spine.address = some entry)
    (specialized : specialize (joint prepare spine).resolution.toArgument
      (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates) operands
      entry.program.steps (initialCursor entry.program entry.route entry.base) (cutsAt prepare spine) = some entered) :
    SignatureNativeInstalledCodeArityDescent.readBatched prepare functions operands source =
      some (batchedEndpoint prepare spine entered checked named constant) := by
  let replay : Replay (joint prepare spine) functions operands source (cutsAt prepare spine) :=
    ⟨spine.address, spine.operands, spine.parsed, Plan.cuts_written _ _, entry, stored, entered, specialized⟩
  have old := replay.reads (joint prepare spine) functions operands source (cutsAt prepare spine) checked named
  simp only [SignatureNativeInstalledCodeArityDescent.readBatched, recognized, Option.bind_some,
    nonempty, Bool.false_eq_true, ite_false]
  exact operand_replays old replay rfl constant

end Batched

section Compiler

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))
  (state : State host site)

local notation "Reader" => native (B := B) converts external applications identity
local notation "Original" => resolver (choices B host) converts external applications identity

abbrev preparation : Prepare host site := SignatureNativeBatchedComputedIdentity.prepare (choices B host) converts external applications identity state
abbrev retainedMembers := readMemberAtState (choices B host) converts external applications state

/-- Read the exact batched packet from the real compiler state, using the
    original default proof, motive, and installed function tables. -/
theorem state_batched_replays {source : RawTerm} (spine : Spine host scope source)
    (recognized : readOriginal host scope source = some spine)
    (nonempty : (planAt (preparation converts external applications identity state) spine).components.isEmpty = false)
    {entry : Entry host site} (stored : state.universeSpines.atAddress spine.address = some entry)
    {entered : Morphism (joint (preparation converts external applications identity state) spine).resolution.arity
      (ArgumentShape entry.program entry.route)}
    (specialized : specialize (joint (preparation converts external applications identity state) spine).resolution.toArgument
      (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates)
      (retainedMembers converts external applications state) entry.program.steps
      (initialCursor entry.program entry.route entry.base)
      (cutsAt (preparation converts external applications identity state) spine) = some entered)
    {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope source = some code)
    (named : Named (joint (preparation converts external applications identity state) spine)
      (resolvedTerminal (joint (preparation converts external applications identity state) spine)
        entry.program entry.route entered).endpoint code)
    (constant : ConstantOnFibres (joint (preparation converts external applications identity state) spine).resolution.toArgument entered) :
    SignatureNativeBatchedComputedIdentity.readOperand (choices B host) converts external applications identity state source =
      some (batchedEndpoint (preparation converts external applications identity state) spine entered checked named constant) :=
  batched_replays (preparation converts external applications identity state) state.universeSpines
    (retainedMembers converts external applications state) spine entered checked named constant
    recognized nonempty stored specialized

/-- Earlier readers retain priority; if those reads miss, the actual
    computed-operand branch returns the batched packet, unchanged. -/
theorem computed_batched_reads {source : RawTerm} {found : Checked host site source}
    (noRetained : readAtState (choices B host) converts external applications state source = none)
    (noIndex : SignatureNativeComputedEndpointIdentityReads.readOperand host site source = none)
    (batched : SignatureNativeBatchedComputedIdentity.readOperand (choices B host)
      converts external applications identity state source = some found) :
    computedOperand converts external applications identity state source = some found := by
  simp only [computedOperand, noRetained, Option.bind_none, Option.orElse_none, noIndex, batched, Option.orElse_some]

theorem computed_retained_reads {source : RawTerm} {retained : Read host site source}
    {certificate : FibreCertificate (P := P) retained.tree.evaluate.endpoint (retained.tree.motions retained.leaves)}
    (reads : readAtState (choices B host) converts external applications state source = some retained)
    (named : guardCertificateAt (choices B host) converts external applications state retained = some certificate) :
    computedOperand converts external applications identity state source = some ⟨retained, certificate⟩ := by
  simp only [computedOperand, reads, Option.bind_some, named, Option.map_some, Option.orElse_some]

/-- A truly computed batched endpoint and a retained earlier lexical slot
    form one default named code identity. The two native endpoint
    certificates are kept independently in the selected head. -/
theorem mixed_head {first : RawTerm} {slot : Nat} {lower : Checked host site first}
    {upper : Read host site (.variable slot)}
    {upperCertificate : FibreCertificate (P := P) upper.tree.evaluate.endpoint (upper.tree.motions upper.leaves)}
    (noOrdinary : (Original).codeLine state first (.variable slot) = none)
    (noNamed : (Original).namedLine state first (.variable slot) = none)
    (noRetained : readAtState (choices B host) converts external applications state first = none)
    (noIndex : SignatureNativeComputedEndpointIdentityReads.readOperand host site first = none)
    (batch : SignatureNativeBatchedComputedIdentity.readOperand (choices B host)
      converts external applications identity state first = some lower)
    (retained : readAtState (choices B host) converts external applications state (.variable slot) = some upper)
    (named : guardCertificateAt (choices B host) converts external applications state upper = some upperCertificate) :
    readHead Reader state (.codeIdentity first (.variable slot)) =
      some (.namedCodeLine (line lower ⟨upper, upperCertificate⟩)) := by
  have noEarlyLine : SignatureNativeComputedEndpointIdentityReads.readLine host site first (.variable slot) = none := by
    simp only [SignatureNativeComputedEndpointIdentityReads.readLine, noIndex, Option.bind_eq_bind, Option.bind_none]
  have a := computed_batched_reads converts external applications identity state noRetained noIndex batch
  have b := computed_retained_reads converts external applications identity state retained named
  apply computed_code_identity_head converts external applications identity state noOrdinary noNamed
  simp only [computedNamedLine, noEarlyLine, Option.orElse_none, a, b, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The selected mixed line installs via the actual native compiler and
    checks the unmodified following universe in its returned scope. -/
theorem mixed_compiles {first : RawTerm} {slot : Nat} {lower : Checked host site first}
    {upper : Read host site (.variable slot)}
    {upperCertificate : FibreCertificate (P := P) upper.tree.evaluate.endpoint (upper.tree.motions upper.leaves)}
    (noOrdinary : (Original).codeLine state first (.variable slot) = none)
    (noNamed : (Original).namedLine state first (.variable slot) = none)
    (noRetained : readAtState (choices B host) converts external applications state first = none)
    (noIndex : SignatureNativeComputedEndpointIdentityReads.readOperand host site first = none)
    (batch : SignatureNativeBatchedComputedIdentity.readOperand (choices B host)
      converts external applications identity state first = some lower)
    (retained : readAtState (choices B host) converts external applications state (.variable slot) = some upper)
    (named : guardCertificateAt (choices B host) converts external applications state upper = some upperCertificate) :
    ∃ result, compile Reader site state [.codeIdentity first (.variable slot), .typeUniverse] = some result ∧
      checkSignature host scope [.codeIdentity first (.variable slot), .typeUniverse] = some result.finalScope := by
  have head := mixed_head converts external applications identity state noOrdinary noNamed noRetained noIndex batch retained named
  have compiled : (compile Reader site state [.codeIdentity first (.variable slot), .typeUniverse]).isSome := by
    rw [compile_after_head Reader state head [.typeUniverse]]
    rfl
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp compiled
  exact ⟨result, found, accepted Reader result⟩

end Compiler

end
end NatCubical.Glue.Sections.SignatureNativeBatchedComputedCompilerReplay
