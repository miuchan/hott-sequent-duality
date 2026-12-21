import CubicalSignatureNativeBatchedCodeJResolution
import CubicalSignatureNativeCodeJSpineArguments
import CubicalSignatureNativeJointApplicationPlan
import CubicalSignatureNativeLocalizedPointSelection
import CubicalSignatureNativeRawLocalizedCodeJInstalledProducer

namespace NatCubical.Glue.Sections.SignatureNativeBatchedCodeJApplication

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRawLocalizedCodeJPositive (Backend resultBase resultDisplay)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeRawLocalizedCodeJInstalledProducer (terminalRead)
open SignatureNativeInstalledUniverseSpines (Operand Functions Operands reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeCodeJSpineArguments (CheckedArgument CheckedArguments Spine readOriginal)
open SignatureNativeCommonArgumentSpine (Payload specialize)
open SignatureNativeBatchedCodeJResolution (Call joint select select_over supported)
open SignatureNativeJointApplicationPlan (Plan)
open SignatureNativeLocalizedPointSelection (Selection readAtCode readAtCode_replays)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

abbrev Prepare (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof),
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint)

private def prepend (prepare : Prepare host site) {operand : Operand} {rest : List Operand}
    (first : CheckedArgument host scope operand) (later : Plan (Call.source (host := host) (site := site)) rest) :
    Plan (Call.source (host := host) (site := site)) (operand :: rest) := by
  cases first with
  | ordinary operand => exact .ordinary operand later
  | @codeJ start motive method reached proof found =>
    exact match prepare found with
    | none => .ordinary (.positive (.codeJ start motive method reached proof)) later
    | some chosen => .localized ⟨start, motive, method, reached, proof, found, chosen.1, chosen.2⟩ later

/-- Prepare each checked literal at its original argument position.
    Other arguments are interpreted by the ordinary strict reader. -/
def plan (prepare : Prepare host site) : {operands : List Operand} → CheckedArguments host scope operands →
    Plan (Call.source (host := host) (site := site)) operands
  | _, .nil => .nil
  | _, .cons first rest => prepend prepare first (plan prepare rest)

theorem plan_ordinary (prepare : Prepare host site) (operand : Operand) {rest : List Operand}
    (later : CheckedArguments host scope rest) :
    plan prepare (.cons (.ordinary operand) later) = .ordinary operand (plan prepare later) := rfl

theorem plan_prepared (prepare : Prepare host site) {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof)
    {chosen : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (ready : prepare found = some chosen) {rest : List Operand} (later : CheckedArguments host scope rest) :
    plan prepare (.cons (.codeJ found) later) =
      .localized ⟨start, motive, method, reached, proof, found, chosen.1, chosen.2⟩ (plan prepare later) := by
  simp only [plan, prepend, ready]

def shared (calls : List (Call host site)) : Selection site :=
  ⟨joint calls, supported calls, select calls, select_over calls⟩

def payload (calls : List (Call host site)) (position : Fin calls.length) :
    Payload (joint calls).toArgument :=
  let call := calls.get position
  ⟨resultDisplay call.found call.backend,
    reindexMotions call.backend.motiveRead.endpoint (resultBase call.found call.backend) call.backend.motion,
    SignatureNativeBatchedCodeJResolution.read calls position,
    SignatureNativeBatchedCodeJResolution.read_argument calls position⟩

private theorem code_evaluates {source : RawTerm} (spine : Spine host scope source) :
    RawTerm.code host scope source = spine.evaluate.bind Host.asCode := by
  change (RawTerm.elaborate host scope source).bind Host.asCode = _
  rw [spine.elaborates]

/-- Consume the original complete installed opening on the joint
    resolution, then check its selected fibre against the original code. -/
def readSpine (functions : Functions host site) (operands : Operands host site)
    {source : RawTerm} (spine : Spine host scope source)
    (selected : Plan (Call.source (host := host) (site := site)) spine.operands) :
    Option (ResolvedEndpoint host site source) :=
  if selected.components.isEmpty then none else
    (functions.atAddress spine.address).bind fun entry =>
      let common := shared selected.components
      let restriction := reachedRestriction entry.program entry.route
      let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
      (specialize common.resolution.toArgument restriction coordinates operands entry.program.steps
        (initialCursor entry.program entry.route entry.base) (selected.cuts (payload selected.components))).bind fun entered =>
        let terminal := terminalRead entry.program entry.route entered common.supported
        ((spine.evaluate.bind Host.asCode).attach).bind fun code =>
          readAtCode common terminal.endpoint terminal.motion terminal.certificate
            ((code_evaluates spine).trans code.property)

/-- Replay the exact installed result from the original spine, the
    checked common opening and the selected final lexical classifier. -/
theorem readSpine_replays (functions : Functions host site) (operands : Operands host site)
    {source : RawTerm} (spine : Spine host scope source)
    (selected : Plan (Call.source (host := host) (site := site)) spine.operands)
    (nonempty : selected.components.isEmpty = false)
    {entry : SignatureNativeInstalledUniverseSpines.Entry host site}
    (stored : functions.atAddress spine.address = some entry)
    {entered : SignatureNativePrefixExpressions.Morphism (joint selected.components).arity
      ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (specialized : specialize (joint selected.components).toArgument
      (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates)
      operands entry.program.steps (initialCursor entry.program entry.route entry.base)
      (selected.cuts (payload selected.components)) = some entered)
    {code : Term scope.total russellUniverse.{u}} (accepted : spine.evaluate.bind Host.asCode = some code)
    (named :
      let terminal := terminalRead entry.program entry.route entered (supported selected.components)
      SignatureNativeLocalizedPointSelection.Named (shared selected.components) terminal.endpoint code) :
    let terminal := terminalRead entry.program entry.route entered (supported selected.components)
    let common := shared selected.components
    readSpine functions operands spine selected =
      some (SignatureNativeLocalizedDecodedPoint.resolved
        (SignatureNativeLocalizedPointSelection.checked common terminal.endpoint terminal.motion
          terminal.certificate ((code_evaluates spine).trans accepted) named)) := by
  classical
  simp only [readSpine, nonempty, Bool.false_eq_true, ite_false, stored, Option.bind_some, shared, specialized,
    Option.attach_eq_some _ ⟨code, accepted⟩]
  exact readAtCode_replays _ _ _ _ ((code_evaluates spine).trans accepted) named

def query (prepare : Prepare host site) (functions : Functions host site) (operands : Operands host site) (source : RawTerm) :
    Option (ResolvedEndpoint host site source) :=
  (readOriginal host scope source).bind fun spine => readSpine functions operands spine (plan prepare spine.plan)

theorem planned_cuts {operands : List Operand} (prepare : Prepare host site)
    (checked : CheckedArguments host scope operands) :
    let selected := plan prepare checked
    (selected.cuts (payload selected.components)).map
      (SignatureNativeCommonArgumentSpine.Cut.operand (joint selected.components).toArgument) = operands :=
  Plan.cuts_written _ _

end
end NatCubical.Glue.Sections.SignatureNativeBatchedCodeJApplication
