import CubicalSignatureNativeUniformArityDescent
import CubicalSignatureNativeResolvedInstalledCode
import CubicalSignatureNativeBatchedCodeJApplication
import CubicalSignatureNativeComputedEndpointIdentityReads

namespace NatCubical.Glue.Sections.SignatureNativeInstalledCodeArityDescent

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawComputedJInstallation (Checked)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeInstalledUniverseSpines (Program reachedRestriction Functions Entry Operands Operand parse)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeRawLocalizedCodeJInstalledProducer (terminalRead terminalRead_generic)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeResolvedInstalledCode (readTerminal readWithCuts)
open SignatureNativeUniformArityDescent (ConstantOnFibres descend descends)

universe u

noncomputable section

section Terminal

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}}
  {scope originScope : Scope.{u}} {site : Site P.paths scope} {origin : Site Q.paths originScope}
  {source : RawTerm} {written : RawType}
  (selection : Selection site) (program : Program host origin written) (route : Route program.head.bound site)

abbrev ArgumentShape := (reachedRestriction program route).shape program.terminal.input

variable (entered : Morphism selection.resolution.arity (ArgumentShape program route))
  (constant : ConstantOnFibres selection.resolution.toArgument entered)

abbrev originalArguments := descend selection.resolution entered constant

/-- The original installed terminal family, with its native matching,
    names and actual terminal fibres, is evaluated on the caller. -/
abbrev originalTerminal :=
  terminalRead program route (originalArguments selection program route entered constant)
    (P.generated_supported site.generated)

abbrev resolvedTerminal := terminalRead program route entered selection.supported

private theorem resolved_reads (X : P.models.Obj) :
    ((resolvedTerminal selection program route entered).endpoint.family X).classify =
      (selection.resolution.toArgument.map X).thenMap
        ((originalTerminal selection program route entered constant).endpoint.family X).classify := by
  let ordinary := originalArguments selection program route entered constant
  let project := selection.resolution.toArgument
  have first := terminalRead_generic program route (project.thenMap ordinary) selection.supported X
  have after := terminalRead_generic program route ordinary (P.generated_supported site.generated) X
  have assembled :
      ((terminalRead program route (project.thenMap ordinary) selection.supported).endpoint.family X).classify =
        (project.map X).thenMap ((originalTerminal selection program route entered constant).endpoint.family X).classify :=
    first.trans (congrArg (project.map X).thenMap after).symm
  exact (congrArg
    (fun move => ((terminalRead program route move selection.supported).endpoint.family X).classify)
    (descends selection.resolution entered constant).symm).trans assembled

variable (found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source)
  (actual : found.native = resolvedTerminal selection program route entered)

include actual in
/-- Reading the original terminal classifier agrees with the written
    code regardless of the objectwise choices used to observe the roof. -/
theorem original_reads (X : P.models.Obj) :
    ((originalTerminal selection program route entered constant).endpoint.family X).classify =
      (site.chart X).thenMap found.code.name := by
  have named := found.observes X
  rw [actual] at named
  exact (congrArg (fun q => q.thenMap
      ((originalTerminal selection program route entered constant).endpoint.family X).classify)
    (selection.over X)).symm.trans
      ((congrArg (selection.select X).thenMap (resolved_reads selection program route entered constant X).symm).trans
        ((classify_reindex _ _).symm.trans named))

private def meaning : Meaning host site source :=
  ⟨found.code, found.checked, Action.ofEndpoint site
    (originalTerminal selection program route entered constant).endpoint
    (original_reads selection program route entered constant found actual)⟩

theorem meaning_exact : (meaning selection program route entered constant found actual).endpoint =
    (originalTerminal selection program route entered constant).endpoint :=
  Action.ofEndpoint_exact site _ (original_reads selection program route entered constant found actual)

/-- A genuine installed computed output yields a checked original
    endpoint after strict descent of its terminal arguments. The old
    terminal installation computes the certificate; no carrier index
    match, independent chosen read, or certificate is supplied. -/
def operand : Checked host site source := by
  let terminal := originalTerminal selection program route entered constant
  let body := meaning selection program route entered constant found actual
  have same : body.endpoint = terminal.endpoint := meaning_exact selection program route entered constant found actual
  let moves : Motions body.endpoint := same.symm ▸ terminal.motion
  exact ⟨Read.known body moves, terminal.certificate.changeEndpoint same.symm⟩

theorem operand_reads :
    (operand selection program route entered constant found actual).1.tree.evaluate.endpoint =
      (originalTerminal selection program route entered constant).endpoint :=
  meaning_exact selection program route entered constant found actual

theorem operand_motion :
    HEq ((operand selection program route entered constant found actual).1.tree.motions
      (operand selection program route entered constant found actual).1.leaves)
      (originalTerminal selection program route entered constant).motion :=
  eqRec_heq _ _

theorem operand_code : (operand selection program route entered constant found actual).1.tree.evaluate.code = found.code := rfl

end Terminal

section Search

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

variable (selection : Selection site) (functions : Functions host site) (operands : Operands host site)
  (source : RawTerm) (arguments : List (Cut selection.resolution.toArgument))

/-- The actual installed program and its consumed argument spine,
    carrying the complete strict map that the original reader computed. -/
structure Replay where
  address : Nat
  original : List Operand
  parsed : parse source = some (address, original)
  ordered : arguments.map (·.operand) = original
  entry : Entry host site
  installed : functions.atAddress address = some entry
  entered : Morphism selection.resolution.arity (ArgumentShape entry.program entry.route)
  specialized : specialize selection.resolution.toArgument (reachedRestriction entry.program entry.route)
    (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
    (initialCursor entry.program entry.route entry.base) arguments = some entered

private theorem exact_terminal
    {native : SignatureNativeRawLocalizedCodeJInstalledProducer.TerminalRead selection.resolution.arity}
    {found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source}
    (checked : readTerminal selection native source = some found) : found.native = native := by
  unfold readTerminal at checked
  obtain ⟨read, _, chosen⟩ := Option.bind_eq_some_iff.mp checked
  split at chosen
  · cases Option.some.inj chosen
    rfl
  · cases chosen

/-- A successful original localized reader has actually evaluated this
    strict terminal-arity map and built this exact certified display. -/
theorem replay_exact {found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source}
    (checked : readWithCuts selection functions operands source arguments = some found) :
    ∃ replay : Replay selection functions operands source arguments,
      found.native = resolvedTerminal selection replay.entry.program replay.entry.route replay.entered := by
  classical
  unfold readWithCuts at checked
  obtain ⟨pair, parsed, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨slot, original⟩ := pair
  change (if ordered : arguments.map (·.operand) = original then
    (functions.atAddress slot).bind fun entry =>
      (specialize selection.resolution.toArgument (reachedRestriction entry.program entry.route)
        (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
        (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
          readTerminal selection (terminalRead entry.program entry.route entered selection.supported) source
    else none) = some found at checked
  by_cases ordered : arguments.map (·.operand) = original
  · rw [dite_eq_left ordered] at checked
    obtain ⟨entry, installed, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨entered, specialized, checked⟩ := Option.bind_eq_some_iff.mp checked
    exact ⟨⟨slot, original, parsed, ordered, entry, installed, entered, specialized⟩,
      exact_terminal selection source checked⟩
  · rw [dite_eq_right ordered] at checked
    cases checked

/-- Replay the old localized reader at these exact checked installed
    cuts. The new operand reader does not change their order. -/
theorem Replay.reads (replay : Replay selection functions operands source arguments)
    {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope source = some code)
    (name : SignatureNativeLocalizedPointSelection.Named selection
      (resolvedTerminal selection replay.entry.program replay.entry.route replay.entered).endpoint code) :
    readWithCuts selection functions operands source arguments =
      some ⟨resolvedTerminal selection replay.entry.program replay.entry.route replay.entered, code, checked, name⟩ := by
  classical
  simp only [readWithCuts, replay.parsed, Option.bind_some]
  rw [dite_eq_left replay.ordered, replay.installed, Option.bind_some, replay.specialized, Option.bind_some]
  exact SignatureNativeResolvedInstalledCode.readTerminal_replays selection ⟨_, code, checked, name⟩

private abbrev Descends (found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source) :=
  ∃ replay : Replay selection functions operands source arguments,
    found.native = resolvedTerminal selection replay.entry.program replay.entry.route replay.entered ∧
      ConstantOnFibres selection.resolution.toArgument replay.entered

/-- Use the existing installed-code reader, and admit its result as a
    candidate on the original scope exactly when its terminal arguments
    strictly descend through the selected resolution. -/
def readOperand : Option (Checked host site source) := by
  classical
  exact (readWithCuts selection functions operands source arguments).bind fun found =>
    if descent : Descends selection functions operands source arguments found then
      let replay := Classical.choose descent
      let cert := Classical.choose_spec descent
      some (operand selection replay.entry.program replay.entry.route replay.entered cert.2 found cert.1)
    else none

/-- The new search is complete for every successful original installed
    computation whose actual consumed arguments are constant on the
    original resolution fibres. -/
theorem readOperand_complete {found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source}
    (checked : readWithCuts selection functions operands source arguments = some found)
    (replay : Replay selection functions operands source arguments)
    (exactTerminal : found.native = resolvedTerminal selection replay.entry.program replay.entry.route replay.entered)
    (constant : ConstantOnFibres selection.resolution.toArgument replay.entered) :
    (readOperand selection functions operands source arguments).isSome := by
  classical
  have descends : Descends selection functions operands source arguments found :=
    ⟨replay, exactTerminal, constant⟩
  rw [readOperand, checked, Option.bind_some, dite_eq_left descends]
  rfl

/-- The only additional premise in the new route is descent of the
    actual strict terminal argument map. Every named hit is traced to
    a successful original localized read and that exact strict factor. -/
theorem readOperand_sound {found : Checked host site source}
    (selected : readOperand selection functions operands source arguments = some found) :
    ∃ localized : SignatureNativeResolvedInstalledCode.Read (host := host) selection source,
      readWithCuts selection functions operands source arguments = some localized ∧
      ∃ replay : Replay selection functions operands source arguments,
        ∃ exactTerminal : localized.native =
            resolvedTerminal selection replay.entry.program replay.entry.route replay.entered,
          ∃ constant : ConstantOnFibres selection.resolution.toArgument replay.entered,
            found = operand selection replay.entry.program replay.entry.route replay.entered constant localized exactTerminal := by
  classical
  unfold readOperand at selected
  obtain ⟨localized, nativeRead, selected⟩ := Option.bind_eq_some_iff.mp selected
  split at selected
  · rename_i agrees
    exact ⟨localized, nativeRead, Classical.choose agrees, (Classical.choose_spec agrees).1,
      (Classical.choose_spec agrees).2, (Option.some.inj selected).symm⟩
  · cases selected

end Search

section Batched

open SignatureNativeCodeJSpineArguments (Spine readOriginal)
open SignatureNativeBatchedCodeJApplication (Prepare plan shared payload)
open SignatureNativeJointApplicationPlan (Plan)
open SignatureNativeBatchedCodeJResolution (Call)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (prepare : Prepare host site) (functions : Functions host site) (operands : Operands host site)

private abbrev chosen {source : RawTerm} (spine : Spine host scope source) := plan prepare spine.plan
private abbrev common {source : RawTerm} (spine : Spine host scope source) := shared (chosen prepare spine).components
private abbrev cuts {source : RawTerm} (spine : Spine host scope source) :=
  (chosen prepare spine).cuts (payload (chosen prepare spine).components)

/-- Follow the genuine batched code-J reader on the original application.
    A selected checked code becomes an original-arity named endpoint
    when the actual terminal arguments descend. -/
def readBatched (source : RawTerm) : Option (Checked host site source) :=
  (readOriginal host scope source).bind fun spine =>
    if (chosen prepare spine).components.isEmpty then none
    else readOperand (common prepare spine) functions operands source (cuts prepare spine)

variable {source : RawTerm} (spine : Spine host scope source)

/-- A nonempty actual code-J plan computes a named endpoint when its
    terminal comparison passes and its strict terminal map is constant
    on the selected resolution fibres. -/
theorem readBatched_complete
    (recognized : readOriginal host scope source = some spine)
    (nonempty : (chosen prepare spine).components.isEmpty = false)
    {entry : Entry host site} (stored : functions.atAddress spine.address = some entry)
    {entered : Morphism (common prepare spine).resolution.arity (ArgumentShape entry.program entry.route)}
    (specialized : specialize (common prepare spine).resolution.toArgument (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
      (initialCursor entry.program entry.route entry.base) (cuts prepare spine) = some entered)
    {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope source = some code)
    (named : SignatureNativeLocalizedPointSelection.Named (common prepare spine)
      (resolvedTerminal (common prepare spine) entry.program entry.route entered).endpoint code)
    (constant : ConstantOnFibres (common prepare spine).resolution.toArgument entered) :
    (readBatched prepare functions operands source).isSome := by
  let replay : Replay (common prepare spine) functions operands source (cuts prepare spine) :=
    ⟨spine.address, spine.operands, spine.parsed, Plan.cuts_written _ _, entry, stored, entered, specialized⟩
  have old := replay.reads (common prepare spine) functions operands source (cuts prepare spine) checked named
  simp only [readBatched, recognized, Option.bind_some, nonempty, Bool.false_eq_true, ite_false]
  exact readOperand_complete (common prepare spine) functions operands source (cuts prepare spine) old replay rfl constant

end Batched

end
end NatCubical.Glue.Sections.SignatureNativeInstalledCodeArityDescent
