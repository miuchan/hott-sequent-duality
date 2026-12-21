import CubicalSignatureNativeSequentialArgumentSpine
import CubicalSignatureNativeRawLocalizedCodeJInstalledProducer
import CubicalSignatureNativeCodeJSpineArguments

namespace NatCubical.Glue.Sections.SignatureNativeSequentialInstalledProducer

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeInstalledUniverseSpines (Functions Entry Program Operands Operand parse reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeLocalizedPointSelection (Selection readAtCode readAtCode_replays)
open SignatureNativeSequentialArgumentSpine (State Reader run)
open SignatureNativeRawLocalizedCodeJInstalledProducer (terminalRead)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeCodeJSpineArguments (Spine)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

section Terminal

variable {originScope : Scope.{u}} {origin : Site Q.paths originScope} {written : RawType}
  (program : Program host origin written) (route : Route program.head.bound site)
  (finished : State (site := site) (reachedRestriction program route) program.terminal)

abbrev terminal := terminalRead program route finished.cursor.arity finished.selection.supported

/-- Certify the installed terminal family over the entire successive
    resolution by rechecking its selected chart against the raw source. -/
def readTerminal (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  let chosen := terminal program route finished
  SignatureNativeLocalizedPointSelection.read finished.selection chosen.endpoint chosen.motion chosen.certificate source

theorem readTerminal_replays {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code)
    (named : SignatureNativeLocalizedPointSelection.Named finished.selection (terminal program route finished).endpoint code) :
    (readTerminal program route finished source).isSome := by
  let selected := terminal program route finished
  rw [readTerminal, SignatureNativeLocalizedPointSelection.read_replays finished.selection selected.endpoint selected.motion
    selected.certificate checked named]
  rfl

end Terminal

/-- A reader for any reached historical prefix of the caller's installed
    function table. Its evaluated input can change at each positive cut. -/
abbrev Readers (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {Q : Prefix B} (restriction : Restriction Q P), Reader (host := host) (site := site) restriction

variable (functions : Functions host site) (operands : Operands host site) (initial : Selection site)
  (readers : Readers host site)

/-- Look up the complete written application, continuing the original
    installed opening through any genuine later resolutions supplied by
    the scoped operand reader. -/
def read (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  (parse source).bind fun (slot, arguments) =>
    match arguments with
    | [] => none
    | _ :: _ => (functions.atAddress slot).bind fun entry =>
      let restriction := reachedRestriction entry.program entry.route
      let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
      let state := State.start initial (initialCursor entry.program entry.route entry.base)
      (run restriction coordinates operands entry.program.steps (readers restriction) state arguments).bind fun finished =>
        readTerminal entry.program entry.route finished source

theorem read_replays {source : RawTerm} {slot : Nat} {first : Operand} {rest : List Operand}
    (parsed : parse source = some (slot, first :: rest))
    {entry : Entry host site} (stored : functions.atAddress slot = some entry)
    {finished : State (site := site) (reachedRestriction entry.program entry.route) entry.program.terminal}
    (entered : run (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates)
      operands entry.program.steps (readers (reachedRestriction entry.program entry.route))
        (State.start initial (initialCursor entry.program entry.route entry.base)) (first :: rest) = some finished)
    {output : ResolvedEndpoint host site source}
    (selected : readTerminal entry.program entry.route finished source = some output) :
    read functions operands initial readers source = some output := by
  rw [read, parsed, Option.bind_some]
  change ((functions.atAddress slot).bind fun entry =>
    (run (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates)
      operands entry.program.steps (readers (reachedRestriction entry.program entry.route))
        (State.start initial (initialCursor entry.program entry.route entry.base)) (first :: rest)).bind
          fun entered => readTerminal entry.program entry.route entered source) = _
  rw [stored, Option.bind_some, entered, Option.bind_some, selected]

section Common

variable {source : RawTerm} (spine : Spine host scope source) (selection : Selection site)
  (arguments : List (Cut selection.resolution.toArgument))

private theorem code_evaluates : RawTerm.code host scope source = spine.evaluate.bind Host.asCode := by
  change (RawTerm.elaborate host scope source).bind Host.asCode = _
  rw [spine.elaborates]

/-- Consume the installed opening on any supplied authentic resolution.
    The checked cut list is the original source order, and the final
    ordinary code comes from the already checked lexical spine. -/
def readWithCuts (_ordered : arguments.map (·.operand) = spine.operands) :
    Option (ResolvedEndpoint host site source) :=
  (functions.atAddress spine.address).bind fun entry =>
    let restriction := reachedRestriction entry.program entry.route
    let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
    (specialize selection.resolution.toArgument restriction coordinates operands entry.program.steps
      (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
        let family := terminalRead entry.program entry.route entered selection.supported
        ((spine.evaluate.bind Host.asCode).attach).bind fun code =>
          readAtCode selection family.endpoint family.motion family.certificate ((code_evaluates spine).trans code.property)

theorem readWithCuts_present (ordered : arguments.map (·.operand) = spine.operands)
    {entry : Entry host site} (stored : functions.atAddress spine.address = some entry)
    {entered : SignatureNativePrefixExpressions.Morphism selection.resolution.arity
      ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (specialized : specialize selection.resolution.toArgument (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
        (initialCursor entry.program entry.route entry.base) arguments = some entered)
    {code : Term scope.total russellUniverse.{u}} (checked : spine.evaluate.bind Host.asCode = some code)
    (named : SignatureNativeLocalizedPointSelection.Named selection
      (terminalRead entry.program entry.route entered selection.supported).endpoint code) :
    (readWithCuts functions operands spine selection arguments ordered).isSome := by
  unfold readWithCuts
  rw [stored, Option.bind_some]
  change ((specialize selection.resolution.toArgument (reachedRestriction entry.program entry.route)
    (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
    (initialCursor entry.program entry.route entry.base) arguments).bind fun reached =>
      let family := terminalRead entry.program entry.route reached selection.supported
      ((spine.evaluate.bind Host.asCode).attach).bind fun code =>
        readAtCode selection family.endpoint family.motion family.certificate ((code_evaluates spine).trans code.property)).isSome
  rw [specialized, Option.bind_some, Option.attach_eq_some _ ⟨code, checked⟩, Option.bind_some]
  let family := terminalRead entry.program entry.route entered selection.supported
  rw [readAtCode_replays selection family.endpoint family.motion family.certificate ((code_evaluates spine).trans checked) named]
  rfl

end Common

end
end NatCubical.Glue.Sections.SignatureNativeSequentialInstalledProducer
