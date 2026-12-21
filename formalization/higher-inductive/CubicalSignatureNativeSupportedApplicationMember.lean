import CubicalSignatureNativeSupportedApplicationMotive
import CubicalSignatureNativeInstalledDecodedSpines
import CubicalSignatureMemberChartDescent

namespace NatCubical.Glue.Sections.SignatureNativeSupportedApplicationMember

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedApplicationMotive (ParameterProfile)
open SignatureNativeInstalledDecodedSpines
  (Entry LexicalMember lexicalMember lexicalMember_replays initial reachedRestriction resultEndpointAt resultMotionAt
    resultSectionAt resultSectionAt_over)
open SignatureNativeInstalledUniverseSpines (Operand Operands parse)
open SignatureNativeCommonArgumentSpine (Cut LocalPayload specializeAt)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {origin current : Scope.{u}}
  {root : SignatureNativePrefixLexicalSites.Site P.paths origin}
  (caller : Site P current) (entry : Entry host root)

abbrev Reached := Morphism caller.input ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)

/-- The retained native constructor section on the reached caller's
    entire decoded display. -/
def payload (entered : Reached caller entry) : LocalPayload caller.input :=
  ⟨resultEndpointAt entry.program entry.route entered, resultMotionAt entry.program entry.route entered,
    resultSectionAt entry.program entry.route entered, resultSectionAt_over entry.program entry.route entered⟩

abbrev Observes {source : RawTerm} (value : LocalPayload caller.input) (lexical : LexicalMember host current source) :=
  ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
    (caller.chart X).thenMap (observeMember lexical.member)

theorem Observes.code {source : RawTerm} {value : LocalPayload caller.input} {lexical : LexicalMember host current source}
    (observes : Observes caller value lexical) (X : P.models.Obj) :
    (value.family.family X).classify = (caller.chart X).thenMap lexical.code := by
  let family := value.family.family X
  have native : ((value.value.map X).thenMap (Russell.classifyTotal family).value).thenMap Russell.decoded.projection =
      family.classify := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((Russell.classifyTotal family).over ((value.value.map X).apply point)).trans
      (congrArg family.classify.apply (congrArg (fun move => (move.map X).apply point) value.over))
  exact native.symm.trans
    ((congrArg (fun map => map.thenMap Russell.decoded.projection) (observes X)).trans
      (congrArg (caller.chart X).thenMap (SignatureMemberChartDescent.observe_projection lexical.member)))

/-- Check the inferred member against the native section on the full
    supported chart. Both still use the original written source. -/
def readTerminal (entered : Reached caller entry) (source : RawTerm) : Option (LocalPayload caller.input) := by
  classical
  exact (lexicalMember host current source).bind fun lexical =>
    let value := payload caller entry entered
    if Observes caller value lexical then some value else none

theorem readTerminal_replays (entered : Reached caller entry) {source : RawTerm}
    (lexical : LexicalMember host current source) (observes : Observes caller (payload caller entry entered) lexical) :
    readTerminal caller entry entered source = some (payload caller entry entered) := by
  classical
  rw [readTerminal, lexicalMember_replays lexical, Option.bind_some]
  exact ite_eq_left observes

theorem readTerminal_observes (entered : Reached caller entry) {source : RawTerm} {value : LocalPayload caller.input}
    (checked : readTerminal caller entry entered source = some value) :
    ∃ lexical : LexicalMember host current source, Observes caller value lexical := by
  classical
  unfold readTerminal at checked
  obtain ⟨lexical, _, chosen⟩ := Option.bind_eq_some_iff.mp checked
  change (if Observes caller (payload caller entry entered) lexical then some (payload caller entry entered)
    else none) = some value at chosen
  split at chosen
  · rename_i observes
    cases Option.some.inj chosen
    exact ⟨lexical, observes⟩
  · cases chosen

/-- Specialize the actual installed decoded function on the written
    cuts in the caller's native external zone. -/
def readWithCutsAt (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (entry : Entry host root) (operands : Operands host root) (source : RawTerm) (arguments : List (Cut project)) :
    Option (LocalPayload caller.input) := by
  classical
  exact (parse source).bind fun (_, original) =>
    if arguments.map (·.operand) = original ∧ ParameterProfile caller project base then
      (specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
        (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
        (initial entry.program entry.route entry.base) arguments).bind fun entered =>
          readTerminal caller entry entered source
    else none

theorem readWithCutsAt_replays (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (entry : Entry host root) (operands : Operands host root) {source : RawTerm} {arguments : List (Cut project)}
    {slot : Nat} {original : List Operand} (parsed : parse source = some (slot, original))
    (ordered : arguments.map (·.operand) = original) (profile : ParameterProfile caller project base)
    {entered : Reached caller entry}
    (selected : specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
      (initial entry.program entry.route entry.base) arguments = some entered)
    (lexical : LexicalMember host current source) (observes : Observes caller (payload caller entry entered) lexical) :
    readWithCutsAt caller project base entry operands source arguments = some (payload caller entry entered) := by
  classical
  rw [readWithCutsAt, parsed, Option.bind_some]
  change (if arguments.map (·.operand) = original ∧ ParameterProfile caller project base then
    (specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
      (initial entry.program entry.route entry.base) arguments).bind fun entered => readTerminal caller entry entered source
  else none) = _
  rw [ite_eq_left ⟨ordered, profile⟩, selected, Option.bind_some, readTerminal_replays caller entry entered lexical observes]

theorem readWithCutsAt_observes (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (entry : Entry host root) (operands : Operands host root) {source : RawTerm} {arguments : List (Cut project)}
    {value : LocalPayload caller.input}
    (checked : readWithCutsAt caller project base entry operands source arguments = some value) :
    ∃ lexical : LexicalMember host current source, Observes caller value lexical := by
  classical
  unfold readWithCutsAt at checked
  obtain ⟨⟨slot, original⟩, _, chosen⟩ := Option.bind_eq_some_iff.mp checked
  change (if arguments.map (·.operand) = original ∧ ParameterProfile caller project base then
    (specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
      (initial entry.program entry.route entry.base) arguments).bind fun entered => readTerminal caller entry entered source
  else none) = some value at chosen
  split at chosen
  · obtain ⟨entered, _, observed⟩ := Option.bind_eq_some_iff.mp chosen
    exact readTerminal_observes caller entry entered observed
  · cases chosen

end
end NatCubical.Glue.Sections.SignatureNativeSupportedApplicationMember
