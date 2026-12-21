import CubicalSignatureNativeSupportedResolvedCodeJ
import CubicalSignatureNativeScopedCodeJClosure
import CubicalSignatureNativeSequentialInstalledProducer
import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeSupportedJReturnTape

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureLexicalTypeClosure (Value TypeAt)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header next)
open SignatureNativeResolvedCodeIdentityPathGeometry (resolvedArguments)
open SignatureNativeResolvedCodeIdentityRebinding (SignedNames)
open SignatureNativeSupportedResolvedCodeJ
  (geometry MethodLaws preparedMethod source_old sourceChart execution returnRoof returnRead
    returnSupported returnSelection returnSelection_over return_reads)
open SignatureNativeSupportedCodeJ (resultFamily resultDisplay operand_over)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeLocalLexicalFrame (Frame LocalMember)
open SignatureNativeScopedCodeJClosure (ScopedResult)
open SignatureNativeCommonArgumentSpine (Cut LocalPayload specialize)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeInstalledUniverseSpines (Functions Entry Operands Operand reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeCodeJSpineArguments (Spine)
open SignatureNativeRawLocalizedCodeJInstalledProducer (terminalRead)
open SignatureNativeSequentialInstalledProducer (readWithCuts)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint Head Result Resolver compile)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots)

universe u

noncomputable section
set_option maxHeartbeats 2400000

section Member

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (names : SignedNames lower upper) {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))
  (atMotive : motive = .variable 1) (laws : MethodLaws lower upper names found atMotive)

private abbrev source := RawTerm.codeJ start motive method endpoint (.variable 0)
private abbrev G := geometry lower upper names found atMotive
private abbrev M := preparedMethod lower upper names found atMotive laws
private abbrev whole := returnRoof lower upper names found atMotive laws
private abbrev filler := (execution lower upper names found atMotive laws).resolution

/-- Retain both stages of the actual native return, with the selected
    joint argument and original chosen J filler. -/
def selection : Selection (bound lower upper) :=
  ⟨(whole lower upper names found atMotive laws).resolution,
    returnSupported lower upper names found atMotive laws,
    returnSelection lower upper names found atMotive laws,
    returnSelection_over lower upper names found atMotive laws⟩

private abbrev motion := reindexMotions (G lower upper names found atMotive).display
  (G lower upper names found atMotive).call (G lower upper names found atMotive).motion

private abbrev over := operand_over (G lower upper names found atMotive) (M lower upper names found atMotive laws)

/-- A section on the whole resolved return, with its actual local
    dependent result family and complete motion. -/
def payload : LocalPayload (selection lower upper names found atMotive laws).resolution.arity :=
  LocalPayload.ofResolved (resultDisplay (G lower upper names found atMotive))
    (motion lower upper names found atMotive) (filler lower upper names found atMotive laws).toArgument
    (whole lower upper names found atMotive laws).read (over lower upper names found atMotive laws)

private abbrev sourceParameters (X : Model (ends lower upper)) :=
  (selection lower upper names found atMotive laws).resolution.toArgument.map X

private theorem frame_over (X : Model (ends lower upper)) :
    (((filler lower upper names found atMotive laws).toArgument.map X).thenMap
      (sourceChart lower upper names X)).thenMap (scope.bind (header lower upper).type).parameters =
    (sourceParameters lower upper names found atMotive laws X).thenMap ((bound lower upper).parameter.map X) := by
  let earlier := (filler lower upper names found atMotive laws).toArgument.map X
  let erase := baseProjection (scope := scope) (header lower upper).type
  have old := congrArg (fun map => map.thenMap scope.parameters) (source_old lower upper names X)
  change earlier.thenMap (((sourceChart lower upper names X).thenMap erase).thenMap scope.parameters) = _
  exact (congrArg earlier.thenMap old).trans
    (congrArg (fun map => (sourceParameters lower upper names found atMotive laws X).thenMap map) (site.over X.old))

/-- The local interpreted result retains the chart of the complete
    resolved proof, even before selecting a section of the roof. -/
def frame : Frame (selection lower upper names found atMotive laws) where
  scope := scope.bind (header lower upper).type
  parameter := (selection lower upper names found atMotive laws).resolution.toArgument.thenMap (bound lower upper).parameter
  chart X := ((filler lower upper names found atMotive laws).toArgument.map X).thenMap (sourceChart lower upper names X)
  over := frame_over lower upper names found atMotive laws
  locals := []
  translate := id

private theorem names_at (X : Model (ends lower upper)) :
    ((payload lower upper names found atMotive laws).family.family X).classify =
      ((frame lower upper names found atMotive laws).chart X).thenMap (jCode found) := by
  let outer := (filler lower upper names found atMotive laws).toArgument.map X
  have actual := congrArg Fibrant.classify (resultFamily (G lower upper names found atMotive) X).symm
  have reads := (classify_reindex (Russell.decodeFibrant (jCode found)) (sourceChart lower upper names X)).trans
    (congrArg (sourceChart lower upper names X).thenMap (Russell.classify_decodeFibrant (jCode found)))
  exact (classify_reindex _ outer).trans (congrArg outer.thenMap (actual.trans reads))

private theorem payload_observes (X : Model (ends lower upper)) :
    ((payload lower upper names found atMotive laws).value.map X).thenMap
      (Russell.classifyTotal ((payload lower upper names found atMotive laws).family.family X)).value =
      (returnRead lower upper names found atMotive laws X).thenMap (universeRead (jCode found)) := by
  let code := jCode found
  let result := (resultDisplay (G lower upper names found atMotive)).family X
  let original := Russell.decodeFibrant code
  let chart := sourceChart lower upper names X
  let agrees := resultFamily (G lower upper names found atMotive) X
  let lexical := original.family.realizedMap chart (congrArg Fibrant.family agrees)
  have classifies : lexical.value.thenMap (universeRead code) = (Russell.classifyTotal result).value :=
    (congrArg lexical.value.thenMap (classify_decoded code).symm).trans (ambient_universal _ _ _ agrees)
  exact (LocalPayload.ofResolved_observes (resultDisplay (G lower upper names found atMotive))
    (motion lower upper names found atMotive) (filler lower upper names found atMotive laws).toArgument
    (whole lower upper names found atMotive laws).read (over lower upper names found atMotive laws) X).trans
      (congrArg ((whole lower upper names found atMotive laws).read.map X).thenMap classifies.symm)

/-- Package the real checked J result for the ordinary local member
    and sequential installed-application machinery. -/
def member : ScopedResult host (bound lower upper) (source (start := start) (motive := motive)
    (method := method) (endpoint := endpoint)) where
  chosen := selection lower upper names found atMotive laws
  localValue := ⟨frame lower upper names found atMotive laws, Term.named (jCode found),
    payload lower upper names found atMotive laws, names_at lower upper names found atMotive laws⟩
  code := jCode found
  member := jMember found
  checked := Option.bind_eq_some_iff.mpr ⟨found.output, found.checks, jErased found⟩
  observes X := (congrArg (returnSelection lower upper names found atMotive laws X).thenMap
    (payload_observes lower upper names found atMotive laws X)).trans
    (congrArg (fun map => map.thenMap (universeRead (jCode found))) (return_reads lower upper names found atMotive laws X))

def memberCut : Cut (selection lower upper names found atMotive laws).resolution.toArgument :=
  .localPayload (source (start := start) (motive := motive) (method := method) (endpoint := endpoint))
    (payload lower upper names found atMotive laws)

/-- Reading the newest dependent member of the local lexical scope
    returns the exact original checked J value at the selected section. -/
theorem opened_member_reads (X : Model (ends lower upper)) :
    ((selection lower upper names found atMotive laws).select X).thenMap
      (((member lower upper names found atMotive laws).localValue.openedChart X).thenMap
        (universeRead (jCode found))) =
      ((bound lower upper).chart X).thenMap (observeMember (jMember found)) :=
  (congrArg ((selection lower upper names found atMotive laws).select X).thenMap
    ((member lower upper names found atMotive laws).localValue.openedChart_observes X)).trans
    ((member lower upper names found atMotive laws).observes X)

end Member

section Application

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm} (functions : Functions host site) (operands : Operands host site)
  (spine : Spine host scope source) (chosen : Selection site)
  (arguments : List (Cut chosen.resolution.toArgument))

/-- The original installed program, the ordered raw cuts, and the
    terminal constructor read of its actual specialization. -/
structure ApplicationRead where
  ordered : arguments.map (·.operand) = spine.operands
  entry : Entry host site
  stored : functions.atAddress spine.address = some entry
  entered : Morphism chosen.resolution.arity ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)
  specialized : specialize chosen.resolution.toArgument (reachedRestriction entry.program entry.route)
    (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
      (initialCursor entry.program entry.route entry.base) arguments = some entered
  code : Term scope.total russellUniverse.{u}
  checked : spine.evaluate.bind Host.asCode = some code
  named : SignatureNativeLocalizedPointSelection.Named chosen
    (terminalRead entry.program entry.route entered chosen.supported).endpoint code

namespace ApplicationRead

variable {functions operands spine chosen arguments}
variable (read : ApplicationRead functions operands spine chosen arguments)

private theorem checked_code : RawTerm.code host scope source = some read.code := by
  change (RawTerm.elaborate host scope source).bind Host.asCode = _
  rw [spine.elaborates]
  exact read.checked

private abbrev terminal := terminalRead read.entry.program read.entry.route read.entered chosen.supported

/-- The returned code is classified on the same complete resolution
    that supplied the distinguished actual member argument. -/
def point : Checked host site source :=
  SignatureNativeLocalizedPointSelection.checked chosen (terminal read).endpoint (terminal read).motion
    (terminal read).certificate (checked_code read) read.named

abbrev installed : ResolvedEndpoint host site source := SignatureNativeLocalizedDecodedPoint.resolved (point read)

/-- The standard sequential installed reader returns exactly the
    certified decoded declaration, after rechecking every cut. -/
theorem reader_replays : readWithCuts functions operands spine chosen arguments read.ordered = some (installed read) := by
  unfold readWithCuts
  rw [read.stored, Option.bind_some]
  change ((specialize chosen.resolution.toArgument (reachedRestriction read.entry.program read.entry.route)
    (read.entry.program.coordinates.thenDo read.entry.route.coordinates) operands read.entry.program.steps
      (initialCursor read.entry.program read.entry.route read.entry.base) arguments).bind fun entered =>
      let family := terminalRead read.entry.program read.entry.route entered chosen.supported
      ((spine.evaluate.bind Host.asCode).attach).bind fun code =>
        SignatureNativeLocalizedPointSelection.readAtCode chosen family.endpoint family.motion family.certificate
          ((show RawTerm.code host scope source = spine.evaluate.bind Host.asCode from congrArg (·.bind Host.asCode)
            spine.elaborates).trans code.property)) = _
  rw [read.specialized, Option.bind_some, Option.attach_eq_some _ ⟨read.code, read.checked⟩, Option.bind_some]
  exact SignatureNativeLocalizedPointSelection.readAtCode_replays chosen (terminal read).endpoint (terminal read).motion
    (terminal read).certificate (checked_code read) read.named

theorem consumes_all : arguments.length = read.entry.program.steps.depth :=
  SignatureNativeCommonArgumentSpine.specialize_consumes chosen.resolution.toArgument
    (reachedRestriction read.entry.program read.entry.route)
    (read.entry.program.coordinates.thenDo read.entry.route.coordinates) operands read.entry.program.steps
    (initialCursor read.entry.program read.entry.route read.entry.base) read.specialized

end ApplicationRead
end Application

section Tape

variable {B : Context.{u}} {host : Host.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}

/-- Keep the ordinary code-slot state, with an optional installed
    application reader at the current reached lexical site. -/
structure State (host : Host.{u}) (site : Site P.paths scope) where
  codes : CodeSlots host site
  pending : (source : RawTerm) → Option (ResolvedEndpoint host site source)

private abbrev ordinary (choices : Choices B host) := SignatureNativeCodeSlotResolver.resolver choices

/-- Use all ordinary options and head advancement. The local application
    reader provides an additional resolved result only at its current site. -/
def resolver (choices : Choices B host) : Resolver B host where
  State := State host
  queries state := (ordinary choices).queries state.codes
  represented state := (ordinary choices).represented state.codes
  codeLine state := (ordinary choices).codeLine state.codes
  resolvedEndpoint state source :=
    ((ordinary choices).resolvedEndpoint state.codes source).orElse fun _ => state.pending source
  namedLine state := (ordinary choices).namedLine state.codes
  resolvedLine state := (ordinary choices).resolvedLine state.codes
  productFallback state := (ordinary choices).productFallback state.codes
  advance state installed := ⟨(ordinary choices).advance state.codes installed, fun _ => none⟩

namespace ApplicationRead

variable {source : RawTerm} {functions : Functions host site} {operands : Operands host site}
  {spine : Spine host scope source} {chosen : Selection site} {arguments : List (Cut chosen.resolution.toArgument)}
  (read : ApplicationRead functions operands spine chosen arguments) (slots : CodeSlots host site)

/-- The registered query runs the real installed reader, including its
    terminal lexical name check, when this written application is reached. -/
def stage : State host site := by
  classical
  exact ⟨slots, fun requested => if same : source = requested then
    same ▸ readWithCuts functions operands spine chosen arguments read.ordered else none⟩

theorem stage_reads : (stage read slots).pending source = some (installed read) := by
  simpa [stage] using reader_replays read

variable (choices : Choices B host)

theorem head_reads (represented : (ordinary choices).represented slots source = none)
    (resolved : (ordinary choices).resolvedEndpoint slots source = none) :
    SignatureNativeRawTapeCompiler.readHead (resolver choices) (stage read slots) (.decode source) =
      some (.resolvedEndpoint (installed read)) := by
  apply SignatureNativeRawTapeCompiler.readHead_resolvedEndpoint
  · exact represented
  · change ((ordinary choices).resolvedEndpoint slots source).orElse _ = _
    rw [resolved, Option.orElse_none]
    exact stage_reads read slots

/-- A successful ordinary suffix runs at the literal augmented decoded
    site and expected code-slot state of this application. -/
theorem compiles_cons (represented : (ordinary choices).represented slots source = none)
    (resolved : (ordinary choices).resolvedEndpoint slots source = none)
    {rest : RawSignature} {tail : Result (resolver choices) (Head.resolvedEndpoint (installed read)).bound rest}
    (later : compile (resolver choices) (Head.resolvedEndpoint (installed read)).bound
      ((resolver choices).advance (stage read slots) (.resolvedEndpoint (installed read))) rest = some tail) :
    compile (resolver choices) site (stage read slots) (.decode source :: rest) =
      some ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons (.resolvedEndpoint (installed read)) tail.tape,
        tail.state⟩ := by
  rw [SignatureNativeRawTapeCompiler.compile_after_head _ _ (head_reads read slots choices represented resolved), later]
  rfl

private abbrev firstHead := Head.resolvedEndpoint (installed read)
private abbrev nextHead : Head host (firstHead read).bound .typeUniverse := .universe

private def universeSuffix : Result (resolver choices) (firstHead read).bound [.typeUniverse] :=
  let second := nextHead read
  ⟨second.next, _, second.bound, .cons second (.nil second.bound),
    (resolver choices).advance ((resolver choices).advance (stage read slots) (firstHead read)) second⟩

/-- A concrete suffix installs a universe in the actual decoded scope
    of the returned application. -/
def twoSteps : Result (resolver choices) site [.decode source, .typeUniverse] :=
  let tail := universeSuffix read slots choices
  ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons (firstHead read) tail.tape, tail.state⟩

theorem compiles_universe (represented : (ordinary choices).represented slots source = none)
    (resolved : (ordinary choices).resolvedEndpoint slots source = none) :
    compile (resolver choices) site (stage read slots) [.decode source, .typeUniverse] =
      some (twoSteps read slots choices) :=
  compiles_cons read slots choices represented resolved (tail := universeSuffix read slots choices) rfl

/-- The exact later lexical scope contains the decoded result and the
    next universe. The original checker accepts that same scope. -/
theorem written_scope :
    SignatureKaposiKovacsSyntax.checkSignature host scope [.decode source, .typeUniverse] =
      some ((scope.bind (.decoded read.code)).bind .universeType) :=
  (SignatureKaposiKovacsSyntax.checkSignature_iff host).mpr
    (.extend (.decode (checked_code read)) (.extend (.typeUniverse _) (.empty _)))

/-- The newest earlier ordinary member retains its original de Bruijn
    position after the universe suffix. -/
theorem suffix_lookup :
    RawTerm.elaborate host (twoSteps read slots choices).finalScope (.variable 1) =
      some (Value.weaken (baseProjection (scope := scope.bind (.decoded read.code)) .universeType)
        (Value.boundVariable (TypeAt.here (.decoded read.code)))) := rfl

/-- The reached lexical chart reads the complete installed value of
    the application, even after the extra universe declaration. -/
theorem suffix_observes (X : (twoSteps read slots choices).finalPrefix.models.Obj) :
    ((((twoSteps read slots choices).finalSite.chart X).thenMap
        (baseProjection (scope := scope.bind (.decoded read.code)) .universeType)).thenMap
          (observeMember (SignatureNativeLocalizedDecodedPoint.fresh (point read)))) =
      (SignatureNativeLocalizedDecodedPoint.installed (point read) X.old).thenMap
        (Russell.classifyTotal ((point read).endpoint.family X.old.old)).value :=
  (congrArg (fun map => map.thenMap (observeMember (SignatureNativeLocalizedDecodedPoint.fresh (point read))))
    (SignatureNativePrefixUniverseSource.reads_old (SignatureNativeLocalizedDecodedPoint.bound (point read)) X)).trans
      (SignatureNativeLocalizedDecodedPoint.fresh_observes (point read) X.old)

end ApplicationRead
end Tape

section ReturnedOperand

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (names : SignedNames lower upper) {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))
  (atMotive : motive = .variable 1) (laws : MethodLaws lower upper names found atMotive)
  {application : RawTerm}
  {functions : Functions host (bound lower upper)} {operands : Operands host (bound lower upper)}
  {spine : Spine host (scope.bind (header lower upper).type) application}
  {before after : List (Cut (selection lower upper names found atMotive laws).resolution.toArgument)}
  (read : ApplicationRead functions operands spine (selection lower upper names found atMotive laws)
    (before ++ memberCut lower upper names found atMotive laws :: after))
  (slots : CodeSlots host (bound lower upper)) (choices : Choices B host)

include read in
theorem returned_operand_written :
    Operand.positive (.codeJ start motive method endpoint (.variable 0)) ∈ spine.operands := by
  rw [← read.ordered]
  apply List.mem_map.mpr
  refine ⟨memberCut lower upper names found atMotive laws, ?_, rfl⟩
  exact List.mem_append_right _ (List.Mem.head _)

/-- An accepted installed application can consume the actual returned
    J as one of its written positive operands, then install the produced
    code and check a universe in the new lexical context. -/
theorem compiles_returned_operand
    (represented : (ordinary choices).represented slots application = none)
    (resolved : (ordinary choices).resolvedEndpoint slots application = none) :
    compile (resolver choices) (bound lower upper) (read.stage slots) [.decode application, .typeUniverse] =
      some (read.twoSteps slots choices) :=
  read.compiles_universe slots choices represented resolved

end ReturnedOperand

end
end NatCubical.Glue.Sections.SignatureNativeSupportedJReturnTape
