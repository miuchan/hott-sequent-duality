import CubicalSignatureNativeInstalledUniverseSpineReplay

namespace NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpines

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening Positive Decoded Lowered Checked)
open SignatureNativeMixedHeadInstallation (ancestor freshGraph application_reads_terminal)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Shape Morphism totals constructorValue)
open SignatureNativePrefixRestrictions (Restriction ofTelescope_coordinates)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeInstalledUniverseSpines (Cursor Operand Operands apply parse parse_exact specialize)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over lifted_name)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureLexicalChartReindex (observeMember observe_lift)
open SignatureNativePrefixProductBinderSections (fresh_reads)
open SignatureNativeInstalledUniverseSpineReplay (Replay)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current} {written : RawType}

/-- Retain the original mixed opening, its checked terminal code and the
    actual guarded declaration that supplies the member. -/
structure Program (host : Host.{u}) (site : Site P.paths scope) (written : RawType) where
  form : TypeForm scope.total
  recipe : Recipe host scope written form
  terminalScope : Scope.{u}
  terminal : Site P.paths terminalScope
  codeSource : RawTerm
  code : CodeRead host terminal codeSource
  chosen : Decoded code
  steps : Opening host P recipe site (.decoded code.checked) terminal

namespace Program

variable (program : Program host site written)

def lowered : Lowered program.recipe site :=
  ⟨program.terminalScope, .decode program.codeSource, .decoded program.code.code, .decoded program.code.checked,
    program.terminal, program.steps, .decoded program.code program.chosen⟩

abbrev checked : Checked (host := host) site written :=
  ⟨program.form, program.recipe, program.lowered⟩

abbrev head : Head host site written := .lowered program.checked

abbrev restriction := ancestor program.lowered.leaf

abbrev coordinates := ofTelescope_coordinates (program.lowered.leaf.prepend (.endAt _))

private def terminalNormalization : Morphism (program.restriction.shape program.terminal.input)
    (SignatureNativeCompiledDecodedProductHead.earlier program.chosen program.terminal).input where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := by
    let input := program.terminal.input
    let centre := (P.paths f.old).apex
    change input.motion f.old =
      (input.change (P.models.thenDo (P.models.id centre) (P.models.id centre))).thenMap (input.motion f.old)
    rw [P.models.id_then, input.change_id]
    rfl

def nativeResult : Morphism (program.restriction.shape program.terminal.input) (totals program.head.next.paths) :=
  (program.terminalNormalization).thenMap (constructorValue program.chosen.guard.rule program.chosen.guard.evaluation)

/-- The installed function supplies the actual constructor's entire
    universal member observation at the terminal arity. -/
theorem generic_payload (X : program.head.next.models.Obj) :
    ((applyGraph program.steps X.old (freshGraph program.lowered X)).value).thenMap
      (Russell.decoded.reindexFamilyMap program.code.code.name).value =
      (program.nativeResult.map X).thenMap (nativeObservation (P := program.head.next) X) := by
  have returned := congrArg (fun graph => graph.value.thenMap (Russell.decoded.reindexFamilyMap program.code.code.name).value)
    (application_reads_terminal program.lowered X)
  exact returned.trans (congrArg (fun map =>
    ((SignatureNativeCompiledDecodedProductHead.selectedPair program.chosen).map X).thenMap map)
    (program.terminal.positive_chart_payload program.code.code program.code.index program.code.agrees X.old))

private abbrev nativeIndex := program.nativeResult.thenMap (SignatureNativePrefixExpressions.projection program.head.next.paths)

private abbrev display := SignatureNativePrefixNativePullbackDisplays.actual program.nativeIndex

private def nativeSection := SignatureNativePrefixEvaluatedFibreLifts.lift program.display.cartesian
  (Morphism.id _) program.nativeResult (Morphism.ext rfl)

private theorem nativeSection_over :
    program.nativeSection.thenMap (projection _ program.display.motion) = Morphism.id _ :=
  SignatureNativePrefixEvaluatedFibreLifts.lift_parameter program.display.cartesian _ _ _

private theorem nativeSection_payload (X : program.head.next.models.Obj) :
    (program.nativeSection.map X).thenMap
      (Russell.classifyTotal ((SignatureNativePrefixNativePullbackDisplays.endpoint program.nativeIndex).family X)).value =
      (program.nativeResult.map X).thenMap (nativeObservation (P := program.head.next) X) := by
  have reads := congrArg (fun map => map.map X)
    (SignatureNativePrefixEvaluatedFibreLifts.lift_payload program.display.cartesian
      (Morphism.id _) program.nativeResult (Morphism.ext rfl))
  exact (congrArg (program.nativeSection.map X).thenMap (program.display.payload X).symm).trans
    (congrArg (fun map => map.thenMap (nativeObservation (P := program.head.next) X)) reads)

end Program

private def recognizeChecked (installed : Checked (host := host) site written) :
    Option {program : Program host site written // program.checked = installed} := by
  rcases installed with ⟨formed, recipe, lowered⟩
  rcases lowered with ⟨lastScope, terminal, lastForm, last, atLast, steps, leaf⟩
  cases leaf with
  | decoded code chosen => exact some ⟨⟨formed, recipe, _, _, _, code, chosen, steps⟩, rfl⟩
  | «universe» | identity | namedIdentity => exact none

def recognize (installed : Head host site written) :
    Option {program : Program host site written // program.head = installed} :=
  match installed with
  | .lowered checked =>
    (recognizeChecked checked).map fun selected => ⟨selected.val, congrArg Head.lowered selected.property⟩
  | _ => none

theorem recognize_program (program : Program host site written) :
    recognize program.head = some ⟨program, rfl⟩ := by
  cases program
  rfl

section Specialization

variable (program : Program host site written) (route : Route program.head.bound finish)

abbrev reachedRestriction := program.restriction.thenDo route.restriction

def initial (base : Map current.base scope.base) : Cursor (reachedRestriction program route) site finish :=
  ⟨route.arity.thenMap (Restriction.composeShape program.restriction route.restriction site.input), base⟩

def specializeProgram (base : Map current.base scope.base) (operands : Operands host finish)
    (arguments : List Operand) : Option (Cursor (reachedRestriction program route) program.terminal finish) :=
  specialize (reachedRestriction program route) (program.coordinates.thenDo route.coordinates)
    operands program.steps (initial program route base) arguments

private def splitRestriction {R : Prefix B} (first : Restriction P Q) (next : Restriction Q R) (input : Shape P.paths) :
    Morphism ((first.thenDo next).shape input) (next.shape (first.shape input)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := ((Restriction.composeShape first next input).preserves f).symm

variable {A : Shape Q.paths} (entered : Morphism A ((reachedRestriction program route).shape program.terminal.input))

abbrev finalArityAt := entered.thenMap (splitRestriction program.restriction route.restriction program.terminal.input)

open SignatureNativeRetainedWrittenBoundaries (endpoint motions)

private abbrev retainedEndpoint :=
  endpoint route.restriction (SignatureNativePrefixNativePullbackDisplays.endpoint program.nativeIndex)

private abbrev retainedMotion := motions route.restriction program.display.motion

abbrev resultEndpointAt := reindex (retainedEndpoint program route) (finalArityAt program route entered)

abbrev resultMotionAt :=
  reindexMotions (retainedEndpoint program route) (finalArityAt program route entered) (retainedMotion program route)

private def retainedValue : Morphism A (total (retainedEndpoint program route) (retainedMotion program route)) :=
  (finalArityAt program route entered).thenMap (route.restriction.morphism program.nativeSection)

private theorem retainedValue_over :
    (retainedValue program route entered).thenMap (projection (retainedEndpoint program route) (retainedMotion program route)) =
      (Morphism.id A).thenMap (finalArityAt program route entered) := by
  apply Morphism.ext
  funext X
  have sectionAt := congrArg (fun move => move.map (route.restriction.functor.obj X)) program.nativeSection_over
  exact congrArg ((finalArityAt program route entered).map X).thenMap sectionAt

/-- Pull back the actual installed member into the caller's evaluated
    result display while retaining all model motion. -/
def resultSectionAt : Morphism A (total (resultEndpointAt program route entered) (resultMotionAt program route entered)) :=
  liftValue (retainedEndpoint program route) (retainedMotion program route) (finalArityAt program route entered)
    (Morphism.id _) (retainedValue program route entered) (retainedValue_over program route entered)

theorem resultSectionAt_over : (resultSectionAt program route entered).thenMap
    (projection (resultEndpointAt program route entered) (resultMotionAt program route entered)) = Morphism.id _ :=
  liftValue_over (retainedEndpoint program route) (retainedMotion program route) (finalArityAt program route entered)
    (Morphism.id _) (retainedValue program route entered) (retainedValue_over program route entered)

theorem resultAt_payload (X : Q.models.Obj) :
    ((resultSectionAt program route entered).map X).thenMap
      (Russell.classifyTotal ((resultEndpointAt program route entered).family X)).value =
    ((finalArityAt program route entered).map X).thenMap
      (((applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X))).value).thenMap
        (Russell.decoded.reindexFamilyMap program.code.code.name).value) :=
  (lifted_name (retainedEndpoint program route) (retainedMotion program route) (finalArityAt program route entered)
    (Morphism.id _) (retainedValue program route entered) (retainedValue_over program route entered) X).trans
      (congrArg ((finalArityAt program route entered).map X).thenMap
        ((program.nativeSection_payload (route.restriction.functor.obj X)).trans
          (program.generic_payload (route.restriction.functor.obj X)).symm))

variable (reached : Cursor (reachedRestriction program route) program.terminal finish)

abbrev finalArity := finalArityAt program route reached.arity

abbrev resultEndpoint := resultEndpointAt program route reached.arity

abbrev resultMotion := resultMotionAt program route reached.arity

def resultSection : Morphism finish.input (total (resultEndpoint program route reached) (resultMotion program route reached)) :=
  resultSectionAt program route reached.arity

theorem resultSection_over : (resultSection program route reached).thenMap
    (projection (resultEndpoint program route reached) (resultMotion program route reached)) = Morphism.id _ :=
  resultSectionAt_over program route reached.arity

theorem result_payload (X : Q.models.Obj) :
    ((resultSection program route reached).map X).thenMap
      (Russell.classifyTotal ((resultEndpoint program route reached).family X)).value =
    ((finalArity program route reached).map X).thenMap
      (((applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X))).value).thenMap
        (Russell.decoded.reindexFamilyMap program.code.code.name).value) :=
  resultAt_payload program route reached.arity X

end Specialization

/-- The actual lexical reading keeps the original value, including its
    inferred decoded display and the whole selected member. -/
structure LexicalMember (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) where
  inferred : Value scope.total
  checked : RawTerm.elaborate host scope source = some inferred
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : inferred.eraseCore = some (.member code member)

def lexicalMember (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) : Option (LexicalMember host scope source) :=
  (RawTerm.elaborate host scope source).attach.bind fun lexical =>
    lexical.val.eraseCore.attach.bind fun
      | ⟨.member code member, erased⟩ => some ⟨lexical.val, lexical.property, code, member, erased⟩
      | _ => none

theorem lexicalMember_replays {source : RawTerm} (value : LexicalMember host current source) :
    lexicalMember host current source = some value := by
  rcases value with ⟨inferred, checked, code, member, erased⟩
  unfold lexicalMember
  rw [Option.attach_eq_some _ ⟨inferred, checked⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨.member code member, erased⟩, Option.bind_some]

def LexicalMember.ofSection {A : Context.{u}} {code : Term A russellUniverse.{u}} {source : RawTerm}
    (value : Section current.total (.decoded code)) (checked : RawTerm.elaborate host current source = some value.value) :
    LexicalMember host current source :=
  ⟨value.value, checked, value.parameter.thenMap code.name,
    SignatureLexical.member value.parameter code.name value.term.name value.over, rfl⟩

/-- The ordinary erasure of the checked resulting section reads the same
    universal member as its full decoded term. -/
theorem LexicalMember.ofSection_observes {A : Context.{u}} {code : Term A russellUniverse.{u}} {source : RawTerm}
    (value : Section current.total (.decoded code)) (checked : RawTerm.elaborate host current source = some value.value) :
    observeMember (LexicalMember.ofSection value checked).member =
      value.term.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value :=
  observe_lift value.parameter code.name value.term.name value.over

/-- A result name is a real source in the caller, checked at the same
    Russell name as the inferred member. -/
structure ResultName (host : Host.{u}) (scope : Scope.{u}) (name : Map scope.total russellUniverse.{u}) where
  source : RawTerm
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  exactName : code.name = name

abbrev ResultNames (host : Host.{u}) (scope : Scope.{u}) :=
  (name : Map scope.total russellUniverse.{u}) → Option (ResultName host scope name)

def nameAt (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) : ResultNames host scope := by
  classical
  exact fun name => (RawTerm.code host scope source).attach.bind fun candidate =>
    if same : candidate.val.name = name then some ⟨source, candidate.val, candidate.property, same⟩ else none

def namesFrom (host : Host.{u}) (scope : Scope.{u}) (sources : List RawTerm) : ResultNames host scope :=
  fun name => sources.findSome? fun source => nameAt host scope source name

theorem nameAt_replays {name : Map current.total russellUniverse.{u}} (read : ResultName host current name) :
    nameAt host current read.source name = some read := by
  classical
  rcases read with ⟨source, code, checked, same⟩
  unfold nameAt
  rw [Option.attach_eq_some _ ⟨code, checked⟩, Option.bind_some, dite_eq_left same]

section Read

variable (program : Program host site written) (route : Route program.head.bound finish)
  (reached : Cursor (reachedRestriction program route) program.terminal finish)
  {source : RawTerm} (lexical : LexicalMember host current source)

abbrev Observes := ∀ X, (finish.chart X).thenMap (observeMember lexical.member) =
  ((resultSection program route reached).map X).thenMap
    (Russell.classifyTotal ((resultEndpoint program route reached).family X)).value

variable (names : ResultName host current lexical.code) (observed : Observes program route reached lexical)

private theorem memberCode : (observeMember lexical.member).thenMap Russell.decoded.projection = lexical.code :=
  Map.equal_of_apply_eq fun point =>
    ((Russell.decoded.reindexFamilyMap lexical.code).over (lexical.member.term.name.apply point)).trans
      (congrArg lexical.code.apply (lexical.member.atParameter point))

private theorem nativeCode (X : Q.models.Obj) :
    (((resultSection program route reached).map X).thenMap
      (Russell.classifyTotal ((resultEndpoint program route reached).family X)).value).thenMap Russell.decoded.projection =
        ((resultEndpoint program route reached).family X).classify := by
  apply Map.equal_of_apply_eq
  intro d point
  let family := (resultEndpoint program route reached).family X
  exact ((Russell.classifyTotal family).over ((resultSection program route reached).map X |>.apply point)).trans
    (congrArg family.classify.apply (congrArg (fun move => (move.map X).apply point)
      (resultSection_over program route reached)))

include observed in
private theorem names_result (X : Q.models.Obj) :
    ((resultEndpoint program route reached).family X).classify = (finish.chart X).thenMap names.code.name :=
  (nativeCode program route reached X).symm.trans
    ((congrArg (fun (map : Map (finish.input.space X) Russell.decoded.total) => map.thenMap Russell.decoded.projection)
      (observed X).symm).trans
      (congrArg (finish.chart X).thenMap ((memberCode lexical).trans names.exactName.symm)))

private def meaning : Meaning host finish names.source :=
  ⟨names.code, names.checked, Action.ofEndpoint finish (resultEndpoint program route reached)
    (names_result program route reached lexical names observed)⟩

private theorem meaning_endpoint : (meaning program route reached lexical names observed).endpoint =
    resultEndpoint program route reached :=
  Action.ofEndpoint_exact finish (resultEndpoint program route reached) (names_result program route reached lexical names observed)

private def readValue : ValueRead (resultMotion program route reached) host finish source :=
  ⟨lexical.inferred, lexical.checked, lexical.code, lexical.member, lexical.erased,
    resultSection program route reached, observed⟩

private def retagRead {domain : RawTerm} (type : Meaning host finish domain) {E : Endpoint finish.input} {motion : Motions E}
    (same : type.endpoint = E) (value : ValueRead motion host finish source)
    (sectionAt : value.index = Morphism.id _) : SectionRead type (same.symm ▸ motion) source := by
  cases same
  exact ⟨value, sectionAt⟩

/-- The code agreement is derived by projecting the member observation.
    The returned member retains the endpoint and complete motion of the
    installed result pulled to the caller. -/
def certify : MemberRead host finish source where
  typeSource := names.source
  type := meaning program route reached lexical names observed
  paths := (meaning_endpoint program route reached lexical names observed).symm ▸ resultMotion program route reached
  sectionRead := retagRead _ (meaning_endpoint program route reached lexical names observed)
    (readValue program route reached lexical observed) (resultSection_over program route reached)

variable (base : Map current.base scope.base) (operands : Operands host finish) (resultNames : ResultNames host current)
  (slot : Nat) (arguments : List Operand)

/-- Select the actual interpreted application before giving its target a
    written code name in the caller. -/
def checkApplication : Option ((selected : Cursor (reachedRestriction program route) program.terminal finish) ×
    {found : LexicalMember host current (apply (.variable slot) arguments) // Observes program route selected found}) := by
  classical
  exact (specializeProgram program route base operands arguments).bind fun selected =>
    (lexicalMember host current (apply (.variable slot) arguments)).bind fun found =>
      if agrees : Observes program route selected found then some ⟨selected, found, agrees⟩ else none

theorem checkApplication_replays {accepted : LexicalMember host current (apply (.variable slot) arguments)}
    (selected : specializeProgram program route base operands arguments = some reached)
    (agrees : Observes program route reached accepted) :
    checkApplication program route base operands slot arguments = some ⟨reached, accepted, agrees⟩ := by
  classical
  rw [checkApplication, selected, Option.bind_some, lexicalMember_replays accepted, Option.bind_some, dite_eq_left agrees]

def readProgram : Option (MemberRead host finish (apply (.variable slot) arguments)) :=
  (checkApplication program route base operands slot arguments).bind fun ⟨selected, found, agrees⟩ =>
    (resultNames found.code).map fun name => certify program route selected found name agrees

theorem readProgram_replays {accepted : LexicalMember host current (apply (.variable slot) arguments)}
    (selected : specializeProgram program route base operands arguments = some reached)
    (name : ResultName host current accepted.code) (named : resultNames accepted.code = some name)
    (agrees : Observes program route reached accepted) :
    readProgram program route base operands resultNames slot arguments = some (certify program route reached accepted name agrees) := by
  rw [readProgram, checkApplication_replays program route reached base operands slot arguments selected agrees, Option.bind_some]
  change (resultNames accepted.code).map (fun name => certify program route reached accepted name agrees) = _
  rw [named, Option.map_some]

end Read

section CutReplay

variable (program : Program host site written) (route : Route program.head.bound finish)
  {reached : Cursor (reachedRestriction program route) program.terminal finish}
  (base : Map current.base scope.base) (operands : Operands host finish) (names : ResultNames host current)
  (slot : Nat) (arguments : List Operand)
  {fn : Section current.total program.form} {result : Section current.total (.decoded program.code.code)}
  (start : ∀ X : Q.models.Obj, Map (finish.input.space X) (site.input.space (route.restriction.functor.obj X).old))

theorem observes_of_cuts
    (initialName : ∀ X, (finish.chart X).thenMap fn.term.name =
      (start X).thenMap (freshGraph program.lowered (route.restriction.functor.obj X)).value)
    (cuts : ∀ X : Q.models.Obj, Replay host current (finish.chart X) (route.restriction.functor.obj X).old
      program.steps (.variable slot) arguments (start X) (reached.arity.map X) fn result)
    (checked : RawTerm.elaborate host current (apply (.variable slot) arguments) = some result.value) :
    Observes program route reached (LexicalMember.ofSection result checked) := by
  intro X
  exact (congrArg (finish.chart X).thenMap (LexicalMember.ofSection_observes result checked)).trans
    ((congrArg (fun (map : Map (finish.input.space X) _) =>
      map.thenMap (Russell.decoded.reindexFamilyMap program.code.code.name).value)
      ((cuts X).observes _ (initialName X))).trans (result_payload program route reached X).symm)

/-- Local cut charts imply the complete observation checked by the
    reader. No independent agreement on the final member is required. -/
theorem readProgram_of_cuts
    (specialized : specializeProgram program route base operands arguments = some reached)
    (initialChecked : RawTerm.elaborate host current (.variable slot) = some fn.value)
    (initialName : ∀ X, (finish.chart X).thenMap fn.term.name =
      (start X).thenMap (freshGraph program.lowered (route.restriction.functor.obj X)).value)
    (cuts : ∀ X : Q.models.Obj, Replay host current (finish.chart X) (route.restriction.functor.obj X).old
      program.steps (.variable slot) arguments (start X) (reached.arity.map X) fn result)
    (name : ResultName host current (result.parameter.thenMap program.code.code.name))
    (named : names (result.parameter.thenMap program.code.code.name) = some name) :
    ∃ accepted : MemberRead host finish (apply (.variable slot) arguments),
      readProgram program route base operands names slot arguments = some accepted := by
  let checked := (cuts Q.terminal.obj).checked initialChecked
  let found := LexicalMember.ofSection result checked
  have observed : Observes program route reached found :=
    observes_of_cuts program route slot arguments start initialName cuts checked
  exact ⟨_, readProgram_replays program route reached base operands names slot arguments
    (accepted := found) specialized name named observed⟩

variable (freshOperands : Operands host program.head.bound) (freshNames : ResultNames host (scope.bind program.form))
  {freshReached : Cursor (reachedRestriction program (Route.identity program.head.bound)) program.terminal program.head.bound}
  {freshResult : Section (scope.bind program.form).total (.decoded program.code.code)}

theorem readFreshProgram_of_cuts
    (specialized : specializeProgram program (Route.identity program.head.bound) (Map.identityMap scope.base)
      freshOperands arguments = some freshReached)
    (cuts : ∀ X : program.head.next.models.Obj, Replay host (scope.bind program.form) (program.head.bound.chart X) X.old
      program.steps (.variable 0) arguments (Map.identityMap _) (freshReached.arity.map X)
      (Section.fresh program.form) freshResult)
    (name : ResultName host (scope.bind program.form) (freshResult.parameter.thenMap program.code.code.name))
    (named : freshNames (freshResult.parameter.thenMap program.code.code.name) = some name) :
    ∃ accepted : MemberRead host program.head.bound (apply (.variable 0) arguments),
      readProgram program (Route.identity program.head.bound) (Map.identityMap scope.base)
        freshOperands freshNames 0 arguments = some accepted :=
  readProgram_of_cuts program (Route.identity program.head.bound) (Map.identityMap scope.base) freshOperands freshNames 0 arguments
    (fun _ => Map.identityMap _) specialized (fresh_reads program.form) (fun _ => rfl) cuts name named

end CutReplay

section CarrierAncestry

/-- An actual installation retains the native carrier of every model.
    Its restriction carries the additional choices of the larger prefix. -/
abbrev PreservesCarrier (restriction : Restriction P Q) :=
  ∀ X, P.carrier.obj (restriction.functor.obj X) = Q.carrier.obj X

namespace PreservesCarrier

theorem identity : PreservesCarrier (Restriction.identity P) := fun _ => rfl

theorem thenDo {R : Prefix B} {first : Restriction P Q} {later : Restriction Q R}
    (old : PreservesCarrier first) (new : PreservesCarrier later) : PreservesCarrier (first.thenDo later) :=
  fun X => (old (later.functor.obj X)).trans (new X)

theorem installed (head : Head host site written) : PreservesCarrier head.installation.restriction := by
  cases head with
  | «universe» => exact fun _ => rfl
  | lowered checked =>
    rcases checked with ⟨formed, recipe, lowered⟩
    rcases lowered with ⟨lastScope, terminal, lastForm, last, atLast, steps, leaf⟩
    cases leaf <;> exact fun _ => rfl
  | represented _ | resolvedEndpoint _ | codeLine _ | namedCodeLine _ | resolvedCodeLine _ _ => exact fun _ => rfl

end PreservesCarrier
end CarrierAncestry

section Table

structure Entry (host : Host.{u}) (finish : Site Q.paths current) where
  originPrefix : Prefix B
  originScope : Scope.{u}
  origin : Site originPrefix.paths originScope
  written : RawType
  program : Program host origin written
  route : Route program.head.bound finish
  base : Map current.base originScope.base
  carrier : PreservesCarrier route.restriction

namespace Entry

def install {installed : Head host site written}
    (recognized : {program : Program host site written // program.head = installed}) : Entry host installed.bound :=
  let program := recognized.val
  let known : Entry host program.head.bound :=
    ⟨P, scope, site, written, program, Route.identity program.head.bound, Map.identityMap _, PreservesCarrier.identity⟩
  recognized.property ▸ known

def advance (entry : Entry host site) (installed : Head host site written) : Entry host installed.bound :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program, entry.route.advance installed, entry.base,
    entry.carrier.thenDo (PreservesCarrier.installed installed)⟩

def externalBinder (entry : Entry host site) (domain : Fibrant.{u+1,u} scope.base) : Entry host (site.externalBinder domain) :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.externalBinder domain, domain.family.projection.thenMap entry.base, entry.carrier⟩

def positiveBinder (entry : Entry host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : Entry host binder.opened :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.positiveBinder binder, entry.base, entry.carrier⟩

def read (entry : Entry host finish) (operands : Operands host finish) (names : ResultNames host current)
    (slot : Nat) (arguments : List Operand) : Option (MemberRead host finish (apply (.variable slot) arguments)) :=
  readProgram entry.program entry.route entry.base operands names slot arguments

end Entry

structure Functions (host : Host.{u}) (site : Site P.paths scope) where
  atAddress : Nat → Option (Entry host site)

namespace Functions

def empty (host : Host.{u}) (site : Site P.paths scope) : Functions host site :=
  ⟨fun _ => none⟩

def advance (functions : Functions host site) (installed : Head host site written) : Functions host installed.bound where
  atAddress
    | 0 => (recognize installed).map Entry.install
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.advance installed)

def externalBinder (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) :
    Functions host (site.externalBinder domain) where
  atAddress slot := (functions.atAddress slot).map (fun entry => entry.externalBinder domain)

def positiveBinder (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : Functions host binder.opened where
  atAddress
    | 0 => none
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.positiveBinder binder)

theorem positiveBinder_zero (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : (functions.positiveBinder binder).atAddress 0 = none := rfl

theorem positiveBinder_older (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) (slot : Nat) :
    (functions.positiveBinder binder).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.positiveBinder binder) := rfl

def readWith (functions : Functions host site) (operands : Operands host site) (names : ResultNames host scope) (source : RawTerm) :
    Option (MemberRead host site source) :=
  (parse source).attach.bind fun selected =>
    match selected.val.2 with
    | [] => none
    | _ :: _ =>
      (functions.atAddress selected.val.1).bind fun entry =>
        (entry.read operands names selected.val.1 selected.val.2).map fun accepted =>
          (parse_exact selected.property) ▸ accepted

theorem readWith_empty (operands : Operands host site) (names : ResultNames host scope) (source : RawTerm) :
    (empty host site).readWith operands names source = none := by
  unfold readWith
  cases (parse source).attach with
  | none => rfl
  | some selected =>
    obtain ⟨⟨slot, arguments⟩, parsed⟩ := selected
    cases arguments <;> rfl

theorem readWith_replays (functions : Functions host site) (operands : Operands host site) (names : ResultNames host scope)
    (slot : Nat) (first : Operand) (rest : List Operand) {entry : Entry host site}
    (stored : functions.atAddress slot = some entry)
    {accepted : MemberRead host site (apply (.variable slot) (first :: rest))}
    (selected : entry.read operands names slot (first :: rest) = some accepted) :
    functions.readWith operands names (apply (.variable slot) (first :: rest)) = some accepted := by
  unfold readWith
  rw [Option.attach_eq_some _ ⟨(slot, first :: rest), SignatureNativeInstalledUniverseSpines.parse_apply slot (first :: rest)⟩,
    Option.bind_some]
  change ((functions.atAddress slot).bind fun found => (found.read operands names slot (first :: rest)).map
    (fun value => (parse_exact (SignatureNativeInstalledUniverseSpines.parse_apply slot (first :: rest))) ▸ value)) = some accepted
  rw [stored, Option.bind_some, selected, Option.map_some]

end Functions
end Table

end
end NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpines
