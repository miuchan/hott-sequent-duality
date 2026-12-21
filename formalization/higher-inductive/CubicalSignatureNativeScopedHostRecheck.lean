import CubicalSignatureNativeSupportedApplicationMotive
import CubicalSignatureNativeSupportedApplicationMember
import CubicalSignatureNativeResolvedInstalledCodePath
import CubicalSignatureNativeLexicalApplicationSpines

namespace NatCubical.Glue.Sections.SignatureNativeScopedHostRecheck

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalChartReindex (observeMember)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeCommonArgumentSpine (Cut LocalPayload specializeAt)
open SignatureNativeInstalledCodePathSpines (LexicalPath)
open SignatureNativeInstalledDecodedSpines (LexicalMember lexicalMember lexicalMember_replays)
open SignatureNativeInstalledUniverseSpines (Operand Operands parse)
open SignatureNativeLexicalApplicationSpines (Trace trace_of_elaboration)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawLocalizedCodeJInstalledProducer (TerminalRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeResolvedInstalledCodePath (Geometry)
open SignatureNativeSupportedApplicationMotive (ParameterProfile)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureSurface (Term Synthesized)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {old target : Host.{u}} {scope : Scope.{u}} {site : Site P scope}

/-- Recheck an existing native display in the target lexical host. The
    whole original family, motion and matching remain available. -/
def recheckBody {before : RawTerm} (body : Body old site before) (target : Host.{u}) (after : RawTerm) :
    Option (Body target site after) := by
  classical
  exact (RawTerm.code target scope after).attach.bind fun code =>
    if names : ∀ X, (site.chart X).thenMap body.code.name = (site.chart X).thenMap code.val.name then
      some ⟨code.val, code.property, body.endpoint, body.motion, fun X => (body.names X).trans (names X), body.matching⟩
    else none

theorem recheckBody_replays {before after : RawTerm} (body : Body old site before)
    {code : Term scope.total russellUniverse.{u}} (accepted : RawTerm.code target scope after = some code)
    (names : ∀ X, (site.chart X).thenMap body.code.name = (site.chart X).thenMap code.name) :
    recheckBody body target after =
      some ⟨code, accepted, body.endpoint, body.motion, fun X => (body.names X).trans (names X), body.matching⟩ := by
  classical
  rw [recheckBody, Option.attach_eq_some _ ⟨code, accepted⟩, Option.bind_some, dite_eq_left names]

theorem recheckBody_geometry {before after : RawTerm} (body : Body old site before) {result : Body target site after}
    (accepted : recheckBody body target after = some result) :
    result.endpoint = body.endpoint ∧ HEq result.motion body.motion := by
  unfold recheckBody at accepted
  obtain ⟨code, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · cases Option.some.inj accepted
    exact ⟨rfl, HEq.rfl⟩
  · cases accepted

/-- A rechecked member records the target kernel inference and the
    observation of the same complete section at every model. -/
structure Member (target : Host.{u}) (site : Site P scope) (source : RawTerm) where
  value : LocalPayload site.input
  lexical : LexicalMember target scope source
  observes : ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
    (site.chart X).thenMap (observeMember lexical.member)

def recheckMember (target : Host.{u}) (site : Site P scope) (source : RawTerm) (value : LocalPayload site.input) :
    Option (Member target site source) := by
  classical
  exact (lexicalMember target scope source).bind fun lexical =>
    if observed : ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
      (site.chart X).thenMap (observeMember lexical.member) then some ⟨value, lexical, observed⟩ else none

theorem recheckMember_replays {source : RawTerm} (member : Member target site source) :
    recheckMember target site source member.value = some member := by
  classical
  rw [recheckMember, lexicalMember_replays member.lexical, Option.bind_some, dite_eq_left member.observes]

/-- A check of the final erased reading retains a trace of the actual
    lookup and every cut in the target lexical host. -/
theorem trace_of_erasure {source : RawTerm} {address : Nat} {arguments : List Operand}
    (parsed : parse source = some (address, arguments)) {result : Synthesized scope.total}
    (accepted : (RawTerm.elaborate target scope source).bind Value.eraseCore = some result) :
    ∃ (inferred : Value scope.total) (trace : Trace target scope source inferred),
      inferred.eraseCore = some result ∧ trace.address = address ∧ trace.arguments = arguments := by
  obtain ⟨inferred, inferredAt, erased⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨trace⟩ := trace_of_elaboration parsed inferredAt
  have same := Option.some.inj (trace.parsed.symm.trans parsed)
  exact ⟨inferred, trace, erased, congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem body_trace {source : RawTerm} {address : Nat} {arguments : List Operand}
    (body : Body target site source) (parsed : parse source = some (address, arguments)) :
    ∃ (inferred : Value scope.total) (trace : Trace target scope source inferred),
      inferred.eraseCore = some (.code body.code) ∧ trace.address = address ∧ trace.arguments = arguments :=
  trace_of_erasure parsed (code_iff_erase.mp body.checked)

/-- Ordinary represented operands can be reused under the overlay after
    rechecking both the written type and the actual native section. -/
def recheckMemberRead {generated : SignatureNativePrefixLexicalSites.Site P.paths scope} {before : RawTerm}
    (stored : MemberRead old generated before) (target : Host.{u}) (typeSource source : RawTerm) :
    Option (MemberRead target generated source) := by
  classical
  exact (RawTerm.code target scope typeSource).attach.bind fun code =>
    if names : ∀ X, (stored.type.endpoint.family X).classify = (generated.chart X).thenMap code.val.name then
      (lexicalMember target scope source).bind fun actual =>
        if observed : ∀ X, (generated.chart X).thenMap (observeMember actual.member) =
          (stored.sectionRead.value.native.map X).thenMap (Russell.classifyTotal (stored.type.endpoint.family X)).value then
          let type : Meaning target generated typeSource :=
            ⟨code.val, code.property, Action.ofEndpoint generated stored.type.endpoint names⟩
          have same : type.endpoint = stored.type.endpoint := Action.ofEndpoint_exact generated stored.type.endpoint names
          let native : ValueRead stored.paths target generated source :=
            ⟨actual.inferred, actual.checked, actual.code, actual.member, actual.erased, stored.sectionRead.value.native, observed⟩
          let carried := retagRead same.symm native stored.sectionRead.sectionAt
          some ⟨typeSource, type, same.symm ▸ stored.paths, ⟨carried.val, carried.property⟩⟩
        else none
    else none

theorem recheckMemberRead_available {generated : SignatureNativePrefixLexicalSites.Site P.paths scope}
    {before typeSource source : RawTerm} (stored : MemberRead old generated before)
    {code : Term scope.total russellUniverse.{u}} (typeAt : RawTerm.code target scope typeSource = some code)
    (names : ∀ X, (stored.type.endpoint.family X).classify = (generated.chart X).thenMap code.name)
    (actual : LexicalMember target scope source)
    (observed : ∀ X, (generated.chart X).thenMap (observeMember actual.member) =
      (stored.sectionRead.value.native.map X).thenMap (Russell.classifyTotal (stored.type.endpoint.family X)).value) :
    (recheckMemberRead stored target typeSource source).isSome := by
  classical
  unfold recheckMemberRead
  rw [Option.attach_eq_some _ ⟨code, typeAt⟩, Option.bind_some, dite_eq_left names, lexicalMember_replays actual,
    Option.bind_some, dite_eq_left observed]
  rfl

section Installed

variable {origin : Scope.{u}} {root : SignatureNativePrefixLexicalSites.Site P.paths origin}
  (caller : Site P scope) (project : Morphism caller.input root.input) (base : Map scope.base origin.base)
  (operands : Operands old root) (source : RawTerm) (arguments : List (Cut project))

private def withWrittenCuts {result : Type v} (read : Unit → Option result) : Option result := by
  classical
  exact (parse source).bind fun (_, original) =>
    if arguments.map (·.operand) = original then
      if ParameterProfile caller project base then read () else none
    else none

/-- Traverse the old installed universe recipe with the actual cuts and
    retain its terminal geometry independently of the lexical host. -/
def universeTerminal (entry : SignatureNativeInstalledUniverseSpines.Entry old root) :
    Option (TerminalRead caller.input) :=
  withWrittenCuts caller project base source arguments fun _ =>
    let restriction := SignatureNativeInstalledUniverseSpines.reachedRestriction entry.program entry.route
    let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
    (specializeAt (caller := scope) project restriction coordinates operands entry.program.steps caller.parameter base
      (SignatureNativeInstalledUniverseSpineReplay.initialCursor entry.program entry.route entry.base) arguments).map fun entered =>
        SignatureNativeRawLocalizedCodeJInstalledProducer.terminalRead entry.program entry.route entered caller.supported

def readInstalledUniverse (target : Host.{u}) (entry : SignatureNativeInstalledUniverseSpines.Entry old root) :
    Option (Body target caller source) :=
  (universeTerminal caller project base operands source arguments entry).bind fun terminal =>
    SignatureNativeSupportedApplicationMotive.readTerminal (host := target) caller terminal source

/-- Traverse the old installed code-path recipe, preserving its entire
    signed cylinder and matching independently of the lexical host. -/
def pathTerminal (entry : SignatureNativeInstalledCodePathSpines.Entry old root) : Option (Geometry caller.input) :=
  withWrittenCuts caller project base source arguments fun _ =>
    let restriction := SignatureNativeInstalledCodePathSpines.reachedRestriction entry.program entry.route
    let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
    (specializeAt (caller := scope) project restriction coordinates operands entry.program.opening caller.parameter base
      (SignatureNativeInstalledCodePathSpines.initial entry.program entry.route entry.base) arguments).map fun entered =>
        SignatureNativeResolvedInstalledCodePath.terminalRead entry.program entry.route entered entry.keepsRegular caller.supported

def readInstalledPath (target : Host.{u}) (entry : SignatureNativeInstalledCodePathSpines.Entry old root) :
    Option (SignatureNativeResolvedInstalledMotiveInputs.PathRead (host := target) caller source) :=
  (pathTerminal caller project base operands source arguments entry).bind fun geometry =>
    SignatureNativeResolvedInstalledMotiveInputs.readPath (host := target) caller geometry source

open SignatureNativeSupportedApplicationMember (Reached payload)

/-- Enter the original decoded declaration along the actual native cuts,
    independently of the target lexical host. -/
def decodedCursor (entry : SignatureNativeInstalledDecodedSpines.Entry old root) : Option (Reached caller entry) :=
  withWrittenCuts caller project base source arguments fun _ =>
    let restriction := SignatureNativeInstalledDecodedSpines.reachedRestriction entry.program entry.route
    let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
    specializeAt (caller := scope) project restriction coordinates operands entry.program.steps caller.parameter base
      (SignatureNativeInstalledDecodedSpines.initial entry.program entry.route entry.base) arguments

/-- The overlay must read the entire original installed section on the
    supported caller, including the decoded value over its code. -/
def readInstalledDecodedChecked (target : Host.{u}) (entry : SignatureNativeInstalledDecodedSpines.Entry old root) :
    Option (Member target caller source) :=
  (decodedCursor caller project base operands source arguments entry).bind fun entered =>
    recheckMember target caller source (payload caller entry entered)

def readInstalledDecoded (target : Host.{u}) (entry : SignatureNativeInstalledDecodedSpines.Entry old root) :
    Option (LocalPayload caller.input) :=
  (readInstalledDecodedChecked caller project base operands source arguments target entry).map (·.value)

theorem readInstalledDecodedChecked_geometry (entry : SignatureNativeInstalledDecodedSpines.Entry old root)
    {result : Member target caller source}
    (accepted : readInstalledDecodedChecked caller project base operands source arguments target entry = some result) :
    ∃ entered, decodedCursor caller project base operands source arguments entry = some entered ∧
      result.value = payload caller entry entered := by
  obtain ⟨entered, reached, checked⟩ := Option.bind_eq_some_iff.mp accepted
  change recheckMember target caller source (payload caller entry entered) = some result at checked
  unfold recheckMember at checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  split at checked
  · cases Option.some.inj checked
    exact ⟨entered, reached, rfl⟩
  · cases checked

theorem readInstalledDecoded_exact (entry : SignatureNativeInstalledDecodedSpines.Entry old root)
    {result : LocalPayload caller.input}
    (accepted : readInstalledDecoded caller project base operands source arguments target entry = some result) :
    ∃ (entered : Reached caller entry) (checked : Member target caller source),
      decodedCursor caller project base operands source arguments entry = some entered ∧
      checked.value = result ∧ result = payload caller entry entered := by
  obtain ⟨checked, readAt, exactValue⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨entered, reached, exactPayload⟩ := readInstalledDecodedChecked_geometry caller project base operands source arguments entry readAt
  exact ⟨entered, checked, reached, exactValue, exactValue.symm.trans exactPayload⟩

theorem readInstalledUniverse_geometry (entry : SignatureNativeInstalledUniverseSpines.Entry old root)
    {result : Body target caller source} (accepted : readInstalledUniverse caller project base operands source arguments target entry = some result) :
    ∃ terminal, universeTerminal caller project base operands source arguments entry = some terminal ∧
      result.endpoint = terminal.endpoint ∧ HEq result.motion terminal.motion := by
  obtain ⟨terminal, entered, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  change SignatureNativeSupportedApplicationMotive.readTerminal caller terminal source = some result at accepted
  unfold SignatureNativeSupportedApplicationMotive.readTerminal at accepted
  obtain ⟨read, actual, same⟩ := Option.map_eq_some_iff.mp accepted
  unfold SignatureNativeResolvedInstalledMotiveInputs.readCode at actual
  obtain ⟨_, _, actual⟩ := Option.bind_eq_some_iff.mp actual
  split at actual
  · cases Option.some.inj actual
    cases same
    exact ⟨terminal, entered, rfl, HEq.rfl⟩
  · cases actual

theorem readInstalledPath_geometry (entry : SignatureNativeInstalledCodePathSpines.Entry old root)
    {result : SignatureNativeResolvedInstalledMotiveInputs.PathRead (host := target) caller source}
    (accepted : readInstalledPath caller project base operands source arguments target entry = some result) :
    pathTerminal caller project base operands source arguments entry = some result.geometry := by
  obtain ⟨geometry, entered, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  change SignatureNativeResolvedInstalledMotiveInputs.readPath caller geometry source = some result at accepted
  unfold SignatureNativeResolvedInstalledMotiveInputs.readPath at accepted
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · cases Option.some.inj accepted
    exact entered
  · cases accepted

theorem readInstalledUniverse_sameHost (entry : SignatureNativeInstalledUniverseSpines.Entry old root) :
    readInstalledUniverse caller project base operands source arguments old entry =
      SignatureNativeSupportedApplicationMotive.readWithCutsAt caller project base entry operands source arguments := by
  classical
  unfold readInstalledUniverse universeTerminal withWrittenCuts SignatureNativeSupportedApplicationMotive.readWithCutsAt
  cases h : parse source with
  | none => rfl
  | some answer =>
    rcases answer with ⟨slot, original⟩
    simp only [Option.bind_some]
    by_cases ordered : arguments.map (·.operand) = original
    · simp only [ite_eq_left ordered, dite_eq_left ordered]
      by_cases profile : ParameterProfile caller project base
      · simp only [ite_eq_left profile, dite_eq_left profile]
        cases specializeAt (caller := scope) project (SignatureNativeInstalledUniverseSpines.reachedRestriction entry.program entry.route)
          (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
          (SignatureNativeInstalledUniverseSpineReplay.initialCursor entry.program entry.route entry.base) arguments <;> rfl
      · simp only [ite_eq_right profile, dite_eq_right profile, Option.bind_none]
    · simp only [ite_eq_right ordered, dite_eq_right ordered, Option.bind_none]

theorem readInstalledDecoded_sameHost (entry : SignatureNativeInstalledDecodedSpines.Entry old root) :
    readInstalledDecoded caller project base operands source arguments old entry =
      SignatureNativeSupportedApplicationMember.readWithCutsAt caller project base entry operands source arguments := by
  classical
  unfold readInstalledDecoded readInstalledDecodedChecked decodedCursor withWrittenCuts
    SignatureNativeSupportedApplicationMember.readWithCutsAt
  cases h : parse source with
  | none => rfl
  | some answer =>
    rcases answer with ⟨slot, original⟩
    simp only [Option.bind_some]
    by_cases ordered : arguments.map (·.operand) = original
    · simp only [ite_eq_left ordered]
      by_cases profile : ParameterProfile caller project base
      · simp only [ite_eq_left profile, ite_eq_left (show _ ∧ _ from ⟨ordered, profile⟩)]
        cases specializeAt (caller := scope) project (SignatureNativeInstalledDecodedSpines.reachedRestriction entry.program entry.route)
          (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
          (SignatureNativeInstalledDecodedSpines.initial entry.program entry.route entry.base) arguments with
        | none => rfl
        | some entered =>
          simp only [Option.bind_some, recheckMember, SignatureNativeSupportedApplicationMember.readTerminal]
          cases lexicalMember old scope source with
          | none => rfl
          | some lexical =>
            simp only [Option.bind_some]
            by_cases observed : SignatureNativeSupportedApplicationMember.Observes caller (payload caller entry entered) lexical
            · rw [dite_eq_left observed, ite_eq_left observed]
              rfl
            · rw [dite_eq_right observed, ite_eq_right observed]
              rfl
      · have impossible : ¬ (arguments.map (·.operand) = original ∧ ParameterProfile caller project base) :=
          fun both => profile both.2
        simp only [ite_eq_right profile, ite_eq_right impossible, Option.bind_none, Option.map_none]
    · have impossible : ¬ (arguments.map (·.operand) = original ∧ ParameterProfile caller project base) :=
        fun both => ordered both.1
      simp only [ite_eq_right ordered, ite_eq_right impossible, Option.bind_none, Option.map_none]

theorem path_trace {parsedSource : RawTerm} {address : Nat} {original : List Operand}
    (read : SignatureNativeResolvedInstalledMotiveInputs.PathRead (host := target) caller parsedSource)
    (parsed : parse parsedSource = some (address, original)) :
    ∃ (inferred : Value scope.total) (trace : Trace target scope parsedSource inferred),
      inferred.eraseCore = some (.codePath read.lexical.type read.lexical.path) ∧
        trace.address = address ∧ trace.arguments = original :=
  trace_of_erasure parsed read.lexical.checked

end Installed

end
end NatCubical.Glue.Sections.SignatureNativeScopedHostRecheck
