import CubicalSignatureNativeResolvedInstalledMotiveInputs
import CubicalSignatureNativeResolvedMemberOpening
import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativeSupportedExternalMotive

namespace NatCubical.Glue.Sections.SignatureNativeSupportedApplicationMotive

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center opened prior chart_prior)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeCommonArgumentSpine (Cut Payload LocalPayload specialize specializeAt)
open SignatureNativeInstalledUniverseSpines (Functions Entry Operands Operand parse reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeRawLocalizedCodeJInstalledProducer (TerminalRead terminalRead)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureNativeResolvedMemberOpening (lexicalScope chart chart_parameters)

universe u

noncomputable section
set_option maxHeartbeats 1400000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {origin current : Scope.{u}}
  {root : SignatureNativePrefixLexicalSites.Site P.paths origin}

section CheckedBody

variable (caller : Site P current)

/-- Use the actual checked code over the full supported chart, keeping
    the installed family's whole action and matching. -/
def readTerminal (native : TerminalRead caller.input) (source : RawTerm) : Option (Body host caller source) :=
  (SignatureNativeResolvedInstalledMotiveInputs.readCode caller native source).map fun read =>
    ⟨read.code, read.checked, read.native.endpoint, read.native.motion, read.observes, read.native.certificate.support⟩

theorem readTerminal_replays (native : TerminalRead caller.input) {source : RawTerm}
    {code : Term current.total russellUniverse.{u}} (accepted : RawTerm.code host current source = some code)
    (names : ∀ X, (native.endpoint.family X).classify = (caller.chart X).thenMap code.name) :
    readTerminal caller native source =
      some (⟨code, accepted, native.endpoint, native.motion, names, native.certificate.support⟩ : Body host caller source) := by
  classical
  unfold readTerminal SignatureNativeResolvedInstalledMotiveInputs.readCode
  rw [Option.attach_eq_some _ ⟨code, accepted⟩, Option.bind_some, dite_eq_left names, Option.map_some]

private def baseMap {original target : Context.{u}} (same : original = target) : Map original target :=
  same ▸ Map.identityMap _

/-- The caller's actual external parameter maps to the retained external
    parameter of the installed declaration. -/
abbrev ParameterProfile (project : Morphism caller.input root.input) (base : Map current.base origin.base) :=
  ∀ X, (caller.parameter.map X).thenMap base = (project.map X).thenMap (root.parameter.map X)

/-- The later supported chart still uses the external zone from which
    the installed function and its written external arguments are read. -/
abbrev ExternalProfile (project : Morphism caller.input root.input) (same : current.base = origin.base) :=
  ParameterProfile caller project (baseMap same)

/-- Follow the historical opening at the written cuts. External tokens
    are checked in the caller's external zone, where they may use the
    parameters of an opened external binder. -/
def readWithCutsAt (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (entry : Entry host root) (operands : Operands host root) (source : RawTerm) (arguments : List (Cut project)) :
    Option (Body host caller source) := by
  classical
  exact (parse source).bind fun (_, original) =>
    if ordered : arguments.map (·.operand) = original then
      if profile : ParameterProfile caller project base then
        let r := reachedRestriction entry.program entry.route
        let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
        (specializeAt (caller := current) project r coordinates operands entry.program.steps caller.parameter base
          (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
            readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source
      else none
    else none

theorem readWithCutsAt_replays (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (entry : Entry host root) (operands : Operands host root) {source : RawTerm} {arguments : List (Cut project)}
    {slot : Nat} {original : List Operand} (parsed : parse source = some (slot, original))
    (ordered : arguments.map (·.operand) = original) (profile : ParameterProfile caller project base)
    {entered : Morphism caller.input ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (selected : specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
      (initialCursor entry.program entry.route entry.base) arguments = some entered)
    {body : Body host caller source}
    (checked : readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source = some body) :
    readWithCutsAt caller project base entry operands source arguments = some body := by
  classical
  rw [readWithCutsAt, parsed, Option.bind_some]
  change (if arguments.map (·.operand) = original then
    if ParameterProfile caller project base then
      (specializeAt (caller := current) project (reachedRestriction entry.program entry.route)
        (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps caller.parameter base
        (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
          readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source
    else none
  else none) = _
  rw [ite_eq_left ordered, ite_eq_left profile, selected, Option.bind_some, checked]

theorem parameterProfile_external (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (profile : ParameterProfile caller project base) (domain : Fibrant.{u+1,u} current.base) :
    ParameterProfile (SignatureNativeSupportedExternalMotive.opened caller domain)
      ((SignatureNativeSupportedExternalMotive.prior caller domain).thenMap project) (domain.family.projection.thenMap base) := by
  intro X
  exact (congrArg (fun map => map.thenMap base)
    (SignatureNativePrefixExternalBindings.binding_square caller.parameter domain X).symm).trans
    (congrArg ((SignatureNativeSupportedExternalMotive.prior caller domain).map X).thenMap (profile X))

theorem parameterProfile_motive {U : Universe P} {code : Term current.total russellUniverse.{u}}
    (center : Center caller U code) (project : Morphism caller.input root.input) (base : Map current.base origin.base)
    (profile : ParameterProfile caller project base) : ParameterProfile (opened center) ((prior center).thenMap project) base :=
  fun X => congrArg ((prior center).map X).thenMap (profile X)

/-- Follow the chosen historical function at the actual written cut
    sequence in the supported caller. Positive arguments may be local
    families on this arity; no generated arity is assumed. -/
def readWithCuts (project : Morphism caller.input root.input) (entry : Entry host root)
    (operands : Operands host root) (source : RawTerm) (arguments : List (Cut project)) :
    Option (Body host caller source) := by
  classical
  exact (parse source).bind fun (_, original) =>
    if ordered : arguments.map (·.operand) = original then
      if same : current.base = origin.base then
        if profile : ExternalProfile caller project same then
          let r := reachedRestriction entry.program entry.route
          let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
          (specialize project r coordinates operands entry.program.steps
            (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
              readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source
        else none
      else none
    else none

theorem readWithCuts_replays (project : Morphism caller.input root.input) (entry : Entry host root)
    (operands : Operands host root) {source : RawTerm} {arguments : List (Cut project)}
    {slot : Nat} {original : List Operand} (parsed : parse source = some (slot, original))
    (ordered : arguments.map (·.operand) = original)
    (same : current.base = origin.base) (profile : ExternalProfile caller project same)
    {entered : Morphism caller.input ((reachedRestriction entry.program entry.route).shape entry.program.terminal.input)}
    (selected : specialize project (reachedRestriction entry.program entry.route)
      (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
      (initialCursor entry.program entry.route entry.base) arguments = some entered)
    {body : Body host caller source}
    (checked : readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source = some body) :
    readWithCuts caller project entry operands source arguments = some body := by
  classical
  rw [readWithCuts, parsed, Option.bind_some]
  change (if arguments.map (·.operand) = original then
    if base : current.base = origin.base then
      if ExternalProfile caller project base then
        (specialize project (reachedRestriction entry.program entry.route)
          (entry.program.coordinates.thenDo entry.route.coordinates) operands entry.program.steps
          (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
            readTerminal caller (terminalRead entry.program entry.route entered caller.supported) source
      else none
    else none
  else none) = _
  rw [ite_eq_left ordered, dite_eq_left same, ite_eq_left profile, selected, Option.bind_some, checked]

end CheckedBody

section Route

variable {source : RawTerm} (earlier : ResolvedMember host root source)

def reboundSite : Site P (lexicalScope earlier) :=
  ⟨earlier.chosen.resolution.arity, earlier.chosen.supported,
    earlier.chosen.resolution.toArgument.thenMap root.parameter, chart earlier, chart_parameters earlier⟩

/-- Recover the supported caller from the true rebound and based
    openings. Both preserve the root external zone and retain the old
    installed local addresses. -/
inductive Route (host : Host.{u}) (root : SignatureNativePrefixLexicalSites.Site P.paths origin) :
    {current : Scope.{u}} → Site P current → Type (u+3) where
  | root : Route host root (Site.ofGenerated root)
  | rebound {source : RawTerm} (earlier : ResolvedMember host root source) : Route host root (reboundSite earlier)
  | motive {current : Scope.{u}} {caller : Site P current} {U : Universe P}
      {code : Term current.total russellUniverse.{u}} (prior : Route host root caller)
      (center : Center caller U code) : Route host root (opened center)

namespace Route

def project : {current : Scope.{u}} → {caller : Site P current} → Route host root caller → Morphism caller.input root.input
  | _, _, .root => Morphism.id _
  | _, _, .rebound earlier => earlier.chosen.resolution.toArgument
  | _, _, .motive old center => (prior center).thenMap old.project

def offset : {current : Scope.{u}} → {caller : Site P current} → Route host root caller → Nat
  | _, _, .root => 0
  | _, _, .rebound _ => 1
  | _, _, .motive old _ => old.offset + 2

def lexical : {current : Scope.{u}} → {caller : Site P current} → Route host root caller → Map current.total origin.total
  | _, _, .root => Map.identityMap _
  | _, _, .rebound earlier => (ScopeWeakening.decoded _ (Term.named earlier.code)).map
  | _, _, .motive (code := code) old _ => (Binder.codes code.name).forget.thenMap old.lexical

/-- The older lexical values retain exactly the sequence of source
    weakenings by which they reached the caller. -/
def oldValue : {current : Scope.{u}} → {caller : Site P current} → Route host root caller → Value origin.total → Value current.total
  | _, _, .root => id
  | _, _, .rebound earlier => Value.weaken (ScopeWeakening.decoded _ (Term.named earlier.code)).map
  | _, _, .motive (code := code) old _ => fun value => (old.oldValue value).weaken (Binder.codes code.name).forget

theorem older : ∀ {current : Scope.{u}} {caller : Site P current} (route : Route host root caller) (slot : Nat),
    current.locals[slot + route.offset]? = (origin.locals[slot]?).map route.oldValue := by
  intro current caller route
  induction route with
  | root =>
    intro slot
    exact (congrFun Option.map_id_fun (origin.locals[slot]?)).symm
  | rebound earlier => exact (ScopeWeakening.decoded _ (Term.named earlier.code)).locals
  | @motive current caller _ code old center prior =>
    intro slot
    change (current.underMotive (Binder.codes code.name)).locals[slot + (old.offset + 2)]? = _
    rw [← Nat.add_assoc]
    exact ((ScopeWeakening.motive current (Binder.codes code.name)).locals (slot + old.offset)).trans
      ((congrArg (Option.map (Value.weaken (Binder.codes code.name).forget)) (prior slot)).trans (Option.map_map _ _ _))

/-- Resolving the written head at a retained address refers to the
    exact old declaration through the actual source weakening. -/
theorem lookup {current : Scope.{u}} {caller : Site P current} (route : Route host root caller) {slot : Nat}
    (retained : route.offset ≤ slot) :
    current.locals[slot]? = (origin.locals[slot - route.offset]?).map route.oldValue :=
  (congrArg (fun index => current.locals[index]?) (Nat.sub_add_cancel retained).symm).trans
    (route.older (slot - route.offset))

theorem chart_project : ∀ {current : Scope.{u}} {caller : Site P current} (route : Route host root caller) (X : P.models.Obj),
    (caller.chart X).thenMap route.lexical = (route.project.map X).thenMap (root.chart X) := by
  intro current caller route
  induction route with
  | root => exact fun _ => rfl
  | rebound earlier => exact SignatureNativeResolvedMemberOpening.chart_prior earlier
  | motive old center priorEq =>
    intro X
    exact (congrArg (fun map => map.thenMap old.lexical) (chart_prior center X)).trans
      (congrArg ((prior center).map X).thenMap (priorEq X))

theorem externalBase : ∀ {current : Scope.{u}} {caller : Site P current},
    Route host root caller → current.base = origin.base
  | _, _, .root => rfl
  | _, _, .rebound _ => rfl
  | _, _, .motive old _ => old.externalBase

theorem externalProfile : ∀ {current : Scope.{u}} {caller : Site P current} (route : Route host root caller),
    ExternalProfile caller route.project route.externalBase := by
  intro current caller route
  induction route with
  | root | rebound => exact fun _ => rfl
  | motive old center priorEq =>
    intro X
    exact congrArg ((prior center).map X).thenMap (priorEq X)

/-- The actual newly rebound member can be used inside its next code
    motive. That opening shifts it two places and pulls its whole section. -/
def localPayload : {current : Scope.{u}} → {caller : Site P current} →
    Route host root caller → (source : RawTerm) → Option (LocalPayload caller.input)
  | _, _, .root, _ => none
  | _, _, .rebound earlier, .variable 0 => some (LocalPayload.ofPayload earlier.chosen.resolution.toArgument earlier.payload)
  | _, _, .rebound _, _ => none
  | _, _, .motive old center, .variable (slot + 2) =>
    (old.localPayload (.variable slot)).map fun payload => payload.pull (prior center)
  | _, _, .motive _ _, _ => none

theorem rebound_localPayload (earlier : ResolvedMember host root source) :
    (Route.rebound earlier).localPayload (.variable 0) =
      some (LocalPayload.ofPayload earlier.chosen.resolution.toArgument earlier.payload) := rfl

theorem motive_localPayload {current : Scope.{u}} {caller : Site P current} {U : Universe P}
    {code : Term current.total russellUniverse.{u}} (old : Route host root caller) (center : Center caller U code) (slot : Nat) :
    (Route.motive old center).localPayload (.variable (slot + 2)) =
      (old.localPayload (.variable slot)).map (fun payload => payload.pull (prior center)) := rfl

end Route
end Route

section Runtime

variable {caller : Site P current} (route : Route host root caller) (functions : Functions host root) (operands : Operands host root)

private def oldMember (source : RawTerm) : Option (LocalPayload caller.input) := by
  classical
  let before := term (fun address => address - route.offset) source
  exact if actual : term (fun address => address + route.offset) before = source then
    (operands before).map fun member => LocalPayload.ofPayload route.project (Payload.ofMember route.project member)
  else none

private def cut (locals : RawTerm → Option (LocalPayload caller.input)) : Operand → Option (Cut route.project)
  | .external token => some (.ordinary (.external token))
  | .positive source =>
    ((route.localPayload source).orElse (fun _ => locals source)).orElse (fun _ => oldMember route operands source) |>.map
      (.localPayload source)

private theorem cut_operand (locals : RawTerm → Option (LocalPayload caller.input)) (source : Operand)
    {actual : Cut route.project} (checked : cut route operands locals source = some actual) : actual.operand = source := by
  cases source with
  | external token => cases checked; rfl
  | positive source =>
    unfold cut at checked
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp checked
    rfl

def resolveCuts (locals : RawTerm → Option (LocalPayload caller.input)) (original : List Operand) :
    Option (List (Cut route.project)) :=
  original.mapM (cut route operands locals)

/-- The payload reader chooses a corresponding native value at each
    written position without changing the source order. -/
theorem resolveCuts_order (locals : RawTerm → Option (LocalPayload caller.input)) {original : List Operand}
    {actual : List (Cut route.project)} (found : resolveCuts route operands locals original = some actual) :
    actual.map (·.operand) = original := by
  induction original generalizing actual with
  | nil => cases found; rfl
  | cons first rest earlier =>
    rw [resolveCuts, List.mapM_cons] at found
    change ((cut route operands locals first).bind fun selected =>
      (resolveCuts route operands locals rest).bind fun tail => some (selected :: tail)) = some actual at found
    obtain ⟨selected, atFirst, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, atRest, found⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj found
    change selected.operand :: tail.map (·.operand) = first :: rest
    rw [cut_operand route operands locals first atFirst, earlier atRest]

/-- Read the actual composite motive in its supported caller. The
    rebound slot and older strict operands keep their native geometry. -/
def readBodyWith (locals : RawTerm → Option (LocalPayload caller.input)) (source : RawTerm) : Option (Body host caller source) :=
  (parse source).bind fun (slot, original) =>
    if route.offset ≤ slot then
      (functions.atAddress (slot - route.offset)).bind fun entry =>
        (resolveCuts route operands locals original).bind fun actual => readWithCuts caller route.project entry operands source actual
    else none

def readBody (source : RawTerm) : Option (Body host caller source) :=
  readBodyWith route functions operands (fun _ => none) source

theorem readBodyWith_replays (locals : RawTerm → Option (LocalPayload caller.input)) {source : RawTerm} {slot : Nat}
    {original : List Operand} (parsed : parse source = some (slot, original)) (retained : route.offset ≤ slot)
    {entry : Entry host root} (stored : functions.atAddress (slot - route.offset) = some entry)
    {actual : List (Cut route.project)} (operandsAt : resolveCuts route operands locals original = some actual)
    {body : Body host caller source} (checked : readWithCuts caller route.project entry operands source actual = some body) :
    readBodyWith route functions operands locals source = some body := by
  rw [readBodyWith, parsed, Option.bind_some]
  change (if route.offset ≤ slot then
    (functions.atAddress (slot - route.offset)).bind fun entry =>
      (resolveCuts route operands locals original).bind fun actual => readWithCuts caller route.project entry operands source actual
    else none) = _
  rw [ite_eq_left retained, stored, Option.bind_some, operandsAt, Option.bind_some, checked]

end Runtime
end
end NatCubical.Glue.Sections.SignatureNativeSupportedApplicationMotive
