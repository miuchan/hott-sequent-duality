import CubicalSignatureNativeMixedHeadInstallation
import CubicalSignatureNativeCheckedTapeBoundaryReplay
import CubicalSignatureNativeNamedCodeIdentityCertificate
import CubicalSignatureNativeResolvedCodeIdentityInstallation

namespace NatCubical.Glue.Sections.SignatureNativeRawTapeCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Queries Checked)
open SignatureNativeMixedHeadInstallation (bind ancestor bind_reads_earlier)
open SignatureNativePrefixRestrictions (Restriction ofTelescope_coordinates)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeCheckedTapeBoundaryReplay (Installation Replay)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration)
open SignatureNativeCheckedMixedTelescope (lineHeader lineEnds lineBind lineNext)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeWrittenBoundarySubstitution (WrittenAlong recheckWritten)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)

open SignatureNativeResolvedCodeIdentityInstallation
  renaming header → resolvedLineHeader, next → resolvedLineNext, bound → resolvedLineBound,
    installation → resolvedLineInstallation, ends → resolvedLineEnds, terminal → resolvedLineTerminal,
    motion → resolvedLineMotion, names → resolvedLineNames, limits → resolvedLineLimits

universe u v

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {raw : RawTerm}

/-- The represented decoded result may be an independently selected
    earlier family, with the original typed boundary at that family. -/
structure Represented (host : Host.{u}) (site : Site P.paths scope) (raw : RawTerm) where
  tree : CodeDerivation host site raw
  leaves : tree.LeafMotions
  boundary : Boundary tree.evaluate (tree.motions leaves)
  declaration : Declaration tree.evaluate (tree.motions leaves) boundary

structure RepresentedLine (host : Host.{u}) (site : Site P.paths scope) (first last : RawTerm) where
  lower : CodeDerivation host site first
  upper : CodeDerivation host site last
  conditions : Endpoints P (lineEnds lower.evaluate upper.evaluate)

/-- A decoded declaration may install a supported native endpoint whose
    input has been resolved before binding the original checked type. -/
structure ResolvedEndpoint (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  result : Shape P.paths
  display : Endpoint result
  motion : Motions display
  rule : SignatureNativePrefixGuardedEndpoints.Rule display motion
  names : SignatureNativePrefixEndpointPathNames.Naming display motion
  fibres : SignatureNativePrefixGuardedEndpoints.TerminalFibres rule P.terminal.obj
  supported : P.Supported result
  matching : SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport P display
  formed : TypeForm scope.total
  checked : RawType.Derives host scope (.decode source) formed
  bound : Site (SignatureNativePrefixGuardedEndpoints.adjoin rule names fibres supported matching).paths (scope.bind formed)
  argument : Morphism bound.input
    ((SignatureNativePrefixRestrictions.endpointGuard rule names fibres supported matching).shape site.input)
  profile : ∀ X, (argument.map X).thenMap (site.parameter.map X.old) = bound.parameter.map X
  lexical : ∀ X, (bound.chart X).thenMap (baseProjection (scope := scope) formed) =
    (argument.map X).thenMap (site.chart X.old)

namespace ResolvedEndpoint

variable {source : RawTerm} (found : ResolvedEndpoint host site source)

abbrev next :=
  SignatureNativePrefixGuardedEndpoints.adjoin found.rule found.names found.fibres found.supported found.matching

def installation : Installation site found.formed found.bound where
  restriction := SignatureNativePrefixRestrictions.endpointGuard found.rule found.names found.fibres found.supported found.matching
  coordinates := SignatureNativePrefixRestrictions.endpointGuard_coordinates found.rule found.names found.fibres found.supported found.matching
  arity := found.argument
  profile := found.profile
  lexical := found.lexical

end ResolvedEndpoint

/-- An installed head preserves the checked source type even when its
    result is reached by opening a whole product spine. -/
inductive Head (host : Host.{u}) (site : Site P.paths scope) : RawType → Type (u+3) where
  | universe : Head host site .typeUniverse
  | lowered {written} : Checked (host := host) site written → Head host site written
  | represented {code : RawTerm} : Represented host site code → Head host site (.decode code)
  | resolvedEndpoint {code : RawTerm} : ResolvedEndpoint host site code → Head host site (.decode code)
  | codeLine {first last : RawTerm} : RepresentedLine host site first last → Head host site (.codeIdentity first last)
  | namedCodeLine {first last : RawTerm} : SignatureNativeRawNamedCodeIdentity.Checked host site first last →
      Head host site (.codeIdentity first last)
  | resolvedCodeLine {first last : RawTerm}
      (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
      (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
      Head host site (.codeIdentity first last)

namespace Head

variable {written : RawType} (head : Head host site written)

def formation : TypeForm scope.total :=
  match head with
  | .universe => .universeType
  | .lowered checked => checked.formed
  | .represented available => .decoded available.tree.evaluate.code
  | .resolvedEndpoint available => available.formed
  | .codeLine available => (lineHeader available.lower.evaluate available.upper.evaluate).type
  | .namedCodeLine available => available.header.type
  | .resolvedCodeLine lower upper => (resolvedLineHeader lower upper).type

def next : Prefix B :=
  match head with
  | .universe => P.adjoinUniverse site.input
  | .lowered checked => checked.result.next
  | .represented available => SignatureNativePrefixGuardedEndpointSource.next available.declaration
  | .resolvedEndpoint available => available.next
  | .codeLine available => lineNext available.conditions
  | .namedCodeLine available => available.next
  | .resolvedCodeLine lower upper => resolvedLineNext lower upper

def bound : Site head.next.paths (scope.bind head.formation) :=
  match head with
  | .universe => SignatureNativePrefixUniverseSource.bind site
  | .lowered checked => SignatureNativeMixedHeadInstallation.bind checked.result
  | .represented available => SignatureNativePrefixGuardedEndpointSource.bind available.declaration
  | .resolvedEndpoint available => available.bound
  | .codeLine available => lineBind available.conditions
  | .namedCodeLine available => available.bound
  | .resolvedCodeLine lower upper => resolvedLineBound lower upper

def prepend {Q : Prefix B} : Telescope head.next Q → Telescope P Q :=
  match head with
  | .universe => .sort site.input (P.generated_supported site.generated)
  | .lowered checked => checked.result.leaf.prepend
  | .represented available => .endpointGuard available.boundary.rule available.declaration.naming available.declaration.fibres
      (P.generated_supported site.generated) available.declaration.support
  | .resolvedEndpoint available => .endpointGuard available.rule available.names available.fibres available.supported available.matching
  | .codeLine available => SignatureNativeMixedCodeLineEvaluated.telescope P available.conditions
  | .namedCodeLine available => Telescope.namedCodeLine available.ends available.terminal available.motion available.named available.limits
  | .resolvedCodeLine lower upper => Telescope.namedCodeLine (resolvedLineEnds lower upper)
      (resolvedLineTerminal lower upper) (resolvedLineMotion lower upper) (resolvedLineNames lower upper) (resolvedLineLimits lower upper)

theorem length {Q : Prefix B} (tail : Telescope head.next Q) : (head.prepend tail).length = tail.length + 1 := by
  cases head with
  | «universe» => rfl
  | lowered checked => exact checked.result.leaf.prepend_length tail
  | represented _ => rfl
  | resolvedEndpoint _ => rfl
  | codeLine _ => rfl
  | namedCodeLine _ => rfl
  | resolvedCodeLine _ _ => rfl

theorem checks : RawType.Derives host scope written head.formation := by
  cases head with
  | «universe» => exact .typeUniverse scope
  | lowered checked => exact checked.recipe.derives
  | represented available => exact .decode available.tree.checked
  | resolvedEndpoint available => exact available.checked
  | codeLine available => exact .codeIdentity available.lower.checked available.upper.checked
  | namedCodeLine available => exact .codeIdentity available.lower.tree.checked available.upper.tree.checked
  | resolvedCodeLine lower upper => exact .codeIdentity lower.checked upper.checked

/-- The actual binder determines the site comparison also for a full
    product head. Its earlier arity is retained by the terminal model
    extension, while its new lexical value is the curried graph. -/
def installation : Installation site head.formation head.bound := by
  cases head with
  | «universe» => exact Installation.sort site
  | lowered checked =>
    exact ⟨ancestor checked.result.leaf,
      ofTelescope_coordinates (checked.result.leaf.prepend (.endAt _)),
      Morphism.id (bind checked.result).input, fun _ => rfl, bind_reads_earlier checked.result⟩
  | represented available => exact Installation.field available.declaration
  | resolvedEndpoint available => exact available.installation
  | codeLine available => exact Installation.line available.conditions
  | namedCodeLine available =>
    exact ⟨available.restriction, available.coordinates, Morphism.id available.bound.input,
      fun _ => rfl, available.bound_old⟩
  | resolvedCodeLine lower upper => exact resolvedLineInstallation lower upper

end Head

/-- Each step installs the original whole type, while its actual
    terminal leaf adjoins one model declaration at the opened arity. -/
inductive Tape (host : Host.{u}) :
    ∀ {P Q : Prefix B} {first last : Scope.{u}}, Site P.paths first → RawSignature → Site Q.paths last → Type (u+3) where
  | nil {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) : Tape host site [] site
  | cons {P Q : Prefix B} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}
      {written : RawType} {rest : RawSignature} (head : Head host site written) :
      Tape host head.bound rest finish → Tape host site (written :: rest) finish

namespace Tape

variable {P Q : Prefix B} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}
  {written : RawSignature} (tape : Tape host site written finish)

def models : Telescope P Q := by
  induction tape with
  | nil _ => exact .endAt _
  | cons head _ tail => exact head.prepend tail

/-- Concatenate installed declarations at the same reached lexical site. -/
def append {R : Prefix B} {later : Scope.{u}} {stop : Site R.paths later} {suffix : RawSignature}
    (tail : Tape host finish suffix stop) : Tape host site (written ++ suffix) stop := by
  induction tape with
  | nil _ => exact tail
  | cons head _ ih => exact .cons head (ih tail)

theorem model_length : tape.models.length = written.length := by
  induction tape with
  | nil => rfl
  | cons head _ tail =>
    exact (head.length _).trans (congrArg (· + 1) tail)

/-- Every installed head uses the formation returned by the original
    unannotated signature checker, including the entire product. -/
theorem checks (tape : Tape host site written finish) : checkSignature host first written = some last := by
  induction tape with
  | nil => rfl
  | cons head _ tail =>
    exact (SignatureNativePrefixProductBinderSections.checked_head head.checks _).trans tail

variable {R : Prefix B} {prior : Scope.{u}} {origin : Site R.paths prior}

def replayFrom : Replay origin site → Replay origin finish := by
  induction tape with
  | nil _ => exact id
  | cons head _ tail => exact fun previous => tail (previous.extend head.installation)

theorem replayFrom_index (previous : Replay origin site) (slot : Nat) :
    (tape.replayFrom previous).move.rename.index slot = previous.move.rename.index slot + written.length := by
  induction tape with
  | nil => rfl
  | cons head _ tail => exact (tail (previous.extend head.installation)).trans (Nat.add_right_comm _ 1 _)

/-- Installing fields changes the signature zone and keeps its original
    external parameter substitution. -/
theorem replayFrom_admitted {Admits : ∀ {target source : Context.{u}}, Map target source → Prop}
    (previous : Replay origin site) (admitted : Admits previous.move.base) :
    Admits (tape.replayFrom previous).move.base := by
  induction tape with
  | nil => exact admitted
  | cons head _ tail => exact tail (previous.extend head.installation) admitted

def replay : Replay site finish := tape.replayFrom (Replay.identity site)

theorem replay_index (slot : Nat) : tape.replay.move.rename.index slot = slot + written.length :=
  tape.replayFrom_index (Replay.identity site) slot

theorem replay_admitted {Admits : ∀ {target source : Context.{u}}, Map target source → Prop}
    (identity : Admits (Map.identityMap first.base)) : Admits tape.replay.move.base :=
  tape.replayFrom_admitted (Replay.identity site) identity

section BoundaryReplay

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {code : RawTerm} {target : Target entry host site code} {I : Type v} {full : Guard first.base}
  (system : Presentation (motion := motion) target full I)

abbrev retainedBoundary := SignatureNativeRetainedWrittenBoundaries.presentation tape.replay.restriction tape.replay.coordinates system

variable {targetHost : Host.{u}} {Admits : ∀ {Y X : Context.{u}}, Map Y X → Prop}
  (external : Kernel host targetHost Admits) (converts : ConversionReplay host.identity targetHost.identity)
  (applications : ApplicationReads host targetHost Admits) (admitted : Admits tape.replay.move.base)

def recheckedBoundary : WrittenAlong (target := targetHost) tape.replay.comparison (tape.retainedBoundary system) :=
  recheckWritten tape.replay.comparison (tape.retainedBoundary system) external converts applications admitted

variable (read : ∀ i, Rechecks (FaceCheck.originalRead
  ((tape.recheckedBoundary system external converts applications admitted).clauses i)))

/-- Older native boundary maps are transported through the actual
    installed full product heads of the raw tape, including their
    terminal guarded cut. -/
theorem rechecked_boundary :
    ((tape.recheckedBoundary system external converts applications admitted).presentation read).rule.boundary =
      (tape.replay.comparison.onGuard full).thenMap (tape.replay.restriction.morphism system.rule.boundary) :=
  ((tape.recheckedBoundary system external converts applications admitted).native_boundary read).trans
    (congrArg (tape.replay.comparison.onGuard full).thenMap
      (SignatureNativeRetainedWrittenBoundaries.boundary_exact tape.replay.restriction tape.replay.coordinates system))

end BoundaryReplay

end Tape

/-- The semantic query state lives on the actual installed site. The
    successor state can retain checked variables and the chosen native
    charts without annotating the input signature with intermediate sites. -/
structure Resolver (B : Context.{u}) (host : Host.{u}) where
  State : ∀ {P : Prefix B} {scope : Scope.{u}}, Site P.paths scope → Type (u+3)
  queries : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site → Queries host P
  represented : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (code : RawTerm) → Option (Represented host site code)
  codeLine : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (first last : RawTerm) → Option (RepresentedLine host site first last)
  advance : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {head : RawType},
    State site → (installed : Head host site head) → State installed.bound
  resolvedEndpoint : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (source : RawTerm) → Option (ResolvedEndpoint host site source) := fun _ _ => none
  namedLine : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (first last : RawTerm) → Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) := fun _ _ _ => none
  resolvedLine : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (first last : RawTerm) →
      Option (SignatureNativeLocalizedDecodedPoint.Checked host site first ×
        SignatureNativeLocalizedDecodedPoint.Checked host site last) := fun _ _ _ => none
  productFallback : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, State site →
    (written : RawType) → Option (Checked (host := host) site written) := fun _ _ => none

variable (resolver : Resolver B host)

def readHead (state : resolver.State site) (written : RawType) : Option (Head host site written) :=
  let lower (source : RawType) : Option (Head host site source) :=
    (SignatureNativeMixedRecipeCompiler.compile (resolver.queries state) site source).map .lowered
  let product (source : RawType) : Option (Head host site source) :=
    (lower source).orElse fun _ => (resolver.productFallback state source).map Head.lowered
  match written with
  | .typeUniverse => some .universe
  | .decode code =>
    match resolver.represented state code with
    | some field => some (.represented field)
    | none =>
      match resolver.resolvedEndpoint state code with
      | some field => some (.resolvedEndpoint field)
      | none => lower (.decode code)
  | .positiveProduct domain body => product (.positiveProduct domain body)
  | .externalProduct domain body => product (.externalProduct domain body)
  | .codeIdentity first next =>
    match resolver.codeLine state first next with
    | some line => some (.codeLine line)
    | none =>
      match resolver.namedLine state first next with
      | some line => some (.namedCodeLine line)
      | none =>
        match resolver.resolvedLine state first next with
        | some (before, after) => some (.resolvedCodeLine before after)
        | none => lower (.codeIdentity first next)

theorem readHead_resolvedEndpoint (state : resolver.State site) {source : RawTerm}
    {found : ResolvedEndpoint host site source} (ordinary : resolver.represented state source = none)
    (reads : resolver.resolvedEndpoint state source = some found) :
    readHead resolver state (.decode source) = some (.resolvedEndpoint found) := by
  simp only [readHead, ordinary, reads]

theorem readHead_externalLowered (state : resolver.State site) {domain : Nat} {body : RawType}
    {found : Checked (host := host) site (.externalProduct domain body)}
    (selected : SignatureNativeMixedRecipeCompiler.compile (resolver.queries state) site (.externalProduct domain body) = some found) :
    readHead resolver state (.externalProduct domain body) = some (.lowered found) := by
  simp only [readHead, selected, Option.map_some, Option.orElse_some]

theorem readHead_positiveLowered (state : resolver.State site) {domain : RawTerm} {body : RawType}
    {found : Checked (host := host) site (.positiveProduct domain body)}
    (selected : SignatureNativeMixedRecipeCompiler.compile (resolver.queries state) site (.positiveProduct domain body) = some found) :
    readHead resolver state (.positiveProduct domain body) = some (.lowered found) := by
  simp only [readHead, selected, Option.map_some, Option.orElse_some]

structure Result {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (written : RawSignature) where
  finalPrefix : Prefix B
  finalScope : Scope.{u}
  finalSite : Site finalPrefix.paths finalScope
  tape : Tape host site written finalSite
  state : resolver.State finalSite

/-- Iterate the original head checker and its binder-opening compiler
    on the given raw signature. Each recursive call sees the actual new
    model category and the original checker's exact next scope. -/
def compile : ∀ {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope), resolver.State site →
    (written : RawSignature) → Option (Result resolver site written)
  | P, scope, site, state, [] => some ⟨P, scope, site, .nil site, state⟩
  | _, _, _, state, head :: rest => do
    let checked ← readHead resolver state head
    let next ← compile checked.bound (resolver.advance state checked) rest
    return ⟨next.finalPrefix, next.finalScope, next.finalSite, .cons checked next.tape, next.state⟩

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawSignature}

theorem accepted (result : Result resolver site written) : checkSignature host scope written = some result.finalScope :=
  result.tape.checks

theorem one_step_per_declaration (result : Result resolver site written) : result.tape.models.length = written.length :=
  result.tape.model_length

/-- The selected head determines the exact successor state for the
    original unannotated suffix, including the failure case. -/
theorem compile_after_head (state : resolver.State site) {written : RawType}
    {head : Head host site written} (found : readHead resolver state written = some head) (rest : RawSignature) :
    compile resolver site state (written :: rest) =
      (compile resolver head.bound (resolver.advance state head) rest).map
        (fun later => ⟨later.finalPrefix, later.finalScope, later.finalSite, .cons head later.tape, later.state⟩) := by
  rw [compile, found, Option.bind_eq_bind, Option.bind_some]
  cases compile resolver head.bound (resolver.advance state head) rest <;> rfl

/-- Once the current semantic query has supplied the resolved endpoint,
    the ordinary compiler advances through its actual installed lexical
    site and compiles the original remaining declaration list there. -/
theorem compile_resolvedEndpoint_cons (state : resolver.State site) {source : RawTerm}
    {found : ResolvedEndpoint host site source} (ordinary : resolver.represented state source = none)
    (reads : resolver.resolvedEndpoint state source = some found)
    {rest : RawSignature} {tail : Result resolver (Head.resolvedEndpoint found).bound rest}
    (later : compile resolver (Head.resolvedEndpoint found).bound (resolver.advance state (.resolvedEndpoint found)) rest = some tail) :
    compile resolver site state (.decode source :: rest) =
      some ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons (.resolvedEndpoint found) tail.tape, tail.state⟩ := by
  rw [compile, readHead_resolvedEndpoint resolver state ordinary reads, Option.bind_eq_bind, Option.bind_some, later]
  rfl

namespace Tape

variable {Q : Prefix B} {last : Scope.{u}} {finish : Site Q.paths last}

/-- The local completion criterion concerns only the semantic queries
    made on the inspected heads. Each check is at its reached site. -/
def Fits (tape : Tape host site written finish) : resolver.State site → Prop := by
  induction tape with
  | nil _ => exact fun _ => True
  | cons head _ tail =>
    exact fun state => readHead resolver state _ = some head ∧
      tail (resolver.advance state head)

def finalState (tape : Tape host site written finish) : resolver.State site → resolver.State finish := by
  induction tape with
  | nil _ => exact id
  | cons head _ tail => exact fun state => tail (resolver.advance state head)

theorem finalState_append (tape : Tape host site written finish) {R : Prefix B} {later : Scope.{u}} {stop : Site R.paths later}
    {suffix : RawSignature} (tail : Tape host finish suffix stop) (state : resolver.State site) :
    (tape.append tail).finalState resolver state = tail.finalState resolver (tape.finalState resolver state) := by
  induction tape with
  | nil _ => rfl
  | cons head _ ih => exact ih tail (resolver.advance state head)

theorem fits_append (tape : Tape host site written finish) {R : Prefix B} {later : Scope.{u}} {stop : Site R.paths later}
    {suffix : RawSignature} (tail : Tape host finish suffix stop) (state : resolver.State site)
    (prefixFits : tape.Fits resolver state) (suffixFits : tail.Fits resolver (tape.finalState resolver state)) :
    (tape.append tail).Fits resolver state := by
  induction tape with
  | nil _ => exact suffixFits
  | cons head _ ih => exact ⟨prefixFits.1, ih tail (resolver.advance state head) prefixFits.2 suffixFits⟩

/-- Local coverage suffices to compile the whole original raw signature.
    The compiler returns this exact installed tape and its final state. -/
theorem compile_replays (tape : Tape host site written finish) (state : resolver.State site)
    (ready : tape.Fits resolver state) : compile resolver site state written = some ⟨Q, last, finish, tape, tape.finalState resolver state⟩ := by
  induction tape with
  | nil => rfl
  | cons head _ ih =>
    rw [compile, ready.1, Option.bind_eq_bind, Option.bind_some, ih (resolver.advance state head) ready.2]
    rfl

end Tape

/-- Acceptance is exactly coverage of the local semantic decisions at
    the reached prefixes, with the state produced by those decisions. -/
theorem compile_exact : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    {written : RawSignature} (state : resolver.State site) (result : Result resolver site written),
    compile resolver site state written = some result ↔
      result.tape.Fits resolver state ∧ result.tape.finalState resolver state = result.state := by
  intro P scope site written
  induction written generalizing P scope with
  | nil =>
    intro state result
    constructor
    · intro found
      cases Option.some.inj found
      exact ⟨True.intro, rfl⟩
    · rintro ⟨ready, final⟩
      exact (result.tape.compile_replays resolver state ready).trans
        (congrArg (fun state => some { result with state := state }) final)

  | cons head rest ih =>
    intro state result
    constructor
    · intro found
      have ran : (readHead resolver state head).bind (fun checked =>
          (compile resolver checked.bound (resolver.advance state checked) rest).bind fun next =>
            some ⟨next.finalPrefix, next.finalScope, next.finalSite, .cons checked next.tape, next.state⟩) = some result := found
      obtain ⟨checked, selected, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨next, later, exactly⟩ := Option.bind_eq_some_iff.mp ran
      cases Option.some.inj exactly
      obtain ⟨reached, same⟩ := (ih (resolver.advance state checked) next).mp later
      exact ⟨⟨selected, reached⟩, same⟩
    · rintro ⟨ready, final⟩
      exact (result.tape.compile_replays resolver state ready).trans
        (congrArg (fun state => some { result with state := state }) final)

/-- Compiling an accepted extension of an accepted signature gives the
    exact concatenated tape and the state reached by the second run. -/
theorem compile_append (state : resolver.State site) {priorResult : Result resolver site written}
    (accepted : compile resolver site state written = some priorResult) {suffix : RawSignature}
    {tail : Result resolver priorResult.finalSite suffix}
    (continued : compile resolver priorResult.finalSite priorResult.state suffix = some tail) :
    compile resolver site state (written ++ suffix) =
      some ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, priorResult.tape.append tail.tape, tail.state⟩ := by
  obtain ⟨known, reached⟩ := (compile_exact resolver state priorResult).mp accepted
  obtain ⟨available, final⟩ := (compile_exact resolver priorResult.state tail).mp continued
  apply (compile_exact resolver state _).mpr
  refine ⟨priorResult.tape.fits_append resolver tail.tape state known (reached.symm ▸ available), ?_⟩
  rw [Tape.finalState_append, reached]
  exact final

end
end NatCubical.Glue.Sections.SignatureNativeRawTapeCompiler
