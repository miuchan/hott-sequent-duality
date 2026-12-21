import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativePrefixCodeJSource
import CubicalSignatureNativeRegularRestriction

namespace NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpines

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term LargePathAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (MatchingLine codeIdentityLine codeIdentityLine_graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Checked Identity NamedIdentity Leaf Lowered Opening Positive)
open SignatureNativeMixedHeadInstallation (ancestor terminalGraph freshGraph application_reads_terminal)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints realized)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixRestrictions (Restriction identity_motion ofTelescope_coordinates)
open SignatureNativePrefixUniversePaths (trajectory_projects)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativePrefixCodeLineMatchingGlue (cones)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeInstalledUniverseSpines
  (Cursor Operand Operands apply parse parse_exact parse_apply specialize specialize_consumes)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeRegularRestriction (PreservesRegular)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current}

/-- The two native installations retain the same checked identity shape. -/
inductive Terminal {first last : RawTerm} (site : Site P.paths scope) (header : Header host scope first last) where
  | evaluated : Identity site header → Terminal site header
  | named : NamedIdentity site header → Terminal site header

namespace Terminal

variable {first last : RawTerm} {header : Header host scope first last} (chosen : Terminal site header)

def leaf : Leaf host P (.identity header.lowerRead header.upperRead) site :=
  match chosen with
  | .evaluated data => .identity header data
  | .named data => .namedIdentity header data

def ends : Bool → Endpoint site.input :=
  match chosen with
  | .evaluated data => endpoints site header data.lower data.upper
  | .named data => data.ends

abbrev cylinderArity := (ancestor chosen.leaf).shape (cylinder site.input)

/-- Realize the actual whole family of the selected model at the terminal chart. -/
def whole (X : chosen.leaf.next.models.Obj) : SignatureNativeCodeLineGeometry.Realized
    (SignatureNativeCodeLineGeometry.changeIdentity header.identity (site.chart ((ancestor chosen.leaf).functor.obj X))) := by
  cases chosen with
  | evaluated data => exact realized site header data.lower data.upper X
  | named data => exact realized site header data.lower data.upper X

def display : Endpoint chosen.cylinderArity := by
  cases chosen <;>
    exact ⟨fun X => X.family, fun f => f.native.value, fun _ => rfl, fun _ _ => rfl⟩

theorem display_family (X : chosen.leaf.next.models.Obj) : (chosen.display.family X) = (chosen.whole X).family := by
  cases chosen <;> rfl

private theorem prior_motion {S : Shape P.paths} {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (S.change (P.models.thenDo (P.models.id (P.paths f).apex) (P.models.id (P.paths f).apex))).thenMap (S.motion f) =
      S.motion f :=
  (congrArg (fun arrow => (S.change arrow).thenMap (S.motion f)) (P.models.id_then _)).trans
    (identity_motion (S := S) f)

/-- Both kinds of installation keep the original chosen whole-family motion. -/
def motion : Motions chosen.display := by
  cases chosen with
  | evaluated data =>
    let whole := SignatureNativeMixedCodeLineExtension.wholeTotalWith P
      (endpoints site header data.lower data.upper) data.units (fun f => ready f data.paths)
      (cones P _ (P.generated_supported site.generated) data.matching data.kan)
    exact ⟨whole.motion, fun f => (trajectory_projects f.native).trans
      (congrArg (fun map => (SignatureNativePrefixUniversePaths.apex f.native).projection.thenMap map)
        (prior_motion (S := cylinder site.input) f.native.old).symm),
      whole.motion_lower, whole.motion_upper, whole.motion_graph⟩
  | named data =>
    let whole := SignatureNativeMixedCodeLineNamedExtension.wholeTotal P data.ends data.terminal
      data.motion data.named data.limits
    refine ⟨whole.motion, ?_, whole.motion_lower, whole.motion_upper, whole.motion_graph⟩
    intro X Y f
    let read := SignatureNativePrefixCodeLineNamedPathComparison.displayIso f data.motion data.named
    refine (congrArg read.backward.thenMap (trajectory_projects f.native)).trans ?_
    exact congrArg (fun map =>
      (SignatureNativePrefixCodeLineNamedPathComparison.realigned f data.motion data.named).native.projection.thenMap map)
      (prior_motion (S := cylinder site.input) f.native.old).symm

theorem terminal_reads (X : chosen.leaf.next.models.Obj) :
    (codeIdentityLine header.lower header.upper (terminalGraph chosen.leaf X)).line = (chosen.whole X).line := by
  cases chosen with
  | evaluated data => exact congrArg MatchingLine.line (codeIdentityLine_graph header.lower header.upper _)
  | named data => exact congrArg MatchingLine.line (codeIdentityLine_graph header.lower header.upper _)

end Terminal

/-- A recognized function keeps the original mixed opening and terminal identity. -/
structure Program (host : Host.{u}) (site : Site P.paths scope) (written : RawType) where
  form : TypeForm scope.total
  recipe : Recipe host scope written form
  terminalScope : Scope.{u}
  terminalSite : Site P.paths terminalScope
  first : RawTerm
  last : RawTerm
  header : Header host terminalScope first last
  opening : Opening host P recipe site (.identity header.lowerRead header.upperRead) terminalSite
  chosen : Terminal terminalSite header

namespace Program

variable {written : RawType} (program : Program host site written)

def lowered : Lowered program.recipe site :=
  ⟨program.terminalScope, .codeIdentity program.first program.last, program.header.type,
    .identity program.header.lowerRead program.header.upperRead, program.terminalSite, program.opening, program.chosen.leaf⟩

abbrev checked : Checked (host := host) site written := ⟨program.form, program.recipe, program.lowered⟩

abbrev head : Head host site written := .lowered program.checked

abbrev restriction := ancestor program.chosen.leaf

abbrev coordinates := ofTelescope_coordinates (program.chosen.leaf.prepend (.endAt _))

theorem application_reads (X : program.head.next.models.Obj) :
    (codeIdentityLine program.header.lower program.header.upper
      (applyGraph program.opening (program.restriction.functor.obj X) (freshGraph program.lowered X))).line =
      (program.chosen.whole X).line :=
  (congrArg (fun graph => (codeIdentityLine program.header.lower program.header.upper graph).line)
    (application_reads_terminal program.lowered X)).trans (program.chosen.terminal_reads X)

end Program

private def recognizeChecked {written : RawType} (installed : Checked (host := host) site written) :
    Option {program : Program host site written // program.checked = installed} := by
  rcases installed with ⟨formed, recipe, result⟩
  rcases result with ⟨_, _, _, _, terminal, opening, leaf⟩
  cases leaf with
  | «universe» _ | decoded _ _ => exact none
  | identity header data => exact some ⟨⟨formed, recipe, _, terminal, _, _, header, opening, .evaluated data⟩, rfl⟩
  | namedIdentity header data => exact some ⟨⟨formed, recipe, _, terminal, _, _, header, opening, .named data⟩, rfl⟩

def recognize {written : RawType} (installed : Head host site written) :
    Option {program : Program host site written // program.head = installed} :=
  match installed with
  | .lowered checked => (recognizeChecked checked).map fun chosen => ⟨chosen.val, congrArg Head.lowered chosen.property⟩
  | _ => none

theorem recognize_program {written : RawType} (program : Program host site written) :
    recognize program.head = some ⟨program, rfl⟩ := by
  rcases program with ⟨_, _, _, _, _, _, _, _, chosen⟩
  cases chosen <;> rfl

section Specialization

variable {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)

abbrev reachedRestriction := program.restriction.thenDo route.restriction

def initial (base : Map current.base scope.base) : Cursor (reachedRestriction program route) site finish :=
  ⟨route.arity.thenMap (Restriction.composeShape program.restriction route.restriction site.input), base⟩

def specializeProgram (base : Map current.base scope.base) (operands : Operands host finish)
    (arguments : List Operand) : Option (Cursor (reachedRestriction program route) program.terminalSite finish) :=
  specialize (reachedRestriction program route) (program.coordinates.thenDo route.coordinates)
    operands program.opening (initial program route base) arguments

variable (reached : Cursor (reachedRestriction program route) program.terminalSite finish)

private def cylinderMapAlong {R T : Prefix B} (restriction : Restriction R T)
    {original : Shape R.paths} {caller : Shape T.paths} (arity : Morphism caller (restriction.shape original)) :
    Morphism (cylinder caller) (restriction.shape (cylinder original)) where
  map X := cylinderMap (arity.map X)
  natural f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.natural f)) rfl
  preserves f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.preserves f)) rfl

private def splitRestriction {R T U : Prefix B} (first : Restriction R T) (next : Restriction T U)
    (input : Shape R.paths) : Morphism ((first.thenDo next).shape input) (next.shape (first.shape input)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := ((Restriction.composeShape first next input).preserves f).symm

def cylinderArity : Morphism (cylinder finish.input) (route.restriction.shape program.chosen.cylinderArity) :=
  (cylinderMapAlong (reachedRestriction program route) reached.arity).thenMap
    (splitRestriction program.restriction route.restriction (cylinder program.terminalSite.input))

abbrev specializedDisplay :=
  reindex (endpoint route.restriction program.chosen.display) (cylinderArity program route reached)

/-- Transport the complete path motion of the installed cylinder family to the caller's cylinder. -/
abbrev specializedMotion := reindexMotions (endpoint route.restriction program.chosen.display)
  (cylinderArity program route reached) (motions route.restriction program.chosen.motion)

theorem specializeProgram_consumes (base : Map current.base scope.base) (operands : Operands host finish)
    (arguments : List Operand) (selected : specializeProgram program route base operands arguments = some reached) :
    arguments.length = Opening.binderCount written :=
  (specialize_consumes _ _ _ program.opening selected).trans program.lowered.opened_all

abbrev argumentMap (X : Q.models.Obj) :=
  (reached.arity.map X).thenMap (program.terminalSite.chart ((reachedRestriction program route).functor.obj X))

/-- Specialize the whole chosen small family along the actual arguments, keeping the independent clock. -/
def specialized (X : Q.models.Obj) : SignatureNativeCodeLineGeometry.Realized
    (SignatureNativeCodeLineGeometry.changeIdentity program.header.identity (argumentMap program route reached X)) :=
  (program.chosen.whole (route.restriction.functor.obj X)).reindex (reached.arity.map X)

theorem specialized_family (X : Q.models.Obj) :
    (specializedDisplay program route reached).family X = (specialized program route reached X).family :=
  congrArg (fun family => family.reindex (cylinderMap (reached.arity.map X)))
    (program.chosen.display_family (route.restriction.functor.obj X))

theorem specialized_application (X : Q.models.Obj) :
    (specialized program route reached X).line =
      (codeIdentityLine program.header.lower program.header.upper
        (applyGraph program.opening ((reachedRestriction program route).functor.obj X)
          (freshGraph program.lowered (route.restriction.functor.obj X)))).line.substitute (reached.arity.map X) :=
  ((program.chosen.whole (route.restriction.functor.obj X)).reindex_line (reached.arity.map X)).trans
    (congrArg (fun line => line.substitute (reached.arity.map X))
      (program.application_reads (route.restriction.functor.obj X)).symm)

end Specialization

/-- The original checker's proof of a fully applied code identity. -/
structure LexicalPath (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) where
  type : CodeIdentity scope.total
  path : LargePathAt type
  checked : (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.codePath type path)

abbrev LexicalPath.line {source : RawTerm} (lexical : LexicalPath host scope source) :=
  SignatureLexical.largeLine lexical.type lexical.path

def lexicalPath (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) : Option (LexicalPath host scope source) :=
  ((RawTerm.elaborate host scope source).bind Value.eraseCore).attach.bind fun read =>
    match same : read.val with
    | .codePath type path => some ⟨type, path, read.property.trans (congrArg some same)⟩
    | _ => none

theorem lexicalPath_replays {source : RawTerm} (lexical : LexicalPath host scope source) :
    lexicalPath host scope source = some lexical := by
  unfold lexicalPath
  rw [Option.attach_eq_some _ ⟨.codePath lexical.type lexical.path, lexical.checked⟩, Option.bind_some]

section Read

variable {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)

structure Read (source : RawTerm) where
  reached : Cursor (reachedRestriction program route) program.terminalSite finish
  lexical : LexicalPath host current source
  observes : ∀ X, (specialized program route reached X).line = lexical.line.substitute (finish.chart X)

def readProgram (base : Map current.base scope.base) (operands : Operands host finish)
    (slot : Nat) (arguments : List Operand) : Option (Read program route (apply (.variable slot) arguments)) := by
  classical
  exact (specializeProgram program route base operands arguments).bind fun reached =>
    (lexicalPath host current (apply (.variable slot) arguments)).bind fun lexical =>
      if observes : ∀ X, (specialized program route reached X).line = lexical.line.substitute (finish.chart X) then
        some ⟨reached, lexical, observes⟩
      else none

theorem readProgram_replays (base : Map current.base scope.base) (operands : Operands host finish)
    (slot : Nat) (arguments : List Operand) (read : Read program route (apply (.variable slot) arguments))
    (consumed : specializeProgram program route base operands arguments = some read.reached) :
    readProgram program route base operands slot arguments = some read := by
  classical
  unfold readProgram
  rw [consumed, Option.bind_some, lexicalPath_replays read.lexical, Option.bind_some, dite_eq_left read.observes]

theorem readProgram_consumes (base : Map current.base scope.base) (operands : Operands host finish)
    (slot : Nat) (arguments : List Operand) {read : Read program route (apply (.variable slot) arguments)}
    (selected : readProgram program route base operands slot arguments = some read) :
    arguments.length = Opening.binderCount written := by
  unfold readProgram at selected
  obtain ⟨_, consumed, _⟩ := Option.bind_eq_some_iff.mp selected
  exact specializeProgram_consumes program route _ base operands arguments consumed

private def proofLine {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

/-- A code J using the written application consumes the same complete line at every caller model. -/
theorem Read.observesJ {source start motive method endpoint : RawTerm} (read : Read program route source)
    (elimination : Elimination host current start motive method endpoint source) (X : Q.models.Obj) :
    (specialized program route read.reached X).line = elimination.selected.line.substitute (finish.chart X) := by
  have same : read.lexical.line = elimination.selected.line :=
    Option.some.inj (congrArg (fun value => value.bind proofLine)
      (read.lexical.checked.symm.trans elimination.selected_path_checked))
  exact (read.observes X).trans (congrArg (fun line => line.substitute (finish.chart X)) same)

end Read

section Table

variable {written : RawType}

/-- The installed function and its actual ancestry at the current lexical position. -/
structure Entry (host : Host.{u}) (finish : Site Q.paths current) where
  originPrefix : Prefix B
  originScope : Scope.{u}
  origin : Site originPrefix.paths originScope
  written : RawType
  program : Program host origin written
  route : Route program.head.bound finish
  keepsRegular : PreservesRegular route.restriction
  base : Map current.base originScope.base

structure Packet (host : Host.{u}) (finish : Site Q.paths current) (source : RawTerm) where
  entry : Entry host finish
  value : Read entry.program entry.route source

namespace Packet

variable {source : RawTerm} (packet : Packet host finish source)

abbrev lexical := packet.value.lexical

abbrev whole (X : Q.models.Obj) := specialized packet.entry.program packet.entry.route packet.value.reached X

abbrev display := specializedDisplay packet.entry.program packet.entry.route packet.value.reached

abbrev motion := specializedMotion packet.entry.program packet.entry.route packet.value.reached

abbrev signedDisplay (side : Bool) :=
  reindex packet.display (SignatureNativePrefixCylinders.signed finish.input side)

abbrev signedMotion (side : Bool) :=
  reindexMotions packet.display (SignatureNativePrefixCylinders.signed finish.input side) packet.motion

theorem family_exact (X : Q.models.Obj) : (packet.display.family X) = (packet.whole X).family :=
  specialized_family packet.entry.program packet.entry.route packet.value.reached X

/-- The original checked name determines the whole installed family, with its chosen Kan operations. -/
theorem family_from_checker (X : Q.models.Obj) :
    (packet.display.family X) =
      SignatureNativeCodeLinePullbacks.lineFamily (packet.lexical.line.substitute (finish.chart X)) :=
  (packet.family_exact X).trans ((packet.whole X).line_family.symm.trans
    (congrArg SignatureNativeCodeLinePullbacks.lineFamily (packet.value.observes X)))

theorem signed (X : Q.models.Obj) (side : Bool) :
    (packet.whole X).line.endpoint side = (finish.chart X).thenMap
      (SignatureNativeCodeLineGeometry.signed packet.lexical.type side) := by
  rw [packet.value.observes X]
  cases side <;> rfl

theorem family_at_end (X : Q.models.Obj) (side : Bool) :
    (packet.display.family X).reindex (SignatureNativeCodeLinePullbacks.endpointMap (finish.input.space X) side) =
      Russell.decodeFibrant ((finish.chart X).thenMap (SignatureNativeCodeLineGeometry.signed packet.lexical.type side)) :=
  (congrArg (fun family => family.reindex (SignatureNativeCodeLinePullbacks.endpointMap (finish.input.space X) side))
    (packet.family_exact X)).trans ((packet.whole X).atEnd side |>.trans
      (congrArg Russell.decodeFibrant (((packet.whole X).line_signed side).symm.trans (packet.signed X side))))

theorem observesJ {start motive method endpoint : RawTerm}
    (elimination : Elimination host current start motive method endpoint source) (X : Q.models.Obj) :
    (packet.whole X).line = elimination.selected.line.substitute (finish.chart X) :=
  Read.observesJ _ _ packet.value elimination X

theorem startsJ {start motive method endpoint : RawTerm}
    (elimination : Elimination host current start motive method endpoint source) (X : Q.models.Obj) :
    (packet.whole X).line.endpoint false = (finish.chart X).thenMap elimination.first.name :=
  (congrArg (fun line => line.endpoint false) (packet.observesJ elimination X)).trans
    (congrArg (finish.chart X).thenMap elimination.selected.left_face)

theorem endsJ {start motive method endpoint : RawTerm}
    (elimination : Elimination host current start motive method endpoint source) (X : Q.models.Obj) :
    (packet.whole X).line.endpoint true = (finish.chart X).thenMap elimination.selected.reached.name :=
  (congrArg (fun line => line.endpoint true) (packet.observesJ elimination X)).trans
    (congrArg (finish.chart X).thenMap elimination.selected.right_face)

end Packet

namespace Entry

def install {installed : Head host site written}
    (selected : {program : Program host site written // program.head = installed}) : Entry host installed.bound :=
  let program := selected.val
  let known : Entry host program.head.bound :=
    ⟨P, scope, site, written, program, Route.identity program.head.bound, PreservesRegular.identity _, Map.identityMap _⟩
  selected.property ▸ known

def advance (entry : Entry host site) (installed : Head host site written) : Entry host installed.bound :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.advance installed, entry.keepsRegular.thenDo (SignatureNativeRegularRestriction.head installed), entry.base⟩

def externalBinder (entry : Entry host site) (domain : Fibrant.{u+1,u} scope.base) : Entry host (site.externalBinder domain) :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.externalBinder domain, entry.keepsRegular, domain.family.projection.thenMap entry.base⟩

def positiveBinder (entry : Entry host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : Entry host binder.opened :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.positiveBinder binder, entry.keepsRegular, entry.base⟩

def read (entry : Entry host finish) (operands : Operands host finish) (slot : Nat) (arguments : List Operand) :
    Option (Packet host finish (apply (.variable slot) arguments)) :=
  (readProgram entry.program entry.route entry.base operands slot arguments).map fun value => ⟨entry, value⟩

end Entry

/-- A localized code line retains its own original pair of endpoint
    resolutions and the written route to the present variable table. -/
structure ResolvedEntry (host : Host.{u}) (finish : Site Q.paths current) where
  originPrefix : Prefix B
  originScope : Scope.{u}
  origin : Site originPrefix.paths originScope
  first : RawTerm
  last : RawTerm
  lower : SignatureNativeLocalizedDecodedPoint.Checked host origin first
  upper : SignatureNativeLocalizedDecodedPoint.Checked host origin last
  route : Route (SignatureNativeResolvedCodeIdentityInstallation.bound lower upper) finish
  keepsRegular : PreservesRegular route.restriction

namespace ResolvedEntry

def install {first last : RawTerm}
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
    ResolvedEntry host (Head.resolvedCodeLine lower upper).bound :=
  ⟨P, scope, site, first, last, lower, upper, Route.identity _, PreservesRegular.identity _⟩

def advance (entry : ResolvedEntry host site) (installed : Head host site written) :
    ResolvedEntry host installed.bound :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.first, entry.last, entry.lower, entry.upper,
    entry.route.advance installed, entry.keepsRegular.thenDo (SignatureNativeRegularRestriction.head installed)⟩

def externalBinder (entry : ResolvedEntry host site) (domain : Fibrant.{u+1,u} scope.base) :
    ResolvedEntry host (site.externalBinder domain) :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.first, entry.last, entry.lower, entry.upper,
    entry.route.externalBinder domain, entry.keepsRegular⟩

def positiveBinder (entry : ResolvedEntry host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : ResolvedEntry host binder.opened :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.first, entry.last, entry.lower, entry.upper,
    entry.route.positiveBinder binder, entry.keepsRegular⟩

end ResolvedEntry

structure Functions (host : Host.{u}) (site : Site P.paths scope) where
  atAddress : Nat → Option (Entry host site)
  resolvedAt : Nat → Option (ResolvedEntry host site) := fun _ => none

namespace Functions

def empty (host : Host.{u}) (site : Site P.paths scope) : Functions host site where
  atAddress _ := none

def advance (functions : Functions host site) (installed : Head host site written) : Functions host installed.bound where
  atAddress
    | 0 => (recognize installed).map Entry.install
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.advance installed)
  resolvedAt
    | 0 =>
      match installed with
      | .resolvedCodeLine lower upper => some (ResolvedEntry.install lower upper)
      | _ => none
    | slot + 1 => (functions.resolvedAt slot).map (fun entry => entry.advance installed)

theorem advance_fresh (functions : Functions host site) (installed : Head host site written) :
    (functions.advance installed).atAddress 0 = (recognize installed).map Entry.install := rfl

theorem advance_older (functions : Functions host site) (installed : Head host site written) (slot : Nat) :
    (functions.advance installed).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.advance installed) := rfl

theorem advance_resolved (functions : Functions host site) {first last : RawTerm}
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
    (functions.advance (.resolvedCodeLine lower upper)).resolvedAt 0 = some (ResolvedEntry.install lower upper) := rfl

theorem advance_resolved_older (functions : Functions host site) (installed : Head host site written) (slot : Nat) :
    (functions.advance installed).resolvedAt (slot + 1) =
      (functions.resolvedAt slot).map (fun entry => entry.advance installed) := rfl

def externalBinder (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) :
    Functions host (site.externalBinder domain) where
  atAddress slot := (functions.atAddress slot).map (fun entry => entry.externalBinder domain)
  resolvedAt slot := (functions.resolvedAt slot).map (fun entry => entry.externalBinder domain)

theorem externalBinder_at (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) (slot : Nat) :
    (functions.externalBinder domain).atAddress slot =
      (functions.atAddress slot).map (fun entry => entry.externalBinder domain) := rfl

theorem externalBinder_resolvedAt (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) (slot : Nat) :
    (functions.externalBinder domain).resolvedAt slot =
      (functions.resolvedAt slot).map (fun entry => entry.externalBinder domain) := rfl

def positiveBinder (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : Functions host binder.opened where
  atAddress
    | 0 => none
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.positiveBinder binder)
  resolvedAt
    | 0 => none
    | slot + 1 => (functions.resolvedAt slot).map (fun entry => entry.positiveBinder binder)

theorem positiveBinder_zero (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : (functions.positiveBinder binder).atAddress 0 = none := rfl

theorem positiveBinder_older (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) (slot : Nat) :
    (functions.positiveBinder binder).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.positiveBinder binder) := rfl

theorem positiveBinder_resolvedOlder (functions : Functions host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) (slot : Nat) :
    (functions.positiveBinder binder).resolvedAt (slot + 1) =
      (functions.resolvedAt slot).map (fun entry => entry.positiveBinder binder) := rfl

/-- Read a nonempty written application from its literal function slot. -/
def readWith (functions : Functions host site) (operands : Operands host site) (source : RawTerm) :
    Option (Packet host site source) :=
  (parse source).attach.bind fun chosen =>
    match chosen.val.2 with
    | [] => none
    | _ :: _ =>
      (functions.atAddress chosen.val.1).bind fun entry =>
        (entry.read operands chosen.val.1 chosen.val.2).map fun checked =>
          (parse_exact chosen.property) ▸ checked

theorem readWith_empty (operands : Operands host site) (source : RawTerm) :
    (empty host site).readWith operands source = none := by
  unfold readWith
  cases (parse source).attach with
  | none => rfl
  | some found =>
    obtain ⟨⟨_, arguments⟩, _⟩ := found
    cases arguments <;> rfl

theorem readWith_replays (functions : Functions host site) (operands : Operands host site)
    (slot : Nat) (first : Operand) (rest : List Operand) {entry : Entry host site}
    (stored : functions.atAddress slot = some entry)
    {accepted : Packet host site (apply (.variable slot) (first :: rest))}
    (selected : entry.read operands slot (first :: rest) = some accepted) :
    functions.readWith operands (apply (.variable slot) (first :: rest)) = some accepted := by
  unfold readWith
  rw [Option.attach_eq_some _ ⟨(slot, first :: rest), parse_apply slot (first :: rest)⟩, Option.bind_some]
  change ((functions.atAddress slot).bind fun found => (found.read operands slot (first :: rest)).map
    (fun value => (parse_exact (parse_apply slot (first :: rest))) ▸ value)) = some accepted
  rw [stored, Option.bind_some, selected, Option.map_some]

end Functions
end Table
end
end NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpines
