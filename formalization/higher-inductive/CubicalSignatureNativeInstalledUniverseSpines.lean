import CubicalSignatureNativeFreshPositiveUniverseTape
import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativePrefixDisplayPresentation

namespace NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpines

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening Positive Leaf Lowered Checked)
open SignatureNativeMixedHeadInstallation (ancestor bind freshGraph application_reads_terminal)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism Shape indices totals projection external)
open SignatureNativePrefixRestrictions (Restriction ofTelescope_coordinates)
open SignatureNativePrefixExternalBindings (externalMap externalProjection)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawAutomaticDomains (domainsAtIndices)
open SignatureNativeRawMemberCarrierBridge (selectDomain toMember)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixDecodedMemberSites (includeTotal)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeFreshExternalUniverseTape (CertifiedRead)
open SignatureNativeFreshPositiveUniverseTape (Route restrictedLift)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureExternalProducts (Argument)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}}
  {scope current : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths current}

/-- Preserve the written arguments at their actual positions in the
    application, independently of any history of the function slot. -/
inductive Operand where
  | positive (argument : RawTerm)
  | external (token : Nat)

def Operand.apply (head : RawTerm) : Operand → RawTerm
  | .positive argument => .positiveApply head argument
  | .external token => .externalApply head token

def apply (head : RawTerm) (arguments : List Operand) : RawTerm :=
  arguments.foldl Operand.apply head

def parse : RawTerm → Option (Nat × List Operand)
  | .variable slot => some (slot, [])
  | .positiveApply function argument =>
    (parse function).map fun (slot, arguments) => (slot, arguments ++ [.positive argument])
  | .externalApply function token =>
    (parse function).map fun (slot, arguments) => (slot, arguments ++ [.external token])
  | _ => none

theorem parse_exact {source : RawTerm} {slot : Nat} {arguments : List Operand}
    (found : parse source = some (slot, arguments)) :
    apply (.variable slot) arguments = source := by
  induction source generalizing slot arguments with
  | «variable» slot =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    rfl
  | positiveApply function argument ih _ =>
    obtain ⟨⟨slot, prior⟩, reads, exactCall⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactCall
    unfold apply
    rw [List.foldl_append]
    exact congrArg (fun fn => RawTerm.positiveApply fn argument) (ih reads)
  | externalApply function token ih =>
    obtain ⟨⟨slot, prior⟩, reads, exactCall⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactCall
    unfold apply
    rw [List.foldl_append]
    exact congrArg (fun fn => RawTerm.externalApply fn token) (ih reads)
  | _ => cases found

private theorem parse_extend {head : RawTerm} {slot : Nat} {arguments : List Operand}
    (parsed : parse head = some (slot, arguments)) (remaining : List Operand) :
    parse (apply head remaining) = some (slot, arguments ++ remaining) := by
  induction remaining generalizing head arguments with
  | nil => simpa [apply] using parsed
  | cons next remaining ih =>
    have after : parse (next.apply head) = some (slot, arguments ++ [next]) := by
      cases next <;> simp [Operand.apply, parse, parsed]
    change parse (apply (next.apply head) remaining) = _
    rw [ih after, List.append_assoc, List.singleton_append]

theorem parse_apply (slot : Nat) (arguments : List Operand) :
    parse (apply (.variable slot) arguments) = some (slot, arguments) :=
  parse_extend (arguments := []) rfl arguments

def Operand.rename (addresses : Nat → Nat) : Operand → Operand
  | .positive argument => .positive (term addresses argument)
  | .external token => .external token

private theorem rename_operator (addresses : Nat → Nat) (head : RawTerm) (operand : Operand) :
    term addresses (operand.apply head) = (operand.rename addresses).apply (term addresses head) := by
  cases operand <;> rfl

/-- Lexical weakening keeps external tokens in place and renames every
    recursive operand in the complete written call. -/
theorem rename_apply (addresses : Nat → Nat) (head : RawTerm) (arguments : List Operand) :
    term addresses (apply head arguments) = apply (term addresses head) (arguments.map (Operand.rename addresses)) := by
  induction arguments generalizing head with
  | nil => rfl
  | cons next rest ih =>
    change term addresses (apply (next.apply head) rest) =
      apply ((next.rename addresses).apply (term addresses head)) (rest.map (Operand.rename addresses))
    rw [ih, rename_operator]

theorem rename_spine (addresses : Nat → Nat) (slot : Nat) (arguments : List Operand) :
    parse (term addresses (apply (.variable slot) arguments)) =
      some (addresses slot, arguments.map (Operand.rename addresses)) := by
  rw [rename_apply]
  exact parse_apply _ _

/-- Keep the actual lowering with its universe leaf and all the
    original checked positive and external openings. -/
structure Program (host : Host.{u}) (site : Site P.paths scope) (written : RawType) where
  form : TypeForm scope.total
  recipe : Recipe host scope written form
  terminalScope : Scope.{u}
  terminal : Site P.paths terminalScope
  steps : Opening host P recipe site (.universeType terminalScope) terminal

namespace Program

variable {written : RawType} (program : Program host site written)

def lowered : Lowered program.recipe site :=
  ⟨program.terminalScope, .typeUniverse, .universeType, .universeType program.terminalScope,
    program.terminal, program.steps, .universe program.terminal⟩

abbrev checked : Checked (host := host) site written :=
  ⟨program.form, program.recipe, program.lowered⟩

abbrev head : Head host site written := .lowered program.checked

abbrev restriction := ancestor program.lowered.leaf

abbrev coordinates := ofTelescope_coordinates (program.lowered.leaf.prepend (.endAt _))

/-- The actual installed lexical function, evaluated at all its
    original arguments, recovers the chosen terminal classifier. -/
theorem generic_application (X : program.head.next.models.Obj) :
    universeName (applyGraph program.steps X.old (freshGraph program.lowered X)) =
      X.family.classify :=
  congrArg universeName (application_reads_terminal program.lowered X)

end Program

private def recognizeChecked {written : RawType} (installed : Checked (host := host) site written) :
    Option {program : Program host site written // program.checked = installed} := by
  rcases installed with ⟨formed, recipe, lowered⟩
  rcases lowered with ⟨lastScope, terminal, lastForm, last, atLast, steps, leaf⟩
  cases leaf with
  | «universe» atLast =>
    exact some ⟨⟨formed, recipe, _, atLast, steps⟩, rfl⟩
  | decoded | identity | namedIdentity => exact none

def recognize {written : RawType} (installed : Head host site written) :
    Option {program : Program host site written // program.head = installed} :=
  match installed with
  | .lowered checked =>
    (recognizeChecked checked).map fun selected => ⟨selected.val, congrArg Head.lowered selected.property⟩
  | _ => none

theorem recognize_program {written : RawType} (program : Program host site written) :
    recognize program.head = some ⟨program, rfl⟩ := by
  cases program
  rfl

section Arity

variable (r : Restriction P Q)

/-- A consumed prefix remembers how to read the reached native arity
    and external zone in the actual application scope. -/
structure Cursor {arrived : Scope.{u}} (reached : Site P.paths arrived) (finish : Site Q.paths current) where
  arity : Morphism finish.input (r.shape reached.input)
  base : Map current.base arrived.base

private def fixedInto (A : Context.{u}) :
    Morphism (external Q.paths A) (r.shape (external P.paths A)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves _ := rfl

section External

variable {opened : Scope.{u}} {reached : Site P.paths opened}
  (cursor : Cursor r reached finish) (domain : Fibrant.{u+1,u} opened.base)

private def externalSelected (token : Nat) : Option (Argument (domain.reindex cursor.base)) := by
  classical
  exact (host.external.term current.base token).bind fun answer =>
    if agrees : answer.1 = domain.reindex cursor.base then some (agrees ▸ answer.2)
    else none

private def externalAt (argument : Argument (domain.reindex cursor.base)) :
    Option (Cursor r (reached.externalBinder domain) finish) := by
  classical
  let named := SignatureLargeApplication.externalArgument cursor.base domain argument
  let send := (finish.parameter.thenMap (externalMap named.name)).thenMap (fixedInto r domain.family.total)
  exact if fits : ∀ X, (cursor.arity.map X).thenMap ((r.morphism reached.parameter).map X) =
      (send.map X).thenMap ((r.morphism (externalProjection domain)).map X) then
    some ⟨restrictedLift r reached.parameter (externalProjection domain) cursor.arity send fits, named.name⟩
  else none

def Cursor.externalStep (token : Nat) : Option (Cursor r (reached.externalBinder domain) finish) :=
  (externalSelected (host := host) r cursor domain token).bind (externalAt r cursor domain)

end External

section Positive

variable {opened : Scope.{u}} {reached : Site P.paths opened}
  (coordinates : r.Coordinates) (cursor : Cursor r reached finish)
  {written : RawTerm} (domain : CodeRead host reached written) {argument : RawTerm}
  (member : MemberRead host finish argument)

private def positiveAt (chosen : Member host finish argument) :
    Option (Cursor r (reached.positiveBinder domain.code domain.index domain.agrees) finish) := by
  classical
  let value : Morphism finish.input (r.shape (totals P.paths)) := coordinates.total.symm ▸ chosen.native
  let pr := projection P.paths
  exact if fits : ∀ X, (cursor.arity.map X).thenMap ((r.morphism domain.index).map X) =
      (value.map X).thenMap ((r.morphism pr).map X) then
    some ⟨restrictedLift r domain.index pr cursor.arity value fits, cursor.base⟩
  else none

def Cursor.positiveStep : Option (Cursor r (reached.positiveBinder domain.code domain.index domain.agrees) finish) :=
  let index : Morphism finish.input (indices Q.paths) :=
    cursor.arity.thenMap (coordinates.index ▸ r.morphism domain.index)
  (selectDomain member (domainsAtIndices member.type [index])).bind fun selected =>
    positiveAt r coordinates cursor domain (toMember member selected.code selected.fits)

section Relative

open SignatureNativePrefixSourceIdentity (Endpoint binder prior ends typed)
open SignatureNativePrefixIdentityDisplays (family literalIso reads_projection)

variable {first last : RawTerm} (lower : Endpoint domain first) (upper : Endpoint domain last)

private def relativeDisplay : Presentation (r.morphism (prior domain lower upper)) where
  family X := family (r.functor.obj X) domain.index (ends domain lower upper) (typed domain lower upper (r.functor.obj X))
  read X := (literalIso (r.functor.obj X) domain.index (ends domain lower upper)
    (typed domain lower upper (r.functor.obj X))).symm
  over X := by
    apply Map.equal_of_apply_eq
    intro d point
    let past := r.functor.obj X
    let iso := literalIso past domain.index (ends domain lower upper) (typed domain lower upper past)
    have forward := reads_projection past domain.index (ends domain lower upper) (typed domain lower upper past)
    exact (congrArg (fun map => map.apply (iso.backward.apply point)) forward).symm.trans
      (congrArg (family past domain.index (ends domain lower upper) (typed domain lower upper past)).family.projection.apply
        (iso.forward_backward point))

private theorem equalTotal {first last : SignatureNativePrefixCodeLineModels.Endpoint finish.input}
    (same : first = last) {one : SignatureNativePrefixEndpointTotals.Motions first}
    {two : SignatureNativePrefixEndpointTotals.Motions last} (motions : HEq one two) :
    total first one = total last two := by
  cases same
  exact congrArg (total first) (eq_of_heq motions)

/-- At a member-identity domain, the chosen section must match the pulled
    relative display, including the whole motion of its proof line. -/
def Cursor.relativeStep : Option (Cursor r (binder domain lower upper) finish) := by
  classical
  let display := relativeDisplay r domain lower upper
  let expected := reindex display.endpoint cursor.arity
  let motion := reindexMotions display.endpoint cursor.arity display.motions
  exact if fits : member.type.endpoint = expected ∧ HEq member.paths motion then
    let sectionValue : Morphism finish.input (total expected motion) :=
      equalTotal fits.1 fits.2 ▸ member.sectionRead.value.native
    some ⟨(sectionValue.thenMap (includeTotal display.endpoint display.motions cursor.arity)).thenMap
      display.unpack, cursor.base⟩
  else none

end Relative
end Positive

abbrev Operands (host : Host.{u}) (site : Site Q.paths current) :=
  (source : RawTerm) → Option (MemberRead host site source)

variable (coordinates : r.Coordinates) (operands : Operands host finish)
  {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
  {arrived : Scope.{u}} {last : Site P.paths arrived} {lastType : RawType}
  {lastForm : TypeForm arrived.total} {terminal : Recipe host arrived lastType lastForm}
  (opening : Opening host P recipe site terminal last)

/-- Match each written argument with the corresponding installed
    opening. All cuts use the same current native and lexical scope. -/
def specialize : Cursor r site finish → List Operand → Option (Cursor r last finish) := by
  induction opening with
  | done =>
    exact fun cursor arguments => match arguments with
      | [] => some cursor
      | _ :: _ => none
  | positive _ _ selected _ next =>
    exact fun cursor arguments => match selected, arguments with
      | .fibre domain, .positive argument :: remaining =>
        (operands argument).bind fun member =>
          (Cursor.positiveStep r coordinates cursor domain member).bind fun entered =>
            next entered remaining
      | .relative domain lower upper, .positive argument :: remaining =>
        (operands argument).bind fun member =>
          (Cursor.relativeStep r cursor domain member lower upper).bind fun entered =>
            next entered remaining
      | _, _ => none
  | external _ _ _ _ next =>
    exact fun cursor arguments => match arguments with
      | .external token :: remaining =>
        (Cursor.externalStep (host := host) r cursor _ token).bind fun entered => next entered remaining
      | _ => none

theorem specialize_consumes {cursor : Cursor r site finish} {arguments : List Operand}
    {reached : Cursor r last finish}
    (selected : specialize r coordinates operands opening cursor arguments = some reached) :
    arguments.length = opening.depth := by
  induction opening generalizing arguments with
  | done =>
    cases arguments with
    | nil => rfl
    | cons => cases selected
  | positive _ _ domain _ next =>
    cases arguments with
    | nil => cases domain <;> cases selected
    | cons operand remaining =>
      cases operand with
      | external => cases domain <;> cases selected
      | positive argument =>
        cases domain with
        | fibre =>
          simp only [specialize] at selected
          obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
          obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
          exact congrArg (· + 1) (next selected)
        | relative =>
          simp only [specialize] at selected
          obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
          obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
          exact congrArg (· + 1) (next selected)
  | external _ _ _ _ next =>
    cases arguments with
    | nil => cases selected
    | cons operand remaining =>
      cases operand with
      | positive => cases selected
      | external token =>
        simp only [specialize] at selected
        obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
        exact congrArg (· + 1) (next selected)

end Arity

section Terminal

private def splitRestriction {R : Prefix B} (first : Restriction P Q) (next : Restriction Q R)
    (input : Shape P.paths) :
    Morphism ((first.thenDo next).shape input) (next.shape (first.shape input)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := ((Restriction.composeShape first next input).preserves f).symm

variable {written : RawType} (program : Program host site written)
  (route : Route program.head.bound finish)

abbrev reachedRestriction := program.restriction.thenDo route.restriction

private def initial (base : Map current.base scope.base) :
    Cursor (reachedRestriction program route) site finish :=
  ⟨route.arity.thenMap (Restriction.composeShape program.restriction route.restriction site.input), base⟩

private def terminalNormalization :
    Morphism (program.restriction.shape program.terminal.input)
      (weaken program.terminal.input program.terminal.input) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := by
    let input := program.terminal.input
    let centre := (P.paths f.old).apex
    change input.motion f.old =
      (input.change (P.models.thenDo (P.models.id centre) (P.models.id centre))).thenMap (input.motion f.old)
    rw [P.models.id_then, input.change_id]
    rfl

variable (reached : Cursor (reachedRestriction program route) program.terminal finish)

private def finalArity := (reached.arity.thenMap
  (splitRestriction program.restriction route.restriction program.terminal.input)).thenMap
    (route.restriction.morphism (terminalNormalization program))

private abbrev universeRead :
    Read (P := program.head.next) host (freshSite program.terminal) (.variable 0) :=
  ⟨.fresh _, PUnit.unit⟩

abbrev resultFamily :=
  reindex (endpoint route.restriction (universeRead program).tree.evaluate.endpoint)
    (finalArity program route reached)

open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint)
open SignatureNativePrefixCodeLineModels (Endpoint)

/-- The selected classifier is the actual application of the installed
    graph, pulled to the final arity by the whole consumed argument spine. -/
theorem result_generic (X : Q.models.Obj) :
    ((resultFamily program route reached).family X).classify =
      ((finalArity program route reached).map X).thenMap
        (universeName (applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X)))) := by
  let historical := route.restriction.functor.obj X
  have chosenFamily : (universeRead program).tree.evaluate.endpoint.family historical = historical.family :=
    congrArg (fun (entry : Endpoint (weaken program.terminal.input program.terminal.input)) => entry.family historical)
      (freshUniverse_endpoint host program.terminal)
  exact (classify_reindex _ ((finalArity program route reached).map X)).trans
    (congrArg ((finalArity program route reached).map X).thenMap
      ((congrArg Fibrant.classify chosenFamily).trans (program.generic_application historical).symm))

variable {source : RawTerm} {code : Term current.total russellUniverse.{u}}
  (checked : RawTerm.code host current source = some code)
  (named : ∀ X, ((resultFamily program route reached).family X).classify =
    (finish.chart X).thenMap code.name)

private def meaning : Meaning host finish source :=
  ⟨code, checked, Action.ofEndpoint finish (resultFamily program route reached) named⟩

/-- Specialize the original universe declaration certificate through
    every actual cut and through the whole native ancestry. -/
def certify : CertifiedRead host finish source :=
  let arity := finalArity program route reached
  let generic := universeRead program
  let r := route.restriction
  let same : (meaning program route reached checked named).endpoint = resultFamily program route reached :=
    Action.ofEndpoint_exact finish (resultFamily program route reached) named
  let kept := route.keeps (SignatureNativePrefixDecodedDeclarationCertificates.fresh host program.terminal)
  ⟨Read.known (meaning program route reached checked named)
      (same.symm ▸ reindexMotions (endpoint r generic.tree.evaluate.endpoint) arity (motions r (generic.tree.motions generic.leaves))),
    (kept.reindex arity (Q.generated_supported finish.generated)
      (Q.generated_supported (SignatureNativeRetainedWrittenBoundaries.site r route.coordinates
        (freshSite program.terminal)).generated)).changeEndpoint same.symm⟩

/-- Consume the written arguments from the retained arity and the
    retained external zone in the application scope. -/
def specializeProgram (base : Map current.base scope.base) (operands : Operands host finish)
    (arguments : List Operand) : Option (Cursor (reachedRestriction program route) program.terminal finish) :=
  specialize (reachedRestriction program route) (program.coordinates.thenDo route.coordinates)
    operands program.steps (initial program route base) arguments

theorem specializeProgram_consumes (base : Map current.base scope.base) (operands : Operands host finish)
    (arguments : List Operand)
    (selected : specializeProgram program route base operands arguments = some reached) :
    arguments.length = Opening.binderCount written :=
  (specialize_consumes _ _ _ program.steps selected).trans program.lowered.opened_all

/-- Read the fully applied source in its present lexical chart, then
    compare its whole Russell name with the selected native action. -/
def readProgram (base : Map current.base scope.base) (operands : Operands host finish)
    (slot : Nat) (arguments : List Operand) :
    Option (CertifiedRead host finish (apply (.variable slot) arguments)) := by
  classical
  exact (specializeProgram program route base operands arguments).bind fun reached =>
    (RawTerm.code host current (apply (.variable slot) arguments)).attach.bind fun result =>
      if named : ∀ X, ((resultFamily program route reached).family X).classify =
          (finish.chart X).thenMap result.val.name then
        some (certify program route reached result.property named)
      else none

theorem readProgram_replays (base : Map current.base scope.base) (operands : Operands host finish)
    (slot : Nat) (arguments : List Operand)
    (consumed : specializeProgram program route base operands arguments = some reached)
    {actual : Term current.total russellUniverse.{u}}
    (checkedCall : RawTerm.code host current (apply (.variable slot) arguments) = some actual)
    (agrees : ∀ X, ((resultFamily program route reached).family X).classify =
      (finish.chart X).thenMap actual.name) :
    readProgram program route base operands slot arguments =
      some (certify program route reached checkedCall agrees) := by
  classical
  unfold readProgram
  rw [consumed, Option.bind_some, Option.attach_eq_some _ ⟨actual, checkedCall⟩, Option.bind_some,
    dite_eq_left agrees]

end Terminal

section Table

variable {written : RawType}

/-- The product keeps its whole original opening, the native route from
    the installed head, and the current external-zone map. -/
structure Entry (host : Host.{u}) (finish : Site Q.paths current) where
  originPrefix : Prefix B
  originScope : Scope.{u}
  origin : Site originPrefix.paths originScope
  written : RawType
  program : Program host origin written
  route : Route program.head.bound finish
  base : Map current.base originScope.base

namespace Entry

def install {installed : Head host site written}
    (recognized : {program : Program host site written // program.head = installed}) :
    Entry host installed.bound :=
  let program := recognized.val
  let known : Entry host program.head.bound :=
    ⟨P, scope, site, written, program, Route.identity program.head.bound, Map.identityMap _⟩
  recognized.property ▸ known

def advance (entry : Entry host site) (installed : Head host site written) :
    Entry host installed.bound :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.advance installed, entry.base⟩

def externalBinder (entry : Entry host site) (domain : Fibrant.{u+1,u} scope.base) :
    Entry host (site.externalBinder domain) :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.externalBinder domain, domain.family.projection.thenMap entry.base⟩

def positiveBinder (entry : Entry host site) {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (binder : Positive host site source code) : Entry host binder.opened :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    entry.route.positiveBinder binder, entry.base⟩

def read (entry : Entry host finish) (operands : Operands host finish) (slot : Nat) (arguments : List Operand) :
    Option (CertifiedRead host finish (apply (.variable slot) arguments)) :=
  readProgram entry.program entry.route entry.base operands slot arguments

end Entry

structure Functions (host : Host.{u}) (site : Site P.paths scope) where
  atAddress : Nat → Option (Entry host site)

namespace Functions

def empty (host : Host.{u}) (site : Site P.paths scope) : Functions host site :=
  ⟨fun _ => none⟩

def advance (functions : Functions host site) (installed : Head host site written) :
    Functions host installed.bound where
  atAddress
    | 0 => (recognize installed).map Entry.install
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.advance installed)

theorem advance_fresh (functions : Functions host site) (installed : Head host site written) :
    (functions.advance installed).atAddress 0 = (recognize installed).map Entry.install := rfl

theorem advance_older (functions : Functions host site) (installed : Head host site written) (slot : Nat) :
    (functions.advance installed).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.advance installed) := rfl

def externalBinder (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) :
    Functions host (site.externalBinder domain) where
  atAddress slot := (functions.atAddress slot).map (fun entry => entry.externalBinder domain)

theorem externalBinder_at (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) (slot : Nat) :
    (functions.externalBinder domain).atAddress slot =
      (functions.atAddress slot).map (fun entry => entry.externalBinder domain) := rfl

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

/-- Recover an installed function by its literal source address and
    consume its written mixed application spine. -/
def readWith (functions : Functions host site) (operands : Operands host site) (source : RawTerm) :
    Option (CertifiedRead host site source) :=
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
    obtain ⟨⟨slot, arguments⟩, parsed⟩ := found
    cases arguments <;> rfl

theorem readWith_replays (functions : Functions host site) (operands : Operands host site)
    (slot : Nat) (first : Operand) (rest : List Operand) {entry : Entry host site}
    (stored : functions.atAddress slot = some entry)
    {accepted : CertifiedRead host site (apply (.variable slot) (first :: rest))}
    (selected : entry.read operands slot (first :: rest) = some accepted) :
    functions.readWith operands (apply (.variable slot) (first :: rest)) = some accepted := by
  unfold readWith
  rw [Option.attach_eq_some _ ⟨(slot, first :: rest), parse_apply slot (first :: rest)⟩,
    Option.bind_some]
  change ((functions.atAddress slot).bind fun found => (found.read operands slot (first :: rest)).map
    (fun value => (parse_exact (parse_apply slot (first :: rest))) ▸ value)) = some accepted
  rw [stored, Option.bind_some, selected, Option.map_some]

private def slotOperands (slots : Slots host site) : Operands host site
  | .variable slot => slots.memberAt slot
  | _ => none

def read (functions : Functions host site) (slots : Slots host site) (source : RawTerm) :
    Option (CertifiedRead host site source) :=
  functions.readWith (slotOperands slots) source

end Functions
end Table

end
end NatCubical.Glue.Sections.SignatureNativeInstalledUniverseSpines
