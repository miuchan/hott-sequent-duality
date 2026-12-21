import CubicalSignatureNativeFreshPositiveUniverse
import CubicalSignatureNativeFreshExternalCertificateAncestry
import CubicalSignatureNativeRawAutomaticDomains

namespace NatCubical.Glue.Sections.SignatureNativeFreshPositiveUniverseTape

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open SignatureNativePrefixArityLimits (pullback left right)
open SignatureNativeArityMotionPullbacks (literalPullback)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativePrefixUniverseShapes (weaken weakenMap)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativeRawTapeCompiler (Head Tape)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawAutomaticDomains (domainsAtIndices)
open SignatureNativeRawMemberCarrierBridge (selectDomain toMember)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeFreshExternalUniverseTape (CertifiedRead KeepsCertificates)
open SignatureNativeFreshExternalCertificateAncestry (tapeKeeps)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeFreshPositiveUniverse (head lowered)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B}

section RestrictedPullback

variable (restriction : Restriction P Q)
  {L R D : Shape P.paths} (leftLeg : Morphism L D) (rightLeg : Morphism R D)
  {S : Shape Q.paths} (first : Morphism S (restriction.shape L)) (last : Morphism S (restriction.shape R))
  (fits : ∀ X, (first.map X).thenMap ((restriction.morphism leftLeg).map X) =
    (last.map X).thenMap ((restriction.morphism rightLeg).map X))

/-- The restricted positive arity still pairs the old input and a
    member chosen in the later model, including both whole motions. -/
def restrictedLift : Morphism S (restriction.shape (pullback leftLeg rightLeg)) where
  map X := (literalPullback (leftLeg.map (restriction.functor.obj X)) (rightLeg.map (restriction.functor.obj X))).lift
    (first.map X) (last.map X) (fits X)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point) (first.natural f))
    (congrArg (fun move => move.apply point) (last.natural f)))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point) (first.preserves f))
    (congrArg (fun move => move.apply point) (last.preserves f)))

theorem restrictedLift_left (X : Q.models.Obj) :
    ((restrictedLift restriction leftLeg rightLeg first last fits).map X).thenMap
      ((restriction.morphism (left leftLeg rightLeg)).map X) = first.map X :=
  (literalPullback (leftLeg.map (restriction.functor.obj X)) (rightLeg.map (restriction.functor.obj X))).lift_left
    (first.map X) (last.map X) (fits X)

theorem restrictedLift_right (X : Q.models.Obj) :
    ((restrictedLift restriction leftLeg rightLeg first last fits).map X).thenMap
      ((restriction.morphism (right leftLeg rightLeg)).map X) = last.map X :=
  (literalPullback (leftLeg.map (restriction.functor.obj X)) (rightLeg.map (restriction.functor.obj X))).lift_right
    (first.map X) (last.map X) (fits X)

end RestrictedPullback

section Route

variable {first last : Scope.{u}}
  (start : Site P.paths first) (finish : Site Q.paths last)

/-- The native ancestry of a still-open positive universe. The route
    retains its earlier arity and naming through both declaration
    installations and external argument openings. -/
structure Route where
  restriction : Restriction P Q
  coordinates : restriction.Coordinates
  arity : Morphism finish.input (restriction.shape start.input)
  keeps : KeepsCertificates restriction

namespace Route

def identity : Route start start where
  restriction := (Replay.identity start).restriction
  coordinates := (Replay.identity start).coordinates
  arity := (Replay.identity start).comparison.arity
  keeps := SignatureNativeFreshExternalCertificateAncestry.identity

variable {start finish} (route : Route start finish)

def advance {host : Host.{u}} {written : RawType} (installed : Head host finish written) :
    Route start installed.bound where
  restriction := route.restriction.thenDo installed.installation.restriction
  coordinates := route.coordinates.thenDo installed.installation.coordinates
  arity := (installed.installation.arity.thenMap (installed.installation.restriction.morphism route.arity)).thenMap
    (Restriction.composeShape route.restriction installed.installation.restriction start.input)
  keeps := SignatureNativeFreshExternalCertificateAncestry.thenDo route.keeps
    (SignatureNativeFreshExternalCertificateAncestry.head installed)

def externalBinder (domain : Fibrant.{u+1,u} last.base) : Route start (finish.externalBinder domain) where
  restriction := route.restriction
  coordinates := route.coordinates
  arity := (oldInput finish.parameter domain).thenMap route.arity
  keeps := route.keeps

/-- A positive opening extends the lexical scope over the same models.
    The earlier native function reads the actual prior arity. -/
def positiveBinder {host : Host.{u}} {written : RawTerm} {code : SignatureSurface.Term last.total russellUniverse.{u}}
    (binder : Positive host finish written code) : Route start binder.opened where
  restriction := route.restriction
  coordinates := route.coordinates
  arity := binder.prior.thenMap route.arity
  keeps := route.keeps

theorem positiveBinder_arity {host : Host.{u}} {written : RawTerm} {code : SignatureSurface.Term last.total russellUniverse.{u}}
    (binder : Positive host finish written code) :
    (route.positiveBinder binder).arity = binder.prior.thenMap route.arity := rfl

def ofTape {host : Host.{u}} {suffix : RawSignature} (tape : Tape host start suffix finish) : Route start finish :=
  ⟨tape.replay.restriction, tape.replay.coordinates, tape.replay.comparison.arity, tapeKeeps tape⟩

end Route
end Route

section Selected

variable {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current} {domainSource argument : RawTerm}
  (domain : CodeRead host site domainSource) (route : Route (head domain).bound finish)
  (slot : Nat) (operand : Member host finish argument)

private abbrev earlier := (head domain).next
private abbrev opening := (positiveSite domain).input
private abbrev restriction := route.restriction
private abbrev source := RawTerm.positiveApply (.variable slot) argument

private abbrev prior :
    Morphism (head domain).bound.input (weaken (opening domain) site.input) :=
  SignatureNativeFreshPositiveUniverse.oldArity domain

private abbrev oldIndex := weakenMap (opening domain) domain.index
private abbrev oldProjection := projection (earlier domain).paths

private abbrev earlierInput :=
  route.arity.thenMap ((restriction domain route).morphism (prior domain))

private def chosenMember : Morphism finish.input ((restriction domain route).shape (totals (earlier domain).paths)) :=
  route.coordinates.total.symm ▸ operand.native

abbrev Fits :=
  ∀ X, ((earlierInput domain route).map X).thenMap (((restriction domain route).morphism (oldIndex domain)).map X) =
    ((chosenMember domain route operand).map X).thenMap (((restriction domain route).morphism (oldProjection domain)).map X)

variable (fits : Fits domain route operand)

/-- Specialize the retained generic universe using the native
    section selected in the final scope. -/
def argumentArity :
    Morphism finish.input ((restriction domain route).shape (weaken (opening domain) (opening domain))) :=
  restrictedLift (restriction domain route) (oldIndex domain) (oldProjection domain)
    (earlierInput domain route) (chosenMember domain route operand) fits

private abbrev universeRead :
    Read (P := earlier domain) host (freshSite (positiveSite domain)) (.variable 0) :=
  ⟨.fresh _, PUnit.unit⟩

abbrev resultFamily :=
  reindex (endpoint (restriction domain route) (universeRead domain).tree.evaluate.endpoint)
    (argumentArity domain route operand fits)

variable {code : SignatureSurface.Term current.total russellUniverse.{u}}
  (checked : RawTerm.code host current (source (argument := argument) slot) = some code)
  (named : ∀ X, ((resultFamily domain route operand fits).family X).classify =
    (finish.chart X).thenMap code.name)

private def meaning : Meaning host finish (source (argument := argument) slot) :=
  ⟨code, checked, Action.ofEndpoint finish (resultFamily domain route operand fits) named⟩

/-- The suffix restriction retains the original universe certificate,
    including its terminal fibres. Specialization follows the full
    member selected at the later scope. -/
def interpretWith : CertifiedRead host finish (source (argument := argument) slot) :=
  let arity := argumentArity domain route operand fits
  let generic := universeRead domain
  let r := restriction domain route
  let same : (meaning domain route slot operand fits checked named).endpoint = resultFamily domain route operand fits :=
    Action.ofEndpoint_exact finish (resultFamily domain route operand fits) named
  let moved := route.keeps (SignatureNativePrefixDecodedDeclarationCertificates.fresh host (positiveSite domain))
  ⟨Read.known (meaning domain route slot operand fits checked named)
      (same.symm ▸ reindexMotions (endpoint r generic.tree.evaluate.endpoint) arity (motions r (generic.tree.motions generic.leaves))),
    (moved.reindex arity (Q.generated_supported finish.generated)
      (Q.generated_supported (SignatureNativeRetainedWrittenBoundaries.site r route.coordinates
        (freshSite (positiveSite domain))).generated)).changeEndpoint same.symm⟩

/-- Read the original shifted function application with the ordinary
    lexical checker and compare its entire name at the chosen native
    argument before returning the retained certificate. -/
def readWith : Option (CertifiedRead host finish (source (argument := argument) slot)) := by
  classical
  exact (RawTerm.code host current (source (argument := argument) slot)).attach.bind fun result =>
    if fits : Fits domain route operand then
      if named : ∀ X, ((resultFamily domain route operand fits).family X).classify =
          (finish.chart X).thenMap result.val.name then
        some (interpretWith domain route slot operand fits result.property named)
      else none
    else none

theorem readWith_replays :
    readWith domain route slot operand = some (interpretWith domain route slot operand fits checked named) := by
  classical
  unfold readWith
  rw [Option.attach_eq_some _ ⟨code, checked⟩, Option.bind_some, dite_eq_left fits, dite_eq_left named]

end Selected

section Tape

variable {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current} {domainSource argument : RawTerm}
  (domain : CodeRead host site domainSource) {suffix : RawSignature}
  (tail : Tape host (head domain).bound suffix finish) (operand : Member host finish argument)

abbrev read := readWith domain (Route.ofTape tail) suffix.length operand

theorem read_replays (fits : Fits domain (Route.ofTape tail) operand)
    {code : SignatureSurface.Term current.total russellUniverse.{u}}
    (checked : RawTerm.code host current (.positiveApply (.variable suffix.length) argument) = some code)
    (named : ∀ X, ((resultFamily domain (Route.ofTape tail) operand fits).family X).classify =
      (finish.chart X).thenMap code.name) :
    read domain tail operand =
      some (interpretWith domain (Route.ofTape tail) suffix.length operand fits checked named) :=
  readWith_replays domain (Route.ofTape tail) suffix.length operand fits checked named

end Tape

section Table

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A retained slot stores the original product and the native route to
    the actual scope where its argument will be read. -/
inductive Entry (host : Host.{u}) :
    {Q : Prefix B} → {last : Scope.{u}} → Site Q.paths last → Nat → Type (u+3) where
  | fresh {first : Scope.{u}} {P : Prefix B} {start : Site P.paths first} {source : RawTerm}
      (domain : CodeRead host start source) : Entry host (head domain).bound 0
  | retained {first last : Scope.{u}} {P Q : Prefix B} {start : Site P.paths first}
      {finish : Site Q.paths last} {source : RawTerm} (domain : CodeRead host start source)
      (route : Route (head domain).bound finish) (slot : Nat) : Entry host finish slot

namespace Entry

def install {written : RawType} {installed : Head host site written}
    (known : SignatureNativeFreshPositiveUniverse.Recognized installed) : Entry host installed.bound 0 :=
  let slot (checked : (source : RawType) × Head host site source) := Entry host checked.2.bound 0
  (known.exactHead ▸ (Entry.fresh known.domain : slot ⟨_, head known.domain⟩) : slot ⟨written, installed⟩)

def advance {slot : Nat} (entry : Entry host site slot) {written : RawType}
    (installed : Head host site written) : Entry host installed.bound (slot + 1) := by
  cases entry with
  | fresh domain => exact .retained domain ((Route.identity (head domain).bound).advance installed) 1
  | retained domain route slot => exact .retained domain (route.advance installed) (slot + 1)

def externalBinder {slot : Nat} (entry : Entry host site slot) (domain : Fibrant.{u+1,u} scope.base) :
    Entry host (site.externalBinder domain) slot := by
  cases entry with
  | fresh original => exact .retained original ((Route.identity (head original).bound).externalBinder domain) 0
  | retained original route slot => exact .retained original (route.externalBinder domain) slot

def positiveBinder {slot : Nat} (entry : Entry host site slot) {written : RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (binder : Positive host site written code) :
    Entry host binder.opened (slot + 1) := by
  cases entry with
  | fresh original => exact .retained original ((Route.identity (head original).bound).positiveBinder binder) 1
  | retained original route slot => exact .retained original (route.positiveBinder binder) (slot + 1)

def read {slot : Nat} (entry : Entry host site slot) {argument : RawTerm} (operand : Member host site argument) :
    Option (CertifiedRead host site (.positiveApply (.variable slot) argument)) :=
  match entry with
  | .fresh domain => SignatureNativeFreshPositiveUniverse.read domain operand
  | .retained domain route slot => readWith domain route slot operand


/-- The argument index comes from the installed product's opened fibre.
    Transport uses its actual native route, including when the index is
    absent from a fresh enumeration of the current arity. -/
def index {slot : Nat} (entry : Entry host site slot) : Morphism site.input (indices P.paths) :=
  match entry with
  | .fresh domain => SignatureNativeFreshPositiveUniverse.targetIndex domain
  | .retained domain route _ =>
    route.arity.thenMap
      (route.coordinates.index ▸ route.restriction.morphism (SignatureNativeFreshPositiveUniverse.targetIndex domain))

/-- Check the recursively interpreted section against this function's
    retained domain index before applying its certified universe. -/
def readSection {slot : Nat} (entry : Entry host site slot)
    {argument : RawTerm} (operand : MemberRead host site argument) :
    Option (CertifiedRead host site (.positiveApply (.variable slot) argument)) :=
  (selectDomain operand (domainsAtIndices operand.type [entry.index])).bind fun selected =>
    entry.read (toMember operand selected.code selected.fits)

end Entry

structure Functions (host : Host.{u}) (site : Site P.paths scope) where
  atAddress : (slot : Nat) → Option (Entry host site slot)

namespace Functions

def empty (host : Host.{u}) (site : Site P.paths scope) : Functions host site :=
  ⟨fun _ => none⟩

/-- Add the newly installed ordinary function and advance retained
    addresses using the actual one-head tape checked by the resolver. -/
def advance (functions : Functions host site) {written : RawType}
    (installed : Head host site written) : Functions host installed.bound where
  atAddress
    | 0 => (SignatureNativeFreshPositiveUniverse.recognize installed).map Entry.install
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.advance installed)

/-- Opening an external binder leaves every lexical function address
    unchanged and pulls the old arity back along the real external
    projection at its argument. -/
def externalBinder (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base) :
    Functions host (site.externalBinder domain) where
  atAddress slot := (functions.atAddress slot).map (fun entry => entry.externalBinder domain)

/-- An opened recursive argument occupies slot zero. Its older
    installed functions retain their native routes at successor slots. -/
def positiveBinder (functions : Functions host site) {written : RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (binder : Positive host site written code) :
    Functions host binder.opened where
  atAddress
    | 0 => none
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.positiveBinder binder)

theorem positiveBinder_zero (functions : Functions host site) {written : RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (binder : Positive host site written code) :
    (functions.positiveBinder binder).atAddress 0 = none := rfl

theorem positiveBinder_older (functions : Functions host site) {written : RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (binder : Positive host site written code) (slot : Nat) :
    (functions.positiveBinder binder).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.positiveBinder binder) := rfl

def read (functions : Functions host site) {argument : RawTerm} (operand : Member host site argument) :
    (function : RawTerm) → Option (CertifiedRead host site (.positiveApply function argument))
  | .variable slot => (functions.atAddress slot).bind (fun entry => entry.read operand)
  | _ => none

def readSection (functions : Functions host site) {argument : RawTerm} (operand : MemberRead host site argument) :
    (function : RawTerm) → Option (CertifiedRead host site (.positiveApply function argument))
  | .variable slot => (functions.atAddress slot).bind (fun entry => entry.readSection operand)
  | _ => none

theorem readSection_replays (functions : Functions host site) {slot : Nat}
    {entry : Entry host site slot} (stored : functions.atAddress slot = some entry)
    {argument : RawTerm} (operand : MemberRead host site argument)
    {returned : CertifiedRead host site (.positiveApply (.variable slot) argument)}
    (accepted : entry.readSection operand = some returned) :
    functions.readSection operand (.variable slot) = some returned := by
  simp only [readSection, stored, Option.bind_some, accepted]

theorem externalBinder_replays (functions : Functions host site) (domain : Fibrant.{u+1,u} scope.base)
    {slot : Nat} {entry : Entry host site slot} (found : functions.atAddress slot = some entry) :
    (functions.externalBinder domain).atAddress slot = some (entry.externalBinder domain) := by
  change (functions.atAddress slot).map (fun entry => entry.externalBinder domain) = _
  rw [found, Option.map_some]

theorem advance_older (functions : Functions host site) {written : RawType}
    (installed : Head host site written) (slot : Nat) :
    (functions.advance installed).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.advance installed) := rfl

theorem advance_fresh (functions : Functions host site) {domainSource argument : RawTerm}
    (domain : CodeRead host site domainSource) (operand : Member host (head domain).bound argument) :
    (functions.advance (head domain)).read operand (.variable 0) =
      SignatureNativeFreshPositiveUniverse.read domain operand := by
  unfold read advance
  rw [SignatureNativeFreshPositiveUniverse.recognize_head]
  rfl

end Functions
end Table

end
end NatCubical.Glue.Sections.SignatureNativeFreshPositiveUniverseTape
