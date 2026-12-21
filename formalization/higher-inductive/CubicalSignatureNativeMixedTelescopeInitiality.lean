import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativePrefixUniverseInitiality
import CubicalSignatureNativeDependentSortInitiality
import CubicalSignatureNativePrefixCodeLineEmptyRoofInitiality
import CubicalSignatureNativeMixedTelescopeExample
import CubicalSignatureNativeHeadRoofAdmission
import CubicalSignatureNativeRawTapeCompilerExample

namespace NatCubical.Glue.Sections.SignatureNativeMixedTelescopeInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Guarded Telescope)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (adjoin)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeCodeLineInitiality (emptyFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial nerveContraction)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B}

/-- A strict initial object in the actual model category of an installed prefix. -/
structure InitialModel (P : Prefix B) where
  object : P.models.Obj
  initial : Initial (D := P.models) object

def native (B : Context.{u}) : InitialModel (Prefix.native B) :=
  ⟨SignatureNativeDependentSortInitiality.emptyOver (emptyFamily B),
    SignatureNativeDependentSortInitiality.emptyInitial B⟩

/-- Every degree of this evaluated arity at this particular model is empty. -/
def EmptyInput (point : InitialModel P) (arity : Shape P.paths) : Prop :=
  ∀ {d : Nat}, (arity.space point.object).At d → False

/-- A new universe freely receives the actual empty chosen display on
    its evaluated arity. -/
def sort (point : InitialModel P) (arity : Shape P.paths) : InitialModel (P.adjoinUniverse arity) :=
  ⟨SignatureNativePrefixUniverseInitiality.freeAt arity point.object,
    SignatureNativePrefixUniverseInitiality.initial arity point.initial⟩

section Guarded

variable (point : InitialModel P) (declaration : Guarded P) (empty : EmptyInput point declaration.input)

def guardedModel : declaration.next.models.Obj where
  old := point.object
  value := ⟨fun argument => (empty argument).elim, fun argument _ => (empty argument).elim⟩
  over := Map.equal_of_apply_eq fun argument => (empty argument).elim
  onBoundary := Map.equal_of_apply_eq fun argument => (empty argument.val).elim

/-- If this actual constructor has no inputs at the old initial model,
    its displayed section is forced and the old initiality lifts strictly. -/
def guarded : InitialModel declaration.next where
  object := guardedModel point declaration empty
  initial := {
    arrow target := ⟨point.initial.arrow target.old, Map.equal_of_apply_eq fun argument => (empty argument).elim⟩
    unique target arrow := SignatureNativeGuardedCellModels.Arrow.ext (point.initial.unique target.old arrow.old) }

end Guarded

section Endpoint

open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres)

variable (point : InitialModel P) {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (names : Naming entry motion)
  (fibres : TerminalFibres rule P.terminal.obj) (base : P.Supported D) (support : EndpointSupport P entry)
  (empty : EmptyInput point rule.input)

def endpointModel : (adjoin rule names fibres base support).models.Obj where
  old := point.object
  value := ⟨fun argument => (empty argument).elim, fun argument _ => (empty argument).elim⟩
  over := Map.equal_of_apply_eq fun argument => (empty argument).elim
  onBoundary := Map.equal_of_apply_eq fun argument => (empty argument.val).elim

/-- The same initiality calculation applies to a constructor whose
    result is an arbitrary interpreted endpoint family. -/
def endpoint : InitialModel (adjoin rule names fibres base support) where
  object := endpointModel point rule names fibres base support empty
  initial := {
    arrow target := ⟨point.initial.arrow target.old, Map.equal_of_apply_eq fun argument => (empty argument).elim⟩
    unique target arrow := SignatureNativePrefixGuardedEndpoints.Arrow.ext (point.initial.unique target.old arrow.old) }

/-- A demanding probe over an empty result fibre rules out any extension
    over this very old object. -/
theorem no_model_over {old : P.models.Obj} {d : Nat} (probe : (rule.input.space old).At d)
    (emptyResult : ∀ (value : (entry.family old).family.total.At d),
      (entry.family old).family.projection.apply value = (rule.result.map old).apply probe → False) :
    ¬ ∃ extension : (adjoin rule names fibres base support).models.Obj, extension.old = old := by
  rintro ⟨extension, rfl⟩
  exact emptyResult (extension.value.apply probe) (congrArg (fun map => map.apply probe) extension.over)

end Endpoint

section Line

open SignatureNativePrefixCodeLineModels (Model Arrow category)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (emptyModel emptyWhole_model emptyArrow emptyArrow_ext)

variable (point : InitialModel P) {D : Shape P.paths} (ends : Bool → Endpoint D)

/-- At the old initial model, neither actual endpoint has a member.
    This is a statement about its chosen total, not an equality of codes. -/
def EmptyEnds : Prop :=
  SignatureNativePrefixCodeLineEmptyRoofInitiality.EmptyEnds ends point.object

variable (empty : EmptyEnds point ends)

/-- Construct an empty whole code line with exactly the prescribed chosen
    signed families and their Kan operations. -/
def lineModel : Model ends := emptyModel ends point.object empty

/-- An actual constrained code line with empty endpoint totals at its
    old initial model has a strict initial object. -/
def lineInitial : Initial (D := category ends) (lineModel point ends empty) where
  arrow target := emptyArrow ends (emptyWhole_model ends point.object empty) (point.initial.arrow target.old)
  unique target other := emptyArrow_ext ends (emptyWhole_model ends point.object empty)
    (point.initial.unique target.old other.native.old)

end Line

section Tape

open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres)
open SignatureNativeMixedCodeLineExtension (Ready Cones withCones)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePrefixCodeLineModels (Model Arrow)

/-- Carry strict initiality through the actual installed telescope.
    Each local premise is checked at the initial model reached by the
    preceding heads, rather than at an unrelated fixed model. -/
inductive Carries : {P Q : Prefix B} → Telescope P Q → InitialModel P → InitialModel Q → Type (u+3) where
  | finish {P : Prefix B} (point : InitialModel P) : Carries (.endAt P) point point
  | sort {P Q : Prefix B} {S : Shape P.paths} {supported : P.Supported S}
      {tail : Telescope (P.adjoinUniverse S) Q} {point : InitialModel P} {last : InitialModel Q} :
      Carries tail (sort point S) last → Carries (.sort S supported tail) point last
  | guarded {P Q : Prefix B} {declaration : Guarded P} {tail : Telescope declaration.next Q}
      {point : InitialModel P} {last : InitialModel Q} (empty : EmptyInput point declaration.input) :
      Carries tail (guarded point declaration empty) last → Carries (.guarded declaration tail) point last
  | endpointGuard {P Q : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
      {rule : Rule entry motion} {names : Naming entry motion} {fibres : TerminalFibres rule P.terminal.obj}
      {base : P.Supported D} {support : EndpointSupport P entry}
      {tail : Telescope (adjoin rule names fibres base support) Q} {point : InitialModel P} {last : InitialModel Q}
      (empty : EmptyInput point rule.input) :
      Carries tail (endpoint point rule names fibres base support empty) last →
      Carries (.endpointGuard rule names fibres base support tail) point last
  | codeLine {P Q : Prefix B} {D : Shape P.paths} {ends : Bool → Endpoint D} {ready : Ready P ends}
      {tail : Telescope (SignatureNativeMixedCodeLineExtension.adjoin P ends ready) Q}
      {point : InitialModel P} {last : InitialModel Q} (empty : EmptyEnds point ends) :
      Carries tail ⟨lineModel point ends empty, lineInitial point ends empty⟩ last →
      Carries (.codeLine ends ready tail) point last
  | repairedCodeLine {P Q : Prefix B} {D : Shape P.paths} {ends : Bool → Endpoint D}
      {unitEnds : ∀ side, (ends side).family P.terminal.obj = unitFamily (D.space P.terminal.obj)}
      {paths : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f} {cones : Cones P ends}
      {tail : Telescope (withCones P ends unitEnds paths cones) Q}
      {point : InitialModel P} {last : InitialModel Q} (empty : EmptyEnds point ends) :
      Carries tail ⟨lineModel point ends empty, lineInitial point ends empty⟩ last →
      Carries (.repairedCodeLine ends unitEnds paths cones tail) point last
  | namedCodeLine {P Q : Prefix B} {D : Shape P.paths} {ends : Bool → Endpoint D}
      {terminal : SignatureNativeMixedCodeLineNamedExtension.TerminalChoice P ends}
      {motion : ∀ side, Motions (ends side)} {named : ∀ side, Naming (ends side) (motion side)}
      {cones : Cones P ends}
      {tail : Telescope (SignatureNativeMixedCodeLineNamedExtension.withNamed P ends terminal motion named cones) Q}
      {point : InitialModel P} {last : InitialModel Q} (empty : EmptyEnds point ends) :
      Carries tail ⟨lineModel point ends empty, lineInitial point ends empty⟩ last →
      Carries (.namedCodeLine ends terminal motion named cones tail) point last

namespace Carries

/-- Composition follows the actual telescope append, retaining the
    reached model at the cut. -/
def append {P Q R : Prefix B} {first : Telescope P Q} {last : Telescope Q R}
    {start : InitialModel P} {middle : InitialModel Q} {finish : InitialModel R}
    (prior : Carries first start middle) (next : Carries last middle finish) :
    Carries (first.append last) start finish := by
  induction prior with
  | finish _ => exact next
  | sort _ ih => exact .sort (ih next)
  | guarded empty _ ih => exact .guarded empty (ih next)
  | endpointGuard empty _ ih => exact .endpointGuard empty (ih next)
  | codeLine empty _ ih => exact .codeLine empty (ih next)
  | repairedCodeLine empty _ ih => exact .repairedCodeLine empty (ih next)
  | namedCodeLine empty _ ih => exact .namedCodeLine empty (ih next)

def reached {tape : Telescope P Q} {start : InitialModel P} {last : InitialModel Q}
    (_ : Carries tape start last) : InitialModel Q := last

end Carries

/-- Contract every degree of the actual marked roof nerve at the
    reached strict initial model. -/
def contract {tape : Telescope P Q} {start : InitialModel P} {last : InitialModel Q}
    (carried : Carries tape start last) (target : Q.models.Obj) :=
  let reached := carried.reached
  nerveContraction reached.initial Q.Marked (Q.identityMarked reached.object) target

section Raw

open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Resolver Result)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawSignature} {resolver : Resolver B host} (result : Result resolver site written)

/-- In particular the endpoint is the terminal model category returned
    by the original raw telescope compiler, not a semantic replacement. -/
def contractRaw {start : InitialModel P} {last : InitialModel result.finalPrefix}
    (carried : Carries result.tape.models start last) (target : result.finalPrefix.models.Obj) :=
  contract carried target

end Raw
end Tape

section GuardedExample

open SignatureNativeMixedTelescopeExample (sortArity firstPoint loop lastArity telescope)

variable (B : Context.{u})

private abbrev firstSort := sort (native B) (sortArity B)

private theorem pointEmpty : EmptyInput (firstSort B) (firstPoint B).input :=
  fun point => point.2.elim

private abbrev firstGuard := guarded (firstSort B) (firstPoint B) (pointEmpty B)

private theorem loopEmpty : EmptyInput (firstGuard B) (loop (firstPoint B)).input :=
  fun point => pointEmpty B point.1

private abbrev secondGuard := guarded (firstGuard B) (loop (firstPoint B)) (loopEmpty B)

/-- The actual universe–point–guarded loop–universe telescope has an
    initial model, including the chosen loop on both original signed faces. -/
def mixedInitial : InitialModel ((SignatureNativeMixedTelescopeExample.afterLoop B).adjoinUniverse (lastArity B)) :=
  sort (secondGuard B) (lastArity B)

def mixedCarries : Carries (telescope B) (native B) (mixedInitial B) :=
  .sort (.guarded (pointEmpty B) (.guarded (loopEmpty B) (.sort (.finish (mixedInitial B)))))

def mixedRoofContraction (target : ((SignatureNativeMixedTelescopeExample.afterLoop B).adjoinUniverse (lastArity B)).models.Obj) :=
  contract (mixedCarries B) target

end GuardedExample

section RawExample

open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Tape Head Result compile)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeLineKanRealignment (checkedLine)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshSite freshUniverse freshUniverse_endpoint retainUniverse retainUniverse_endpoint)
open SignatureNativeHeadRoofAdmission (Admitted representedLineOfVertices)
open SignatureNativeCodeSlotResolver (resolver)
open SignatureNativeRawTapeCompilerExample (emptyFaces)

variable (point : InitialModel P) {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u})

def lineSignature : RawSignature :=
  [.typeUniverse, .typeUniverse, .codeIdentity (.variable 0) (.variable 1)]

private abbrev newer := CodeDerivation.fresh (host := host) (P := P.adjoinUniverse site.input) (freshSite site)
private abbrev older := (CodeDerivation.fresh (host := host) (P := P) site).retainUniverse
private abbrev firstHead : Head host site .typeUniverse := .universe
private abbrev secondHead : Head host (firstHead site host).bound .typeUniverse := .universe

private abbrev conditions :=
  checkedLine (newer site host) (older site host) PUnit.unit PUnit.unit PUnit.unit PUnit.unit True.intro True.intro

private abbrev line := SignatureNativeRawTapeCompiler.RepresentedLine.mk
  (newer site host) (older site host) (conditions site host)

private abbrev codeHead : Head host (secondHead site host).bound (.codeIdentity (.variable 0) (.variable 1)) :=
  .codeLine (line site host)

def lineTape :=
  Tape.cons (firstHead site host)
    (Tape.cons (secondHead site host)
      (Tape.cons (codeHead site host) (.nil (codeHead site host).bound)))

private abbrev initialFirst := sort point site.input
private abbrev initialSecond := sort (initialFirst point site) (freshSite site).input

private abbrev firstObject (start : P.models.Obj) := SignatureNativePrefixUniverseInitiality.freeAt site.input start

private abbrev secondObject (start : P.models.Obj) :=
  SignatureNativePrefixUniverseInitiality.freeAt (freshSite site).input (firstObject site start)

private theorem newEmpty (start : P.models.Obj) {d : Nat} (value : ((freshUniverse host (freshSite site)).endpoint.family
    (secondObject site start)).family.total.At d) : False := by
  rw [freshUniverse_endpoint] at value
  exact value.2.elim

private theorem oldEmpty (start : P.models.Obj) {d : Nat} (value : ((retainUniverse (freshUniverse host site)).endpoint.family
    (secondObject site start)).family.total.At d) : False := by
  rw [retainUniverse_endpoint] at value
  change ((freshUniverse host site).endpoint.family (firstObject site start)).family.total.At d at value
  rw [freshUniverse_endpoint] at value
  exact value.2.elim

private abbrev ends :=
  lineEnds (old := (secondHead site host).next) (site := (secondHead site host).bound)
    (newer site host).evaluate (older site host).evaluate

private theorem endsEmpty (start : P.models.Obj) :
    SignatureNativePrefixCodeLineEmptyRoofInitiality.EmptyEnds (ends site host) (secondObject site start) := by
  intro side d value
  cases side
  · exact newEmpty site host start value
  · exact oldEmpty site host start value

/-- The checked raw tape for two universe names and their line admits an
    actual initial object, still carrying the original chosen signed
    families of the installed endpoint extension. -/
def lineInitialModel : InitialModel (codeHead site host).next :=
  ⟨lineModel (initialSecond point site) (ends site host) (endsEmpty site host point.object),
    lineInitial (initialSecond point site) (ends site host) (endsEmpty site host point.object)⟩

def lineCarries : Carries (lineTape site host).models point (lineInitialModel point site host) :=
  .sort (.sort (.repairedCodeLine
    (paths := fun arrow => SignatureNativePrefixCodeLineEndpointPaths.ready arrow (conditions site host).paths)
    (endsEmpty site host point.object) (.finish (lineInitialModel point site host))))

theorem lineTape_checks :
    checkSignature host scope lineSignature = some ((scope.bind (firstHead site host).formation).bind
      (secondHead site host).formation |>.bind (codeHead site host).formation) :=
  (lineTape site host).checks

def rawLineRoofContraction (target : (codeHead site host).next.models.Obj) :=
  contract (lineCarries point site host) target

private abbrev driver := resolver (emptyFaces B host)

private abbrev seed : (driver host).State site := ⟨fun _ => none⟩

private theorem fits : (lineTape site host).Fits (driver host) (seed site host) :=
  ⟨rfl, rfl, rfl, True.intro⟩

def lineCompilation : Result (driver host) site lineSignature :=
  ⟨_, _, _, lineTape site host, (lineTape site host).finalState (driver host) (seed site host)⟩

theorem lineCompiles : compile (driver host) site (seed site host) lineSignature = some (lineCompilation site host) :=
  (lineTape site host).compile_replays (driver host) (seed site host) (fits site host)

/-- The real driver reads both universe codes and installs their line.
    Its model uses only the earlier contractions and the empty endpoints
    obtained from those two new universe declarations. -/
def lineAdmission (prior : SignatureNativeRawRoofInitiality.Model P) :
    Admitted host (lineTape site host) prior :=
  .cons PUnit.unit (.cons PUnit.unit (.cons
    (representedLineOfVertices (line site host) _ (fun value => value.2.elim) (fun value => value.2.elim)) (.nil _)))

def lineCompiledModel (prior : SignatureNativeRawRoofInitiality.Model P) :
    SignatureNativeRawRoofInitiality.Model (lineCompilation site host).finalPrefix := (lineAdmission site host prior).model

theorem lineCompiledModel_retains (prior : SignatureNativeRawRoofInitiality.Model P) :
    (lineCompiledModel site host prior).object.old.old.old = prior.object := rfl

end RawExample

end
end NatCubical.Glue.Sections.SignatureNativeMixedTelescopeInitiality
