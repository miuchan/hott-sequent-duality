import CubicalSignatureNativeMixedTelescopeInitiality
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixExternalPiTerminal
import CubicalSignatureNativeFullGuardedJTape

namespace NatCubical.Glue.Sections.SignatureNativeEndpointInitialityConditions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeMixedTelescopeInitiality (InitialModel sort)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCartesianEndpoints (fixedReindex)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial nerveContraction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (start : InitialModel P)

/-- The actual source input has a unique constructor value over each
    demanded index, including every cube, before using its guard. -/
abbrev InitialFibres :=
  SingletonAlong (entry.family start.object).family.projection (rule.result.map start.object)

/-- Only the seed squares along the old initial arrows are needed for
    the strict extension. These lifts read the whole target cube. -/
abbrev InitialSeedLifts := ∀ target : P.models.Obj, (entry.change (start.initial.arrow target)).Lift

variable (singleton : InitialFibres rule start)

def singletonModel : Model rule where
  old := start.object
  value := singleton.sectionMap
  over := singleton.section_over
  onBoundary := Map.equal_of_apply_eq fun point =>
    singleton.thin ((rule.includeGuard.map start.object).apply point) (singleton.chosen _).property
      (congrArg (fun map => (map.map start.object).apply point) rule.describes)

variable (lifts : InitialSeedLifts (entry := entry) start)

private def initialArrow (target : Model rule) : Arrow (singletonModel rule start singleton) target where
  old := start.initial.arrow target.old
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let arrow := start.initial.arrow target.old
    let targetValue := target.value.apply ((rule.input.change arrow).apply point)
    let pulled := lifts target.old
    have targetAt : (entry.family target.old).family.projection.apply targetValue =
        (D.change arrow).apply ((rule.result.map start.object).apply point) :=
      (congrArg (fun map => map.apply ((rule.input.change arrow).apply point)) target.over).trans
        (congrArg (fun map => map.apply point) (rule.result.natural arrow)).symm
    let oldValue := pulled.lift ((rule.result.map start.object).apply point) targetValue targetAt
    have same : (singleton.chosen point).val = oldValue :=
      singleton.thin point (singleton.chosen point).property (pulled.lift_parameter _ _ targetAt)
    exact (congrArg (entry.change arrow).value.apply same).trans (pulled.lift_value _ _ targetAt)

variable (names : Naming entry motion) (fibres : TerminalFibres rule P.terminal.obj)
  (supported : P.Supported D) (matching : EndpointSupport P entry)

/-- A fully inhabited singleton fibre at each original argument and
    Cartesian seed transport suffice at the exact installed endpoint. -/
def singletonInitial : InitialModel (adjoin rule names fibres supported matching) where
  object := singletonModel rule start singleton
  initial := {
    arrow := initialArrow rule start singleton lifts
    unique target next := Arrow.ext (start.initial.unique target.old next.old) }

section FullGuard

/-- Every cube of the original input at the reached initial model is
    already named by the checked boundary. -/
abbrev InitialGuard :=
  ∀ {d : Nat} (point : (rule.input.space start.object).At d),
    rule.face.Holds ((rule.parameter.map start.object).apply point)

variable (covered : InitialGuard rule start)

private def enterInitial : Map (rule.input.space start.object) (rule.guard.space start.object) where
  apply point := ⟨point, covered point⟩
  natural _ _ := Subtype.ext rfl

/-- A covered initial input reads the original checked boundary itself.
    No uniqueness premise on the ambient result family is needed. -/
def coveredModel : Model rule where
  old := start.object
  value := (enterInitial rule start covered).thenMap (rule.boundary.map start.object)
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => (map.map start.object).apply ((enterInitial rule start covered).apply point)) rule.describes
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (rule.boundary.map start.object).apply (Subtype.ext (show point.val = point.val from rfl))

private def coveredArrow (target : Model rule) : Arrow (coveredModel rule start covered) target where
  old := start.initial.arrow target.old
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let arrow := start.initial.arrow target.old
    let old := (enterInitial rule start covered).apply point
    let transported := (rule.guard.change arrow).apply old
    exact (congrArg (fun map => map.apply old) (rule.boundary.natural arrow)).trans
      ((congrArg (fun map => map.apply transported) target.onBoundary).symm.trans
        (congrArg (fun map => target.value.apply (map.apply old)) (rule.includeGuard.natural arrow).symm))

def coveredInitial : InitialModel (adjoin rule names fibres supported matching) where
  object := coveredModel rule start covered
  initial := {
    arrow := coveredArrow rule start covered
    unique target next := Arrow.ext (start.initial.unique target.old next.old) }

end FullGuard

section Fixed

variable {K : Context.{u}} (profile : Morphism D (external P.paths K)) (family : Fibrant.{u+1,u} K)

/-- Fixed external families have the actual Cartesian seed lifts even
    when the argument and the external parameter both move. -/
def fixedSeedLifts : InitialSeedLifts (entry := reindex (fixed family) profile) start :=
  fun target => fixedReindex profile family (start.initial.arrow target)

variable {family} {fixedMotion : Motions (reindex (fixed family) profile)}
  (fixedRule : Rule (reindex (fixed family) profile) fixedMotion)

/-- A fixed external singleton family supplies the unique constructor
    cube on every evaluated input, without an emptiness condition. -/
def fixedFibres (original : SingletonAlong family.family.projection (Map.identityMap K)) : InitialFibres fixedRule start :=
  let pulled := SignatureNativePrefixExternalPiTerminal.reindex family original (profile.map start.object)
  ⟨fun point => pulled.chosen ((fixedRule.result.map start.object).apply point),
    fun point => pulled.thin ((fixedRule.result.map start.object).apply point)⟩

def fixedUnitFibres {unitMotion : Motions (reindex (fixed (unitFamily K)) profile)}
    (unitRule : Rule (reindex (fixed (unitFamily K)) profile) unitMotion) : InitialFibres unitRule start :=
  fixedFibres start profile unitRule (SignatureNativePrefixExternalPiTerminal.unit (unitFamily K) rfl)

end Fixed

section Resolved

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
  (found : ResolvedEndpoint host site source)

/-- Strict initiality of the actual resolved decoded head. The compiler
    keeps its chosen result family, guard, and bound lexical chart. -/
def resolvedInitial (value : InitialFibres found.rule start) (seed : InitialSeedLifts (entry := found.display) start) :
    InitialModel found.next :=
  singletonInitial found.rule start value seed found.names found.fibres found.supported found.matching

def resolvedContract (value : InitialFibres found.rule start) (seed : InitialSeedLifts (entry := found.display) start)
    (target : found.next.models.Obj) :=
  let initial := resolvedInitial start found value seed
  nerveContraction initial.initial found.next.Marked (found.next.identityMarked initial.object) target

def resolvedCovered (covered : InitialGuard found.rule start) : InitialModel found.next :=
  coveredInitial found.rule start found.names found.fibres found.supported found.matching covered

def resolvedCoveredContract (covered : InitialGuard found.rule start) (target : found.next.models.Obj) :=
  let initial := resolvedCovered start found covered
  nerveContraction initial.initial found.next.Marked (found.next.identityMarked initial.object) target

end Resolved

section Continuation

open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (argument)
open SignatureNativeFullGuardedJTape (resolved compiledHead continuation)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawCodeFrontend (CodeSlots)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (before : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) {annotation : RawTerm} (written : CheckedRefl before annotation)
  (choices : Choices B host) (slots : CodeSlots host site)

/-- A full original guard at the reached initial chart suffices for the
    written compiled J-reflexivity head and its next universe. -/
def coveredContinuation
    (covered : ∀ {d : Nat} (point : (site.input.space start.object).At d), face.Holds ((site.parameter.map start.object).apply point)) :
    InitialModel (continuation before face written choices slots).finalPrefix :=
  sort (resolvedCovered start (resolved before face written) (fun point => covered (((argument before face).map start.object).apply point)))
    (compiledHead before face written).bound.input

def coveredContinuationContract
    (covered : ∀ {d : Nat} (point : (site.input.space start.object).At d), face.Holds ((site.parameter.map start.object).apply point))
    (target : (continuation before face written choices slots).finalPrefix.models.Obj) :=
  let reached := coveredContinuation start before face written choices slots covered
  let finalPrefix := (continuation before face written choices slots).finalPrefix
  nerveContraction reached.initial finalPrefix.Marked (finalPrefix.identityMarked reached.object) target

end Continuation
end
end NatCubical.Glue.Sections.SignatureNativeEndpointInitialityConditions
