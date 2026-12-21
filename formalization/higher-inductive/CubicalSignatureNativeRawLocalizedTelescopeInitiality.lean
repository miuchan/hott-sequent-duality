import CubicalSignatureLocalizedFreeInitiality
import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativePrefixUniverseInitiality
import CubicalSignatureNativePrefixExternalPiTerminal

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedTelescopeInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape Result Resolver ResolvedEndpoint compile compile_after_head compile_append)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor)
open CertifiedRoofEndpointChange (StrictAdjunction)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection.Localization (category includeMaps inverts initialOfCone)

universe u

noncomputable section

variable {B : Context.{u}}

/-- An object of the actual prefix model category that is initial after
    inverting the prefix's specified marks. -/
structure Model (P : Prefix B) where
  object : P.models.Obj
  initial : Initial (D := category (D := P.models) P.Marked) object

variable {P Q : Prefix B}

def Model.ofStrict {object : P.models.Obj} (initial : Initial (D := P.models) object) : Model P where
  object := object
  initial :=
    let graph := includeMaps (D := P.models) P.Marked
    initialOfCone P.Marked (fun target => graph.map (initial.arrow target))
      (fun f => (graph.map_comp (initial.arrow _) f).symm.trans (congrArg graph.map (initial.unique _ _)))
      ((congrArg graph.map (initial.unique _ _).symm).trans (graph.map_id _))

/-- A free extension between the actual prefix model categories,
    with the inherited marks preserved by its strict left adjoint. -/
structure FreeStep (P Q : Prefix B) where
  free : Functor P.models Q.models
  forget : Functor Q.models P.models
  adjunction : StrictAdjunction free forget
  marked : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Q.Marked (free.map f)

def FreeStep.apply (step : FreeStep P Q) (model : Model P) : Model Q where
  object := step.free.obj model.object
  initial := step.adjunction.localizedFreeInitial P.Marked Q.Marked
    (fun f marked => inverts (D := Q.models) Q.Marked (step.free.map f) (step.marked f marked)) model.initial

open SignatureNativePrefixUniverseInitiality (free adjunction)

private def emptyMatching (S : Shape P.paths) {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    UniformFillers (over := matchingMap ((free S).map f)) Cofibrations.original where
  lifts _ _ base _ _ := base.val.1.2.elim
  natural _ base _ _ _ _ := base.val.1.2.elim

/-- Appending a universe freely adds the empty display. Its matching
    target is empty, so the free extension preserves all inherited marks. -/
def universeStep (S : Shape P.paths) : FreeStep P (P.adjoinUniverse S) where
  free := free S
  forget := SignatureNativePrefixUniverseModels.forget S
  adjunction := adjunction S
  marked f marked := ⟨marked, ⟨emptyMatching S f⟩⟩

theorem universe_restricts {S : Shape P.paths} (model : Model P) :
    ((universeStep S).apply model).object.old = model.object := rfl

section Endpoint

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
  (head : ResolvedEndpoint host site source)

abbrev Fibres := ∀ X, SingletonAlong (head.display.family X).family.projection (head.rule.result.map X)

/-- The actual requirement is a singleton over each demanded index.
    In particular a check that all chosen result displays are unit gives it. -/
def unitFibres (unit : ∀ X, head.display.family X = unitFamily (head.result.space X)) : Fibres head :=
  fun X =>
    let fibre := SignatureNativePrefixExternalPiTerminal.unit (head.display.family X) (unit X)
    { chosen := fun point => fibre.chosen ((head.rule.result.map X).apply point)
      thin := fun point => fibre.thin ((head.rule.result.map X).apply point) }

variable (fibres : Fibres head)

private def endpointAt (X : P.models.Obj) : head.next.models.Obj where
  old := X
  value := (fibres X).sectionMap
  over := (fibres X).section_over
  onBoundary := by
    apply Map.equal_of_apply_eq
    intro d point
    let demand := (head.rule.includeGuard.map X).apply point
    exact (fibres X).thin demand ((fibres X).chosen demand).property
      (congrArg (fun map => (map.map X).apply point) head.rule.describes)

private def endpointMap {X : P.models.Obj} (target : head.next.models.Obj) (f : P.models.Hom X target.old) :
    head.next.models.Hom (endpointAt head fibres X) target :=
  ⟨f, Map.equal_of_apply_eq fun point =>
    (fibres target.old).thin ((head.rule.input.change f).apply point)
      (((head.display.change f).over ((fibres X).sectionMap.apply point)).trans
        ((congrArg (head.result.change f).apply ((fibres X).chosen point).property).trans
          (congrArg (fun map => map.apply point) (head.rule.result.natural f))))
      (congrArg (fun map => map.apply ((head.rule.input.change f).apply point)) target.over)⟩

private def endpointFree : Functor P.models head.next.models where
  obj := endpointAt head fibres
  map f := endpointMap head fibres _ f
  map_id _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext rfl
  map_comp _ _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext rfl

/-- A checked resolved endpoint with singleton demanded fibres is
    already freely determined in its original installed model category. -/
def endpointStep : FreeStep P head.next where
  free := endpointFree head fibres
  forget := SignatureNativePrefixGuardedEndpoints.forget head.rule
  adjunction := {
    raise arrow := arrow.old
    lower f := endpointMap head fibres _ f
    lower_raise _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext rfl
    raise_lower _ := rfl
    pre _ _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext rfl
    post _ _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext rfl }
  marked _ marked := marked

theorem endpoint_restricts (model : Model P) : ((endpointStep head fibres).apply model).object.old = model.object := rfl

end Endpoint

/-- Evidence that each installed step of the actual raw tape has a free
    extension of marked models. Universe steps require no additional
    data, and singleton endpoints use their original demanded fibres. -/
inductive Admits (host : Host.{u}) :
    ∀ {P Q : Prefix B} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}
      {written : RawSignature}, Tape host site written finish → Type (u+3) where
  | nil {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) : Admits host (.nil site)
  | sort {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {rest : RawSignature}
      {tail : Tape host (Head.universe (site := site)).bound rest finish} :
      Admits host tail → Admits host (.cons .universe tail)
  | endpoint {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {rest : RawSignature} {source : RawTerm}
      {head : ResolvedEndpoint host site source} {tail : Tape host (Head.resolvedEndpoint head).bound rest finish} :
      Fibres head → Admits host tail → Admits host (.cons (.resolvedEndpoint head) tail)
  | free {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {written : SignatureKaposiKovacsSyntax.RawType} {rest : RawSignature}
      {head : Head host site written} {tail : Tape host head.bound rest finish} :
      FreeStep P head.next → Admits host tail → Admits host (.cons head tail)

namespace Admits

variable {host : Host.{u}} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}
  {written : RawSignature} {tape : Tape host site written finish} (admitted : Admits host tape)

def apply (model : Model P) : Model Q := by
  revert model
  induction admitted with
  | nil _ => exact id
  | sort _ recurse => exact fun model => recurse ((universeStep _).apply model)
  | endpoint fibres _ recurse => exact fun model => recurse ((endpointStep _ fibres).apply model)
  | free step _ recurse => exact fun model => recurse (step.apply model)

def append {R : Prefix B} {next : Scope.{u}} {stop : Site R.paths next} {suffix : RawSignature}
    {tail : Tape host finish suffix stop} (later : Admits host tail) : Admits host (tape.append tail) := by
  induction admitted with
  | nil _ => exact later
  | sort _ recurse => exact .sort (recurse later)
  | endpoint fibres _ recurse => exact .endpoint fibres (recurse later)
  | free step _ recurse => exact .free step (recurse later)

end Admits

/-- Pair the original check of the compiled signature with initiality
    in the model category that its actual installed tape returns. -/
def certified {host : Host.{u}} {resolver : Resolver B host} {scope : Scope.{u}}
    {site : Site P.paths scope} {written : RawSignature} (result : Result resolver site written)
    (admitted : Admits host result.tape) (model : Model P) :
    {_model : Model result.finalPrefix // checkSignature host scope written = some result.finalScope} :=
  ⟨admitted.apply model, result.tape.checks⟩

section Compiled

variable {host : Host.{u}} (resolver : Resolver B host)

structure UniverseRun {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
    (state : resolver.State site) (length : Nat) where
  result : Result resolver site (List.replicate length .typeUniverse)
  compiled : compile resolver site state (List.replicate length .typeUniverse) = some result
  admitted : Admits host result.tape

/-- A suffix of universe declarations always comes from the ordinary
    compiler, with its actual state advanced through each bound site. -/
def universes : ∀ {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
    (state : resolver.State site) (length : Nat), UniverseRun resolver site state length
  | P, scope, site, state, 0 => ⟨⟨P, scope, site, .nil site, state⟩, rfl, .nil site⟩
  | _, _, site, state, length + 1 => by
    let head : Head host site .typeUniverse := .universe
    let tail := universes head.bound (resolver.advance state head) length
    let result : Result resolver site (List.replicate (length + 1) .typeUniverse) :=
      ⟨tail.result.finalPrefix, tail.result.finalScope, tail.result.finalSite, .cons head tail.result.tape, tail.result.state⟩
    have selected : SignatureNativeRawTapeCompiler.readHead resolver state .typeUniverse = some head := rfl
    refine ⟨result, ?_, .sort tail.admitted⟩
    change compile resolver site state (.typeUniverse :: List.replicate length .typeUniverse) = some result
    rw [compile_after_head resolver state selected, tail.compiled]
    rfl

structure InitialCompilation {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
    (state : resolver.State site) (written : RawSignature) where
  result : Result resolver site written
  compiled : compile resolver site state written = some result
  model : Model result.finalPrefix

variable {scope : Scope.{u}} {site : Site P.paths scope} {written : RawSignature}

def InitialCompilation.append {state : resolver.State site} (prior : InitialCompilation resolver site state written)
    {suffix : RawSignature} {tail : Result resolver prior.result.finalSite suffix}
    (continued : compile resolver prior.result.finalSite prior.result.state suffix = some tail)
    (admitted : Admits host tail.tape) : InitialCompilation resolver site state (written ++ suffix) :=
  ⟨⟨tail.finalPrefix, tail.finalScope, tail.finalSite, prior.result.tape.append tail.tape, tail.state⟩,
    compile_append resolver state prior.compiled continued, admitted.apply prior.model⟩

/-- Append any number of actual written universe heads to a compiled
    prefix that already has localized initiality. -/
def appendUniverses (state : resolver.State site) {prior : Result resolver site written}
    (compiled : compile resolver site state written = some prior) (model : Model prior.finalPrefix) (length : Nat) :
    InitialCompilation resolver site state (written ++ List.replicate length .typeUniverse) :=
  let tail := universes resolver prior.finalSite prior.state length
  InitialCompilation.append resolver ⟨prior, compiled, model⟩ tail.compiled tail.admitted

end Compiled

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedTelescopeInitiality
