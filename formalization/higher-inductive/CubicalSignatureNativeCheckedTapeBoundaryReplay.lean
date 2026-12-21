import CubicalSignatureNativeRetainedWrittenBoundaries
import CubicalSignatureNativeWrittenScopeComposition
import CubicalSignatureNativeCheckedMixedTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTapeBoundaryReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm RawSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixRestrictions (Restriction identity_motion)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeWrittenBoundarySubstitution (SiteChange WrittenAlong recheckWritten)
open SignatureNativeCheckedMixedTelescope (Checked lineEnds lineBind lineNext lineHeader)
open SignatureNativeRetainedWrittenBoundaries (site presentation)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)

universe u v

noncomputable section

variable {B : Context.{u}} {P Q R : Prefix B} {first current last : Scope.{u}}
  {start : Site P.paths first} {before : Site Q.paths current}

/-- Read the original input and lexical chart after an actually installed
    declaration, using the model restriction of that declaration. -/
structure Installation (beginning : Site Q.paths current) (form : TypeForm current.total)
    (installed : Site R.paths (current.bind form)) where
  restriction : Restriction Q R
  coordinates : restriction.Coordinates
  arity : Morphism installed.input (restriction.shape beginning.input)
  profile : ∀ X, (arity.map X).thenMap (beginning.parameter.map (restriction.functor.obj X)) = installed.parameter.map X
  lexical : ∀ X, (installed.chart X).thenMap (baseProjection (scope := current) form) =
    (arity.map X).thenMap (beginning.chart (restriction.functor.obj X))

namespace Installation

def sort (before : Site Q.paths current) :
    Installation (R := Q.adjoinUniverse before.input) before .universeType (SignatureNativePrefixUniverseSource.bind before) where
  restriction := SignatureNativePrefixRestrictions.sort before.input
  coordinates := SignatureNativePrefixRestrictions.sort_coordinates before.input
  arity := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := before.input) f.old⟩
  profile _ := rfl
  lexical X := SignatureNativePrefixUniverseSource.reads_old before X

variable {host : Host.{u}} {written : RawTerm} {code : Meaning host before written}
  {motion : Motions code.endpoint} {boundary : Boundary code motion}

def field (decl : Declaration code motion boundary) :
    Installation before (.decoded code.code) (SignatureNativePrefixGuardedEndpointSource.bind decl) where
  restriction := SignatureNativePrefixRestrictions.endpointGuard boundary.rule decl.naming decl.fibres
    (Q.generated_supported before.generated) decl.support
  coordinates := SignatureNativePrefixRestrictions.endpointGuard_coordinates boundary.rule decl.naming decl.fibres
    (Q.generated_supported before.generated) decl.support
  arity := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := before.input) f.old⟩
  profile _ := rfl
  lexical X := SignatureNativePrefixGuardedEndpointSource.bind_old decl X

variable {firstCode lastCode : RawTerm} {lower : Meaning host before firstCode} {upper : Meaning host before lastCode}

def line (conditions : Endpoints Q (lineEnds lower upper)) :
    Installation (R := lineNext conditions) before (lineHeader lower upper).type (lineBind conditions) where
  restriction := SignatureNativePrefixRestrictions.codeLine (lineEnds lower upper) conditions.unitEnds
    (fun f => ready f conditions.paths)
    (SignatureNativePrefixCodeLineMatchingGlue.cones Q _ conditions.arity conditions.matching conditions.kan)
  coordinates := SignatureNativePrefixRestrictions.codeLine_coordinates (lineEnds lower upper) conditions.unitEnds
    (fun f => ready f conditions.paths)
    (SignatureNativePrefixCodeLineMatchingGlue.cones Q _ conditions.arity conditions.matching conditions.kan)
  arity := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := before.input) f.native.old⟩
  profile _ := rfl
  lexical X := SignatureNativePrefixComputedCodeIdentitySource.bind_old before (lineHeader lower upper)
    lower.action upper.action (fun f => ready f conditions.paths) X

end Installation

/-- The current checkpoint gives both the model restriction and the
    actual lexical change from a retained initial site. -/
structure Replay (original : Site P.paths first) (installed : Site Q.paths current) where
  restriction : Restriction P Q
  coordinates : restriction.Coordinates
  move : ScopeChange first current
  comparison : SiteChange move (site restriction coordinates original) installed

namespace Replay

def identity (start : Site P.paths first) : Replay start start where
  restriction := .identity P
  coordinates := .identity P
  move := SignatureNativeWrittenScopeComposition.identity first
  comparison := {
    arity := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := start.input) f⟩
    parameter _ := rfl
    lexical _ := rfl }

section Extension

variable (prior : Replay start before) {form : TypeForm current.total}
  {installed : Site R.paths (current.bind form)} (step : Installation before form installed)

/-- Install one more declaration and transport the original lexical
    addresses and whole arity simultaneously. -/
def extend : Replay start installed where
  restriction := prior.restriction.thenDo step.restriction
  coordinates := prior.coordinates.thenDo step.coordinates
  move := SignatureNativeWrittenScopeComposition.append prior.move form
  comparison := {
    arity := (step.arity.thenMap (step.restriction.morphism prior.comparison.arity)).thenMap
      (Restriction.composeShape prior.restriction step.restriction start.input)
    parameter X :=
      (congrArg (step.arity.map X).thenMap (prior.comparison.parameter (step.restriction.functor.obj X))).trans
        (congrArg (fun map => map.thenMap prior.move.base) (step.profile X))
    lexical X :=
      (congrArg (fun map => map.thenMap prior.move.rename.change) (step.lexical X)).trans
        (congrArg (step.arity.map X).thenMap (prior.comparison.lexical (step.restriction.functor.obj X))) }

end Extension

variable {host : Host.{u}} {written : RawSignature} {finish : Site R.paths last}

def run (tape : Checked host before written finish) : Replay start before → Replay start finish := by
  induction tape with
  | nil _ => exact id
  | @sort prior _ _ _ location _ _ _ recurse =>
      exact fun old => recurse (old.extend (Installation.sort location))
  | field _ _ _ declaration _ recurse => exact fun old => recurse (old.extend (Installation.field declaration))
  | line _ _ conditions _ recurse => exact fun old => recurse (old.extend (Installation.line conditions))

@[simp] theorem run_index (tape : Checked host before written finish) (prior : Replay start before) (slot : Nat) :
    (run tape prior).move.rename.index slot = prior.move.rename.index slot + written.length := by
  induction tape with
  | nil => rfl
  | @sort _ _ _ _ location _ _ _ recurse =>
    exact (recurse (prior.extend (Installation.sort location))).trans (Nat.add_right_comm _ 1 _)
  | field _ _ _ declaration _ recurse =>
    exact (recurse (prior.extend (Installation.field declaration))).trans (Nat.add_right_comm _ 1 _)
  | line _ _ conditions _ recurse =>
    exact (recurse (prior.extend (Installation.line conditions))).trans (Nat.add_right_comm _ 1 _)

end Replay

variable {host : Host.{u}} {written : RawSignature} {finish : Site R.paths last}

/-- The actual checked mixed declaration sequence constructs the
    terminal scoped arity map for the original written declarations. -/
def replay (tape : Checked host start written finish) : Replay start finish :=
  Replay.run tape (Replay.identity start)

theorem replay_index (tape : Checked host start written finish) (slot : Nat) :
    (replay tape).move.rename.index slot = slot + written.length := Replay.run_index tape (Replay.identity start) slot

variable (tape : Checked host start written finish)
  {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {source : RawTerm}
  {result : Target entry host start source} {I : Type v} {full : Guard first.base}
  (system : Presentation (motion := motion) result full I)

abbrev retained := presentation (replay tape).restriction (replay tape).coordinates system

/-- Recheck every old written face at the actual end of the changing
    model telescope. Both the lexical renaming and the semantic arity
    substitution here are obtained from the installed declarations. -/
def recheckBoundary {target : Host.{u}} {Admits : ∀ {Y X : Context.{u}}, Map Y X → Prop}
    (external : Kernel host target Admits) (converts : ConversionReplay host.identity target.identity)
    (applications : ApplicationReads host target Admits) (admitted : Admits (replay tape).move.base) :
    WrittenAlong (target := target) (replay tape).comparison (retained tape system) :=
  recheckWritten (replay tape).comparison (retained tape system) external converts applications admitted

variable {targetHost : Host.{u}} {Admits : ∀ {Y X : Context.{u}}, Map Y X → Prop}
  (external : Kernel host targetHost Admits) (converts : ConversionReplay host.identity targetHost.identity)
  (applications : ApplicationReads host targetHost Admits) (admitted : Admits (replay tape).move.base)

/-- Each retained face is rechecked at its original source address
    shifted by the actual number of installed declarations. -/
theorem rechecked_source (i : I) :
    ((recheckBoundary tape system external converts applications admitted).clauses i).written =
      SignatureKaposiKovacsRawRenaming.term (fun slot => slot + written.length) (system.clauses i).written :=
  congrArg (fun address => SignatureKaposiKovacsRawRenaming.term address (system.clauses i).written)
    (funext (replay_index tape))

variable (localReads : ∀ i, Rechecks (FaceCheck.originalRead
  ((recheckBoundary tape system external converts applications admitted).clauses i)))

/-- The resulting whole boundary is the original native boundary read
    under the actual earlier-model projection and final guard map. -/
theorem rechecked_boundary :
    ((recheckBoundary tape system external converts applications admitted).presentation localReads).rule.boundary =
      ((replay tape).comparison.onGuard full).thenMap ((replay tape).restriction.morphism system.rule.boundary) :=
  ((recheckBoundary tape system external converts applications admitted).native_boundary localReads).trans
    (congrArg ((replay tape).comparison.onGuard full).thenMap
      (SignatureNativeRetainedWrittenBoundaries.boundary_exact (replay tape).restriction (replay tape).coordinates system))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTapeBoundaryReplay
