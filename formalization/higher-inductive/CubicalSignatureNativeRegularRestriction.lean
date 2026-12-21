import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRegularRestriction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Guarded)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport Repairs cones)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRetainedWrittenBoundaries (endpoint)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice)
open SignatureNativeRawTapeCompiler (Head Tape)
open SignatureNativeCheckedTapeBoundaryReplay (Installation Replay)
open SignatureNativeMixedRecipeCompiler (Leaf)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

universe u x y a b

noncomputable section
set_option maxHeartbeats 2400000

/-- The data read by a presheaf matching square. The universal property
of the categorical pullback already belongs to the chosen prefix cone. -/
structure Legs (D : SortCategory.{x,y}) (X Y : D.Obj) where
  apex : D.Obj
  left : D.Hom apex X
  right : D.Hom apex Y

namespace Legs

variable {C : SortCategory.{x,y}} {D : SortCategory.{a,b}} {X Y Z : C.Obj}

def ofPullback {left : C.Hom X Z} {right : C.Hom Y Z} (cone : Pullback left right) : Legs C X Y :=
  ⟨cone.apex, cone.left, cone.right⟩

def map (F : Functor C D) (legs : Legs C X Y) : Legs D (F.obj X) (F.obj Y) :=
  ⟨F.obj legs.apex, F.map legs.left, F.map legs.right⟩

end Legs

variable {B : Context.{u}} {P Q R : Prefix B}

/-- The old-model projection retains the actual chosen regular
pullback apex and both legs. This concerns the installed cone alone. -/
structure PreservesRegular (restriction : Restriction P Q) where
  fibration : ∀ {X Y : Q.models.Obj} {arrow : Q.models.Hom X Y}, Q.Fibration arrow →
    P.Fibration (restriction.functor.map arrow)
  chosen : ∀ {X Y Z : Q.models.Obj} (left : Q.models.Hom X Z) (right : Q.models.Hom Y Z) (fib : Q.Fibration right),
    (Legs.ofPullback (Q.pullback left right fib).1.cone).map restriction.functor =
      Legs.ofPullback (P.pullback (restriction.functor.map left) (restriction.functor.map right) (fibration fib)).1.cone

namespace PreservesRegular

def identity (P : Prefix B) : PreservesRegular (Restriction.identity P) where
  fibration fib := fib
  chosen _ _ _ := rfl

def thenDo {first : Restriction P Q} {later : Restriction Q R}
    (old : PreservesRegular first) (next : PreservesRegular later) : PreservesRegular (first.thenDo later) where
  fibration fib := old.fibration (next.fibration fib)
  chosen left right fib :=
    (congrArg (Legs.map first.functor) (next.chosen left right fib)).trans
      (old.chosen (later.functor.map left) (later.functor.map right) (next.fibration fib))

variable {restriction : Restriction P Q} (keeps : PreservesRegular restriction)

/-- Transport support of an earlier arity with its actual strict model
maps along the chosen ancestry. -/
def shapeSupport {S : Shape P.paths} (supported : P.Supported S) : Q.Supported (restriction.shape S) := by
  intro X Y Z left right fib
  let F := restriction.functor
  let supportAt (legs : Legs P.models (F.obj X) (F.obj Y)) :=
    TotalPullback (S.change (F.map left)) (S.change (F.map right)) (S.change legs.left) (S.change legs.right)
  let earlier : supportAt (Legs.ofPullback (P.pullback (F.map left) (F.map right) (keeps.fibration fib)).1.cone) :=
    supported (F.map left) (F.map right) (keeps.fibration fib)
  change supportAt ((Legs.ofPullback (Q.pullback left right fib).1.cone).map F)
  rw [keeps.chosen left right fib]
  exact earlier

/-- Transport the actual endpoint matching without asking for naming,
terminal fibres, or any additional geometric condition. -/
def endpointSupport {S : Shape P.paths} {entry : Endpoint S} (supported : EndpointSupport P entry) :
    EndpointSupport Q (endpoint restriction entry) := by
  intro X Y Z left right fib
  let F := restriction.functor
  let supportAt (legs : Legs P.models (F.obj X) (F.obj Y)) :=
    TotalPullback (entry.change (F.map left)).value (entry.change (F.map right)).value
      (entry.change legs.left).value (entry.change legs.right).value
  let earlier : supportAt (Legs.ofPullback (P.pullback (F.map left) (F.map right) (keeps.fibration fib)).1.cone) :=
    supported (F.map left) (F.map right) (keeps.fibration fib)
  change supportAt ((Legs.ofPullback (Q.pullback left right fib).1.cone).map F)
  rw [keeps.chosen left right fib]
  exact earlier

end PreservesRegular

section Extensions

def sort (input : Shape P.paths) : PreservesRegular (SignatureNativePrefixRestrictions.sort input) where
  fibration fib := fib.1
  chosen _ _ _ := rfl

def guarded (declaration : Guarded P) : PreservesRegular (SignatureNativePrefixRestrictions.guarded declaration) where
  fibration fib := fib
  chosen _ _ _ := rfl

def endpointGuard {S : Shape P.paths} {entry : Endpoint S} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule P.terminal.obj)
    (base : P.Supported S) (support : EndpointSupport P entry) :
    PreservesRegular (SignatureNativePrefixRestrictions.endpointGuard rule names fibres base support) where
  fibration fib := fib
  chosen _ _ _ := rfl

variable {S : Shape P.paths} (ends : Bool → Endpoint S)
  (input : P.Supported S) (support : ∀ side, EndpointSupport P (ends side)) (repair : Repairs P ends input support)

def codeLine (unitEnds : ∀ side, (ends side).family P.terminal.obj = unitFamily (S.space P.terminal.obj))
    (path : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f) :
    PreservesRegular (SignatureNativePrefixRestrictions.codeLine ends unitEnds path (cones P ends input support repair)) where
  fibration fib := fib.1
  chosen _ _ _ := rfl

def namedCodeLine (terminal : TerminalChoice P ends) (motion : ∀ side, Motions (ends side))
    (names : ∀ side, Naming (ends side) (motion side)) :
    PreservesRegular (SignatureNativePrefixRestrictions.namedCodeLine ends terminal motion names (cones P ends input support repair)) where
  fibration fib := fib.1
  chosen _ _ _ := rfl

end Extensions

section Head

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

private def evaluated {first last : SignatureKaposiKovacsSyntax.RawTerm}
    {lower : SignatureNativePrefixInfinitaryCodeSemantics.Meaning host site first}
    {upper : SignatureNativePrefixInfinitaryCodeSemantics.Meaning host site last}
    (conditions : Endpoints P (lineEnds lower upper)) : PreservesRegular (Installation.line conditions).restriction :=
  codeLine (lineEnds lower upper) conditions.arity conditions.matching conditions.kan conditions.unitEnds (fun f => ready f conditions.paths)

/-- The opened binders of a lowered head do not change its actual
installed terminal restriction. -/
def leaf {formed : SignatureLexicalTypeClosure.TypeForm scope.total}
    {recipe : SignatureKaposiKovacsDisplayedProductRecursion.Recipe host scope written formed}
    (installed : Leaf host P recipe site) : PreservesRegular (ancestor installed) := by
  cases installed with
  | «universe» site => exact (sort site.input).thenDo (PreservesRegular.identity _)
  | decoded read values => exact (guarded values.guard).thenDo (PreservesRegular.identity _)
  | identity header data => exact
      (codeLine _ data.operations.arity data.operations.matching data.operations.kan data.operations.unitEnds
        (fun f => ready f data.operations.paths)).thenDo (PreservesRegular.identity _)
  | namedIdentity header data => exact
      (namedCodeLine _ _ _ _ data.terminal data.motion data.named).thenDo (PreservesRegular.identity _)

/-- Every head of the ordinary raw compiler preserves the earlier
regular cone independently of naming and terminal certificates. -/
def head (installed : Head host site written) : PreservesRegular installed.installation.restriction := by
  cases installed with
  | «universe» => exact sort site.input
  | lowered checked => exact leaf checked.result.leaf
  | represented available =>
    exact endpointGuard available.boundary.rule available.declaration.naming
      available.declaration.fibres (P.generated_supported site.generated) available.declaration.support
  | resolvedEndpoint available =>
    exact endpointGuard available.rule available.names available.fibres
      available.supported available.matching
  | codeLine available => exact evaluated available.conditions
  | namedCodeLine available => exact namedCodeLine _ _ _ _ available.terminal available.motion available.named
  | resolvedCodeLine lower upper =>
    exact namedCodeLine (SignatureNativeResolvedCodeIdentityInstallation.ends lower upper)
      (SignatureNativeResolvedCodeIdentityInstallation.supported lower upper)
      (SignatureNativeResolvedCodeIdentityInstallation.matching lower upper)
      (SignatureNativePrefixCodeLineKanRealignment.repairs P _ _ _)
      (SignatureNativeResolvedCodeIdentityInstallation.terminal lower upper)
      (SignatureNativeResolvedCodeIdentityInstallation.motion lower upper)
      (SignatureNativeResolvedCodeIdentityInstallation.names lower upper)

end Head

section Tape

variable {host : Host.{u}} {first current final : Scope.{u}}
  {start : Site P.paths first} {site : Site Q.paths current} {finish : Site R.paths final}
  {written : RawSignature} (tape : Tape host site written finish)

private def replayFrom (prior : Replay start site) (known : PreservesRegular prior.restriction) :
    PreservesRegular (tape.replayFrom prior).restriction := by
  induction tape with
  | nil _ => exact known
  | cons installed _ tail => exact tail (prior.extend installed.installation) (known.thenDo (head installed))

/-- The actual replay of any installed raw telescope keeps the original
chosen regular pullback through every declaration. -/
def tapeKeeps : PreservesRegular tape.replay.restriction :=
  replayFrom tape (Replay.identity site) (PreservesRegular.identity _)

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeRegularRestriction
