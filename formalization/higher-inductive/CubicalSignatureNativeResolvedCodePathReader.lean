import CubicalSignatureNativeResolvedCodeIdentityPathGeometry
import CubicalSignatureNativeResolvedPathGeometryRestriction

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodePathReader

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeInstalledCodePathSpines (ResolvedEntry Functions LexicalPath lexicalPath)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixArityLimits (pathShape)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeCodeLinePullbacks (readLine)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeRawGroundCodePaths (advanceShared resolvedFresh)
open SignatureNativeRawTapeCompiler (Head)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

namespace Geometry

variable (entry : ResolvedEntry host site)

private abbrev original := SignatureNativeResolvedCodeIdentityPathGeometry.resolvedArguments entry.lower entry.upper
private abbrev installed := SignatureNativeResolvedCodeIdentityInstallation.next entry.lower entry.upper
private abbrev oldSite := SignatureNativeResolvedCodeIdentityInstallation.bound entry.lower entry.upper
private abbrev family := SignatureNativeResolvedCodeIdentityPathGeometry.display entry.lower entry.upper
private abbrev choose (X : Model (SignatureNativeResolvedCodeIdentityInstallation.ends entry.lower entry.upper)) :=
  SignatureNativeResolvedCodeIdentityInstallation.select entry.lower entry.upper X.old
private abbrev split := SignatureNativeResolvedCodeIdentityPathGeometry.selectedSection entry.lower entry.upper

open SignatureNativeResolvedPathGeometryRestriction

/-- The proof is pulled back along the actual route retained in the variable table. -/
def resolution : Resolution site.input :=
  pullResolution entry.route.restriction (original entry) entry.route.arity

def support : P.Supported (resolution entry).arity :=
  pullSupported entry.route.restriction (original entry) entry.route.arity entry.keepsRegular
    ((installed entry).generated_supported (oldSite entry).generated)
    (SignatureNativeResolvedCodeIdentityPathGeometry.resolvedSupported entry.lower entry.upper)
    (P.generated_supported site.generated)

def display : Endpoint (cylinder (resolution entry).arity) :=
  pullDisplay entry.route.restriction (original entry) entry.route.arity (family entry)

def motion : Motions (display entry) :=
  pullMotion entry.route.restriction (original entry) entry.route.arity (family entry)
    (SignatureNativeResolvedCodeIdentityPathGeometry.motion entry.lower entry.upper)

def matching : EndpointSupport P (display entry) :=
  pullDisplaySupport entry.route.restriction (original entry) entry.route.arity (family entry) entry.keepsRegular
    ((installed entry).generated_supported (oldSite entry).generated)
    (SignatureNativeResolvedCodeIdentityPathGeometry.resolvedSupported entry.lower entry.upper)
    (P.generated_supported site.generated)
    (SignatureNativeResolvedCodeIdentityPathGeometry.displaySupport entry.lower entry.upper)

def sectionAt (X : P.models.Obj) : Map (site.input.space X) ((resolution entry).arity.space X) :=
  selectedSection entry.route.restriction (original entry) entry.route.arity (choose entry) (split entry) X

theorem sectionAt_over (X : P.models.Obj) :
    (sectionAt entry X).thenMap ((resolution entry).toArgument.map X) = Map.identityMap _ :=
  selectedSection_over entry.route.restriction (original entry) entry.route.arity (choose entry) (split entry) X

def roof : Roof site.input (pathShape (cylinder (entry.route.restriction.shape (original entry).arity))) :=
  pullRoof entry.route.restriction (original entry) entry.route.arity
    (SignatureNativeResolvedCodeIdentityPathGeometry.genericClock entry.lower entry.upper)

/-- The selected whole line is exactly the earlier lexical line read at the routed argument. -/
theorem selectedLine (X : P.models.Obj) :
    (readLine ((display entry).family X).classify).substitute (sectionAt entry X) =
      ((resolvedFresh entry.lower entry.upper).line.substitute
        ((SignatureNativeResolvedCodeIdentityInstallation.bound entry.lower entry.upper).chart
          (entry.route.restriction.functor.obj X))).substitute (entry.route.arity.map X) :=
  (SignatureNativeResolvedPathGeometryRestriction.selectedLine entry.route.restriction (original entry)
    entry.route.arity (choose entry) (split entry) (family entry) X).trans
    (congrArg (fun line => line.substitute (entry.route.arity.map X))
      (SignatureNativeResolvedCodeIdentityPathGeometry.selectedLine entry.lower entry.upper
        (entry.route.restriction.functor.obj X)))

end Geometry

def Observes (entry : ResolvedEntry host site) {source : RawTerm} (lexical : LexicalPath host scope source) : Prop :=
  ∀ X, (readLine ((Geometry.display entry).family X).classify).substitute (Geometry.sectionAt entry X) =
    lexical.line.substitute (site.chart X)

structure Read (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  entry : ResolvedEntry host site
  lexical : LexicalPath host scope source
  observes : Observes entry lexical

/-- Read a variable using both the compiler's localized path table and the original lexical checker. -/
def read (functions : Functions host site) (source : RawTerm) : Option (Read host site source) := by
  classical
  exact match source with
  | .variable address => do
    let entry ← functions.resolvedAt address
    let lexical ← lexicalPath host scope (.variable address)
    if observes : Observes entry lexical then some ⟨entry, lexical, observes⟩ else none
  | _ => none

theorem read_replays (functions : Functions host site) {address : Nat} {entry : ResolvedEntry host site}
    (stored : functions.resolvedAt address = some entry) (lexical : LexicalPath host scope (.variable address))
    (observes : Observes entry lexical) : read functions (.variable address) = some ⟨entry, lexical, observes⟩ := by
  classical
  change ((functions.resolvedAt address).bind fun picked =>
    (lexicalPath host scope (.variable address)).bind fun checked =>
      if seen : Observes picked checked then some (⟨picked, checked, seen⟩ : Read host site (.variable address))
      else none) = _
  rw [stored, Option.bind_some, SignatureNativeInstalledCodePathSpines.lexicalPath_replays lexical, Option.bind_some]
  exact dite_eq_left observes

theorem fresh_observes {first last : RawTerm}
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
    Observes (ResolvedEntry.install lower upper) (resolvedFresh lower upper) :=
  fun X => Geometry.selectedLine (ResolvedEntry.install lower upper) X

theorem read_fresh (functions : Functions host site) {first last : RawTerm}
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
    read (advanceShared functions (.resolvedCodeLine lower upper)) (.variable 0) =
      some ⟨ResolvedEntry.install lower upper, resolvedFresh lower upper, fresh_observes lower upper⟩ :=
  read_replays _ (SignatureNativeRawGroundCodePaths.advanceShared_resolved functions lower upper)
    (resolvedFresh lower upper) (fresh_observes lower upper)

structure Call (host : Host.{u}) (site : Site P.paths scope) (start motive method endpoint proof : RawTerm) where
  checked : Elimination host scope start motive method endpoint proof
  path : Read host site proof

def readCall (functions : Functions host site) (start motive method endpoint proof : RawTerm) :
    Option (Call host site start motive method endpoint proof) := do
  let checked ← readCodeJ host scope start motive method endpoint proof
  let path ← read functions proof
  return ⟨checked, path⟩

private def wholeLine {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

theorem Call.observes {start motive method endpoint proof : RawTerm}
    (call : Call host site start motive method endpoint proof) (X : P.models.Obj) :
    (readLine ((Geometry.display call.path.entry).family X).classify).substitute
      (Geometry.sectionAt call.path.entry X) = call.checked.selected.line.substitute (site.chart X) :=
  (call.path.observes X).trans (congrArg (fun line => line.substitute (site.chart X))
    (Option.some.inj (congrArg (fun result => result.bind wholeLine)
      (call.path.lexical.checked.symm.trans call.checked.selected_path_checked))))

/-- If the original source checker accepts a J call at the freshly installed variable, the native reader succeeds. -/
theorem readCall_fresh (functions : Functions host site) {first last start motive method endpoint : RawTerm}
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last)
    {checked : Elimination host
      (scope.bind (SignatureNativeResolvedCodeIdentityInstallation.header lower upper).type)
      start motive method endpoint (.variable 0)}
    (accepted : readCodeJ host _ start motive method endpoint (.variable 0) = some checked) :
    readCall (advanceShared functions (.resolvedCodeLine lower upper)) start motive method endpoint (.variable 0) =
      some ⟨checked, ⟨ResolvedEntry.install lower upper, resolvedFresh lower upper, fresh_observes lower upper⟩⟩ := by
  have reads : readCodeJ host (scope.bind (Head.resolvedCodeLine lower upper).formation)
      start motive method endpoint (.variable 0) = some checked := accepted
  unfold readCall
  rw [reads, read_fresh]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodePathReader
