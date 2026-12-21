import CubicalSignatureNativeBatchedCodeJResolution
import CubicalSignatureNativeLocalizedDecodedPointData
import CubicalSignatureNativePrefixNamedCodeIdentitySource
import CubicalSignatureNativePrefixCodeLineSingletonTerminal
import CubicalSignatureNativePrefixCodeLineKanRealignment
import CubicalSignatureNativeCheckedTapeBoundaryReplay

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityInstallation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport cones)
open SignatureNativePrefixCodeLineKanRealignment (repairs)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixSharedResolutions (Resolution combine projection projection_argument)
open SignatureNativeBatchedCodeJResolution (combineSupported assemble)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeMixedCodeLineNamedExtension (withNamed)
open SignatureNativePrefixCodeIdentitySource (Header bindLine reads_old binding_reads)
open SignatureNativeCodeLineGeometry (Realized changeIdentity signed cylinderMap cylinder_endpoint)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativeCheckedTapeBoundaryReplay (Installation)

universe u
noncomputable section

set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

private abbrev inputs := [lower.resolution, upper.resolution]

/-- Both endpoint computations run over the same original lexical
    arguments, with their own whole resolution coordinates retained. -/
abbrev joint : Resolution site.input := combine (inputs lower upper)

private def signIndex : Bool → Fin (inputs lower upper).length
  | false => ⟨0, Nat.zero_lt_succ 1⟩
  | true => ⟨1, Nat.lt_succ_self 1⟩

private def supportedInput : ∀ i : Fin (inputs lower upper).length, P.Supported ((inputs lower upper).get i).arity :=
  Fin.cases lower.support (fun i => Fin.cases upper.support (fun v => v.elim0) i)

def supported : P.Supported (joint lower upper).arity :=
  combineSupported (P.generated_supported site.generated) (inputs lower upper) (supportedInput lower upper)

private def inputSections (X : P.models.Obj) :
    ∀ i : Fin (inputs lower upper).length, Map (site.input.space X) (((inputs lower upper).get i).arity.space X) :=
  Fin.cases (lower.select X) (fun i => Fin.cases (upper.select X) (fun v => v.elim0) i)

private theorem inputSections_over (X : P.models.Obj) (i : Fin (inputs lower upper).length) :
    (inputSections lower upper X i).thenMap (((inputs lower upper).get i).toArgument.map X) = Map.identityMap _ :=
  Fin.cases (lower.selects X) (fun i => Fin.cases (upper.selects X) (fun v => v.elim0) i) i

private abbrev selected (X : P.models.Obj) :=
  assemble X (inputs lower upper) (inputSections lower upper X) (inputSections_over lower upper X)

abbrev select (X : P.models.Obj) := (selected lower upper X).value

theorem select_over (X : P.models.Obj) :
    (select lower upper X).thenMap ((joint lower upper).toArgument.map X) = Map.identityMap _ :=
  (selected lower upper X).over

private abbrev lowerProjection := projection (inputs lower upper) (signIndex lower upper false)
private abbrev upperProjection := projection (inputs lower upper) (signIndex lower upper true)

theorem select_lower (X : P.models.Obj) :
    (select lower upper X).thenMap ((lowerProjection lower upper).map X) = lower.select X :=
  (selected lower upper X).reads (signIndex lower upper false)

theorem select_upper (X : P.models.Obj) :
    (select lower upper X).thenMap ((upperProjection lower upper).map X) = upper.select X :=
  (selected lower upper X).reads (signIndex lower upper true)

def ends : Bool → Endpoint (joint lower upper).arity
  | false => reindex lower.endpoint (lowerProjection lower upper)
  | true => reindex upper.endpoint (upperProjection lower upper)

def motion : ∀ side, Motions (ends lower upper side)
  | false => reindexMotions lower.endpoint (lowerProjection lower upper) lower.motion
  | true => reindexMotions upper.endpoint (upperProjection lower upper) upper.motion

def certificate : ∀ side, FibreCertificate (P := P) (ends lower upper side) (motion lower upper side)
  | false => lower.certificate.reindex (lowerProjection lower upper) (supported lower upper) lower.support
  | true => upper.certificate.reindex (upperProjection lower upper) (supported lower upper) upper.support

abbrev names (side : Bool) := (certificate lower upper side).naming
abbrev matching (side : Bool) : EndpointSupport P (ends lower upper side) := (certificate lower upper side).support
abbrev terminal := SignatureNativePrefixCodeLineSingletonTerminal.choice P (ends lower upper)
  (fun side => (certificate lower upper side).terminal)
abbrev limits := cones P (ends lower upper) (supported lower upper) (matching lower upper)
  (repairs P (ends lower upper) (supported lower upper) (matching lower upper))

/-- Install the genuine named code line over the common supported
    resolution. Its arrow category keeps the original earlier projection. -/
def next : Prefix B := withNamed P (ends lower upper) (terminal lower upper) (motion lower upper)
  (names lower upper) (limits lower upper)

abbrev restriction := SignatureNativePrefixNamedCodeIdentitySource.restriction P (ends lower upper)
  (terminal lower upper) (motion lower upper) (names lower upper) (limits lower upper)

abbrev coordinates := SignatureNativePrefixNamedCodeIdentitySource.coordinates P (ends lower upper)
  (terminal lower upper) (motion lower upper) (names lower upper) (limits lower upper)

abbrev earlierSite := SignatureNativeRetainedWrittenBoundaries.site (restriction lower upper)
  (coordinates lower upper) site

abbrev header : Header host scope first last := ⟨lower.code, upper.code, lower.checked, upper.checked⟩

theorem selectedEnd (X : P.models.Obj) (side : Bool) :
    (((ends lower upper side).family X).reindex (select lower upper X)) =
      Russell.decodeFibrant (signed (changeIdentity (header lower upper).identity (site.chart X)) side) := by
  cases side with
  | false =>
    change ((lower.endpoint.family X).reindex ((lowerProjection lower upper).map X)).reindex (select lower upper X) = _
    exact (Fibrant.reindex_compose (lower.endpoint.family X) ((lowerProjection lower upper).map X)
      (select lower upper X)).trans
        ((congrArg (lower.endpoint.family X).reindex (select_lower lower upper X)).trans (lower.decodes X))
  | true =>
    change ((upper.endpoint.family X).reindex ((upperProjection lower upper).map X)).reindex (select lower upper X) = _
    exact (Fibrant.reindex_compose (upper.endpoint.family X) ((upperProjection lower upper).map X)
      (select lower upper X)).trans
        ((congrArg (upper.endpoint.family X).reindex (select_upper lower upper X)).trans (upper.decodes X))

/-- Read the actual whole line at the selected common argument. The
    selection is pointwise, and the installed model supplies the whole
    path before its lexical readback. -/
def realized (X : Model (ends lower upper)) :
    Realized (changeIdentity (header lower upper).identity (site.chart X.old)) where
  family := X.family.reindex (cylinderMap (select lower upper X.old))
  atEnd side :=
    (Fibrant.reindex_compose _ _ _).trans
      ((congrArg X.family.reindex (cylinder_endpoint (select lower upper X.old) side)).trans
        ((Fibrant.reindex_compose _ _ _).symm.trans
          ((congrArg (fun family => family.reindex (select lower upper X.old)) (X.atEnd side)).trans
            (selectedEnd lower upper X.old side))))

/-- Bind the original lexical line at the retained generated site,
    with a strict installation over the actual resolved model category. -/
def bound : Site (next lower upper).paths (scope.bind (header lower upper).type) :=
  bindLine (earlierSite lower upper) (header lower upper) (realized lower upper)

theorem bound_old (X : Model (ends lower upper)) :
    ((bound lower upper).chart X).thenMap (baseProjection (scope := scope) (header lower upper).type) =
      site.chart X.old :=
  reads_old (earlierSite lower upper) (header lower upper) (realized lower upper) X

abbrev bound_reads (X : Model (ends lower upper)) :=
  binding_reads (earlierSite lower upper) (header lower upper) (realized lower upper) X

def installation : Installation site (header lower upper).type (bound lower upper) where
  restriction := restriction lower upper
  coordinates := coordinates lower upper
  arity := Morphism.id (bound lower upper).input
  profile _ := rfl
  lexical := bound_old lower upper

theorem accepts : RawType.elaborate host scope (.codeIdentity first last) = some (header lower upper).type :=
  (header lower upper).checked

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityInstallation
