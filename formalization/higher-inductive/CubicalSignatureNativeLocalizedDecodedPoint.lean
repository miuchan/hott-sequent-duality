import CubicalSignatureNativeLocalizedDecodedPointData
import CubicalSignatureNativeLocalizedFillerEvaluation
import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedDecodedPoint

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureSurface (MemberAt Term)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativePrefixMemberIdentityTerminal (toTerminalFibres)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixGuardedEndpoints (Rule adjoin weaken weakenMap weakenGenerated constructorValue)
open SignatureNativePrefixRestrictions (identity_motion)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint Head)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureLexicalChartReindex (observeMember observe_lift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

variable {source : RawTerm} (point : Checked host site source)

/-- A certified strict operand is a localized operand over the
    identity resolution, with exactly its original whole family. -/
def fromOriginal (read : Read host site source)
    (certificate : FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :
    Checked host site source where
  resolution := ⟨site.input, Morphism.id _, fun X => UniformFillers.identity (site.input.space X) Cofibrations.original⟩
  endpoint := read.tree.evaluate.endpoint
  motion := read.tree.motions read.leaves
  support := P.generated_supported site.generated
  certificate := certificate
  code := read.tree.evaluate.code
  checked := read.tree.checked
  select _ := Map.identityMap _
  selects _ := rfl
  decodes X := (read.tree.evaluate.endpoint.family X).reindex_identity

def rule : Rule point.endpoint point.motion where
  profile := scope.base
  input := point.resolution.arity
  parameter := point.resolution.toArgument.thenMap site.parameter
  face := empty scope.base
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun item => (Extent.empty_elim item.property).elim, fun item _ => (Extent.empty_elim item.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun item => (Extent.empty_elim item.property).elim
    preserves _ := Map.equal_of_apply_eq fun item => (Extent.empty_elim item.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun item => (Extent.empty_elim item.property).elim)

abbrev next : Prefix B :=
  adjoin (rule point) point.certificate.naming (toTerminalFibres (rule point) P.terminal.obj point.certificate.terminal)
    point.support point.certificate.support

abbrev formed : TypeForm scope.total := .decoded point.code

variable (X : (next point).models.Obj)

abbrev installed := (point.select X.old).thenMap X.value

private theorem installed_index {d : Nat} (item : (site.input.space X.old).At d) :
    (point.endpoint.family X.old).family.projection.apply ((installed point X).apply item) =
      (point.select X.old).apply item :=
  congrArg (fun map => map.apply ((point.select X.old).apply item)) X.over

private abbrev lexicalFamily := Russell.decodeFibrant point.code.name
private abbrev selectedFamily := (point.endpoint.family X.old).reindex (point.select X.old)

private theorem agrees : (lexicalFamily point).reindex (site.chart X.old) = selectedFamily point X :=
  (Russell.decodeFibrant_reindex _ _).trans (point.decodes X.old).symm

private abbrev selectedLift := (point.endpoint.family X.old).family.reindexLift (point.select X.old)

private def pull : Map (site.input.space X.old) (selectedFamily point X).family.total :=
  liftMap (selectedLift point X) (Map.identityMap _) (installed point X) (installed_index point X)

private abbrev lexicalProjection := (lexicalFamily point).family.realizedMap (site.chart X.old)
  (congrArg Fibrant.family (agrees point X))

private def installedGraph : Graph (formed point) (site.chart X.old) where
  value := (pull point X).thenMap (lexicalProjection point X).value
  over := Map.equal_of_apply_eq fun item => ((lexicalProjection point X).over ((pull point X).apply item)).trans
    (congrArg (site.chart X.old).apply ((selectedLift point X).lift_parameter _ _ (installed_index point X item)))

/-- The original scope remains over its original generated shape. The
new member reads the actual installed value at the selected section. -/
def bound : Site (next point).paths (scope.bind (formed point)) where
  input := weaken (rule point) point.certificate.naming site.input
  generated := weakenGenerated (rule point) point.certificate.naming site.generated
  parameter := weakenMap (rule point) point.certificate.naming site.parameter
  chart X := (installedGraph point X).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters) (installedGraph point X).lift_over).trans (site.over X.old)

theorem bound_old : ((bound point).chart X).thenMap (baseProjection (scope := scope) (formed point)) = site.chart X.old :=
  (installedGraph point X).lift_over

def resolved : ResolvedEndpoint host site source where
  result := point.resolution.arity
  display := point.endpoint
  motion := point.motion
  rule := rule point
  names := point.certificate.naming
  fibres := toTerminalFibres (rule point) P.terminal.obj point.certificate.terminal
  supported := point.support
  matching := point.certificate.support
  formed := formed point
  checked := .decode point.checked
  bound := bound point
  argument := ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := site.input) f.old⟩
  profile _ := rfl
  lexical := bound_old point

abbrev head := Head.resolvedEndpoint (resolved point)

/-- The installed constructor still has the actual localized argument. -/
def constructorRoof : Roof (bound point).input (weaken (rule point) point.certificate.naming (total point.endpoint point.motion)) where
  resolution := ⟨weaken (rule point) point.certificate.naming point.resolution.arity,
    weakenMap (rule point) point.certificate.naming point.resolution.toArgument, fun X => point.resolution.uniform X.old⟩
  read := constructorValue (rule point) point.certificate.naming

theorem constructor_evaluates : (evaluateLocalized (P := (next point).paths) X).map (constructorRoof point).localizedMap =
    Carrier.graph (installed point X) :=
  evaluate_section (constructorRoof point) X (point.select X.old) (point.selects X.old)

abbrev freshCode := (baseProjection (scope := scope) (formed point)).thenMap point.code.name

def fresh : MemberAt (freshCode point) :=
  SignatureLexical.member (baseProjection (scope := scope) (formed point)) point.code.name
    (hereMap (formed point)).value (hereMap (formed point)).over

theorem fresh_checked : (RawTerm.elaborate host (scope.bind (formed point)) (.variable 0)).bind Value.eraseCore =
    some (.member (freshCode point) (fresh point)) := rfl

theorem fresh_observes : ((bound point).chart X).thenMap (observeMember (fresh point)) =
    (installed point X).thenMap (Russell.classifyTotal (point.endpoint.family X.old)).value := by
  let graph := installedGraph point X
  let names := (Russell.decoded.reindexFamilyMap point.code.name).value
  have fresh_names := observe_lift (baseProjection (scope := scope) (formed point)) point.code.name
    (hereMap (formed point)).value (hereMap (formed point)).over
  have observes : graph.value.thenMap names = (pull point X).thenMap (Russell.classifyTotal (selectedFamily point X)).value :=
    congrArg (pull point X).thenMap ((congrArg (lexicalProjection point X).value.thenMap (classify_decoded point.code.name)).symm.trans
      (ambient_universal _ _ _ (agrees point X)))
  have included : (pull point X).thenMap ((point.endpoint.family X.old).family.reindexFamilyMap (point.select X.old)).value =
      installed point X :=
    Map.equal_of_apply_eq fun item => (selectedLift point X).lift_value _ _ (installed_index point X item)
  exact (congrArg graph.lift.thenMap fresh_names).trans ((congrArg (fun map => map.thenMap names) graph.lift_value).trans
    (observes.trans ((congrArg (pull point X).thenMap (ambient_universal _ _ _ rfl).symm).trans
      (congrArg (fun map => map.thenMap (Russell.classifyTotal (point.endpoint.family X.old)).value) included))))

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedDecodedPoint
