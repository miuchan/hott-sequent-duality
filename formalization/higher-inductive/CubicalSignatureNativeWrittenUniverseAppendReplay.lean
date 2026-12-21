import CubicalSignatureNativeWrittenGuardAppendReplay
import CubicalSignatureNativePrefixUniverseSource

namespace NatCubical.Glue.Sections.SignatureNativeWrittenUniverseAppendReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseSource (bind reads_old)
open SignatureNativePrefixUniverseShapes (weaken weakenMap weakenGenerated)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeWrittenBoundarySubstitution (SiteChange WrittenAlong recheckWritten)
open SignatureNativeWrittenGuardAppendReplay (forgetChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)

universe u v

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {scope : Scope.{u}}
  (site : Site old.paths scope)

/-- Evaluate an earlier site on the original model selected by the
    actual forgetful functor of the new universe. -/
def weakenSite {prior : Scope.{u}} (earlier : Site old.paths prior) : Site (old.adjoinUniverse site.input).paths prior where
  input := weaken site.input earlier.input
  generated := weakenGenerated site.input earlier.generated
  parameter := weakenMap site.input earlier.parameter
  chart X := earlier.chart X.old
  over X := earlier.over X.old

/-- The new universe binds the chosen family, while transport of the
    retained arity and earlier lexical slots is determined by its chart. -/
def installedSiteChange :
    SiteChange (forgetChange scope .universeType) (weakenSite site site) (bind site) where
  arity := Morphism.id (bind site).input
  parameter _ := rfl
  lexical X := reads_old site X

section Earlier

variable {prior : Scope.{u}} {location : Site old.paths prior} {D : Shape old.paths}
  (entry : Endpoint D)

/-- Read an earlier result family and its maps through the actual
    universe extension's old-model projection. -/
def earlierEndpoint : Endpoint (weaken site.input D) where
  family X := entry.family X.old
  change f := entry.change f.old
  map_id X := entry.map_id X.old
  map_comp f g := entry.map_comp f.old g.old

variable {entry} (motion : Motions entry)

def earlierMotion : Motions (earlierEndpoint site entry) where
  value f := motion.value f.old
  projects f := motion.projects f.old
  lower f := motion.lower f.old
  upper f := motion.upper f.old
  graph f := motion.graph f.old

variable {host : Host.{u}} {declared : RawTerm} (target : Target entry host location declared)

def weakenTarget : Target (earlierEndpoint site entry) host (weakenSite site location) declared where
  code := target.code
  checked := target.checked
  index := weakenMap site.input target.index
  names X := target.names X.old

def weakenClause (clause : Clause target motion) : Clause (weakenTarget site target) (earlierMotion site motion) where
  face := clause.face
  written := clause.written
  read := {
    lexical := clause.read.lexical
    checked := clause.read.checked
    code := clause.read.code
    member := clause.read.member
    erased := clause.read.erased
    native := weakenMap site.input clause.read.native
    observes X := clause.read.observes X.old }
  selected := clause.selected
  checked := clause.checked
  atIndex := congrArg (weakenMap site.input) clause.atIndex

variable {motion target} {full : Guard prior.base} {I : Type v}
  (system : Presentation (motion := motion) target full I)

/-- The earlier presentation keeps its checked lexical faces and
    corner proofs and evaluates them in the original underlying model. -/
def weakenPresentation :
    Presentation (motion := earlierMotion site motion) (weakenTarget site target) full I where
  clauses i := weakenClause site motion target (system.clauses i)
  cover := system.cover
  recheck i := ⟨(system.recheck i).written, (system.recheck i).read, (system.recheck i).original⟩
  corners i j := system.corners i j

theorem weaken_boundary :
    (weakenPresentation site system).rule.boundary = weakenMap site.input system.rule.boundary := by
  let preserved := weakenPresentation site system
  apply SignatureNativePrefixResolutionDescent.ext (weakenSite site location).parameter preserved.cover
  intro i
  have oldRead := SignatureNativePrefixCheckedBoundaryCech.reads system.clauses full system.cover system.recheck system.corners i
  have newRead := SignatureNativePrefixCheckedBoundaryCech.reads preserved.clauses full preserved.cover
    preserved.recheck preserved.corners i
  exact newRead.trans (congrArg (weakenMap site.input) oldRead.symm)

end Earlier

section Replay

variable {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {host targetHost : Host.{u}} {declared : RawTerm} {target : Target entry host site declared}
  {full : Guard scope.base} {I : Type v} (system : Presentation (motion := motion) target full I)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel host targetHost Admits) (converts : ConversionReplay host.identity targetHost.identity)
  (applications : ApplicationReads host targetHost Admits) (admitted : Admits (Map.identityMap scope.base))

/-- Recheck every written clause in the installed universe's lexical
    scope, at the actual successor addresses of the retained names. -/
def recheckAfterAppend : WrittenAlong (target := targetHost) (installedSiteChange site) (weakenPresentation site system) :=
  recheckWritten (installedSiteChange site) (weakenPresentation site system) kernel converts applications admitted

variable {AdmitFace : ∀ {next old : Context.{u}}, Map next old → Prop}
  (faceKernel : Kernel targetHost targetHost AdmitFace) (faceConverts : ConversionReplay targetHost.identity targetHost.identity)
  (faceApplications : ApplicationReads targetHost targetHost AdmitFace)
  (faces : ∀ face : Guard scope.base, AdmitFace (inclusion face))

def afterAppend : Presentation (motion := earlierMotion site motion)
    (recheckAfterAppend site system kernel converts applications admitted).declaredTarget
    ((installedSiteChange site).movedFace full) I :=
  (recheckAfterAppend site system kernel converts applications admitted).presentationRecursive
    faceKernel faceConverts faceApplications faces

theorem after_boundary :
    (afterAppend site system kernel converts applications admitted faceKernel faceConverts faceApplications faces).rule.boundary =
      ((installedSiteChange site).onGuard full).thenMap (weakenMap site.input system.rule.boundary) :=
  ((recheckAfterAppend site system kernel converts applications admitted).recursive_boundary
    faceKernel faceConverts faceApplications faces).trans
      (congrArg ((installedSiteChange site).onGuard full).thenMap (weaken_boundary site system))

private theorem guard_identity : (installedSiteChange site).onGuard full =
    Morphism.id (guardShape (bind site).input (bind site).parameter full) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

private theorem rule_with_boundary
    {first last : Morphism (guardShape (bind site).input (bind site).parameter full)
      (total (earlierEndpoint site entry) (earlierMotion site motion))}
    {typedFirst : first.thenMap (projection (earlierEndpoint site entry) (earlierMotion site motion)) =
      (guardInclusion (bind site).input (bind site).parameter full).thenMap (weakenTarget site target).index}
    {typedLast : last.thenMap (projection (earlierEndpoint site entry) (earlierMotion site motion)) =
      (guardInclusion (bind site).input (bind site).parameter full).thenMap (weakenTarget site target).index}
    (same : first = last) :
    (⟨scope.base, (bind site).input, (bind site).parameter, full, (weakenTarget site target).index, first, typedFirst⟩ :
      Rule (earlierEndpoint site entry) (earlierMotion site motion)) =
    ⟨scope.base, (bind site).input, (bind site).parameter, full, (weakenTarget site target).index, last, typedLast⟩ := by
  cases same
  rfl

/-- Installing the genuine represented universe gives the same exact
    native rule for the rechecked earlier written boundary. -/
theorem after_rule :
    (afterAppend site system kernel converts applications admitted faceKernel faceConverts faceApplications faces).rule =
      (weakenPresentation site system).rule := by
  apply rule_with_boundary site
  exact (after_boundary site system kernel converts applications admitted faceKernel faceConverts faceApplications faces).trans
    ((congrArg (fun map => map.thenMap (weakenMap site.input system.rule.boundary))
      (guard_identity (full := full) site)).trans (weaken_boundary site system).symm)

end Replay

end
end NatCubical.Glue.Sections.SignatureNativeWrittenUniverseAppendReplay
