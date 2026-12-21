import CubicalSignatureNativeCheckedPointedUniverse
import CubicalSignatureNativePrefixGuardedFieldReference

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPointedLoop

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixGuardedEndpointSource (Boundary freshCode freshValue fresh_reads)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion retainedNaming selected retainedSupport retainedThin)
open SignatureNativePrefixMemberIdentitySemantics
  (meaning meaning_endpoint derivation evaluated evaluatedIdentity evaluatedProofLine evaluatedTotal evaluatedProjection members members_at)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixExpressions (Morphism)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u})

private abbrev point := SignatureNativeCheckedPointedUniverse.declaration site host
private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev pointSite := SignatureNativeCheckedPointedUniverse.finish site host

/-- The original conversion interface needs to accept the one reflexive
    comparison of the retained type at the just-bound point. -/
abbrev AdmitsPoint :=
  let name := freshCode (old := SignatureNativeCheckedPointedUniverse.universePrefix site)
    (SignatureNativeCheckedPointedUniverse.freshTree site host).evaluate
  host.identity.converts name name

abbrev code := retained (point site host)
abbrev motion := retainedMotion (point site host)

variable (accepted : AdmitsPoint site host)

abbrev endpointRead := selected (point site host) accepted
abbrev loopCode := meaning (code site host) (motion site host) (endpointRead site host accepted) (endpointRead site host accepted)
abbrev loopPaths := meaningPaths (code site host) (motion site host)
  (endpointRead site host accepted) (endpointRead site host accepted) (retainedNaming (point site host))

abbrev boundary : Boundary (old := pointed site host) (loopCode site host accepted) (loopPaths site host accepted).1 :=
  Boundary.unconstrained (old := pointed site host) (loopCode site host accepted) (loopPaths site host accepted).1

/-- The actual point is used twice as the endpoint of the original raw
    identity. Naming, matching limits and terminal data come from its type. -/
def declaration := SignatureNativePrefixMemberIdentityTerminal.declaration
  (code site host) (motion site host) (endpointRead site host accepted) (endpointRead site host accepted)
  (retainedNaming (point site host)) (boundary site host accepted)
  (retainedSupport (point site host)) (retainedThin (point site host))

abbrev installed := SignatureNativePrefixGuardedEndpointSource.next (declaration site host accepted)
abbrev finish := SignatureNativePrefixGuardedEndpointSource.bind (declaration site host accepted)

def loopType : RawType := .decode (.memberIdentity (.variable 1) (.variable 0) (.variable 0))
def written : List RawType := SignatureNativeCheckedPointedUniverse.written ++ [loopType]

/-- Compile the original three declarations in order, using the live
    value of the fresh point from the preceding declaration. -/
def telescope : Checked (P := P) (Q := installed site host accepted) host site written (finish site host accepted) :=
  let one := endpointRead site host accepted
  let tree := derivation (code site host) (motion site host) one one
  (SignatureNativeCheckedPointedUniverse.telescope site host).append
    (.field tree (loopPaths site host accepted).1 (boundary site host accepted)
      (declaration site host accepted) (.nil _))

theorem checked :
    checkSignature host scope written =
      some (SignatureNativePrefixGuardedEndpointSource.finish (old := pointed site host) (loopCode site host accepted)) :=
  (telescope site host accepted).checks

theorem length : (telescope site host accepted).models.length = 3 :=
  (telescope site host accepted).length

section Observations

private abbrev pointRead := endpointRead site host accepted
private abbrev operand := evaluated (code site host) (motion site host)
private abbrev ends := members (code site host) (motion site host) (pointRead site host accepted) (pointRead site host accepted)
private abbrev over := members_at (code site host) (motion site host) (pointRead site host accepted) (pointRead site host accepted)

variable (X : (installed site host accepted).models.Obj)

private theorem decoded :
    (evaluatedIdentity (code site host) (motion site host) (pointRead site host accepted) (pointRead site host accepted)).family X.old =
      (loopCode site host accepted).endpoint.family X.old :=
  congrArg (fun entry => entry.family X.old)
    (meaning_endpoint (code site host) (motion site host) (pointRead site host accepted) (pointRead site host accepted)).symm

private theorem read_projects {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (readSame same).thenMap first.family.projection = next.family.projection := by
  cases same
  rfl

private abbrev selectedProof := X.value.thenMap (readSame (decoded site host accepted X))

private theorem selected_over :
    (selectedProof site host accepted X).thenMap
      ((evaluatedIdentity (code site host) (motion site host) (pointRead site host accepted)
        (pointRead site host accepted)).family X.old).family.projection = Map.identityMap _ :=
  (congrArg X.value.thenMap (read_projects (decoded site host accepted X))).trans X.over

/-- The actual third field gives a complete loop in the original family's
    total space, retaining the original varying indices. -/
def whole :
    Map ((pointSite site host).input.space X.old)
      (paths ((evaluatedTotal (code site host) (motion site host)).space X.old)) :=
  (selectedProof site host accepted X).thenMap
    (evaluatedProofLine (code site host) (motion site host) (pointRead site host accepted) (pointRead site host accepted) X.old)

/-- Both restrictions of the complete loop read the very same stored point. -/
theorem whole_end (side : Bool) :
    (whole site host accepted X).thenMap (endpoint _ side) = ((pointRead site host accepted).value.map X.old) := by
  have printed := SignatureNativePrefixMemberIdentitySemantics.proofLine_end (operand site host)
    (Morphism.id (pointSite site host).input) (ends site host accepted) (over site host accepted) X.old side
  have named := congrArg (fun map => map.thenMap ((ends site host accepted side).map X.old))
    (selected_over site host accepted X)
  cases side
  · exact (congrArg (selectedProof site host accepted X).thenMap printed).trans named
  · exact (congrArg (selectedProof site host accepted X).thenMap printed).trans named

/-- The loop fixes the entire projected index line, on all cube probes. -/
theorem whole_projects :
    (whole site host accepted X).thenMap (applyPaths ((evaluatedProjection (code site host) (motion site host)).map X.old)) =
      constant ((pointSite site host).input.space X.old) := by
  have printed := SignatureNativePrefixMemberIdentitySemantics.proofLine_projects (operand site host)
    (Morphism.id (pointSite site host).input) (ends site host accepted) (over site host accepted) X.old
  exact (congrArg (selectedProof site host accepted X).thenMap printed).trans
    (congrArg (fun map => map.thenMap (constant _)) (selected_over site host accepted X))

end Observations
end
end NatCubical.Glue.Sections.SignatureNativeCheckedPointedLoop
