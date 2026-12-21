import CubicalSignatureNativeJointRoofReplacement
import CubicalSignatureNativePrefixGuardedEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedJointIdentityPathKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres adjoin)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeJointRoofReplacement (identityJoint)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B}

/-- The ordinary guarded cell layer retains the old joint endpoint
    fibration, since its exact selected product and path forget to
    the old product and path and its test is the original one. -/
def guard (rule : SignatureNativeGuardedCellModels.Rule old.carrier)
    (evaluate : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), Evaluation rule (old.paths f))
    (Y : SignatureNativeGuardedCellModels.Model rule)
    (prior : old.Fibration (identityJoint old Y.old)) :
    (old.guard rule evaluate).Fibration (identityJoint (old.guard rule evaluate) Y) :=
  prior

/-- The guarded endpoint layer also retains the original simultaneous
    endpoint fibration of its earlier path. Values in its guarded
    path are the original selected names. -/
def endpointGuard {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule old.terminal.obj)
    (base : old.Supported D) (output : EndpointSupport old entry) (Y : Model rule)
    (prior : old.Fibration (identityJoint old Y.old)) :
    (adjoin rule names fibres base output).Fibration (identityJoint (adjoin rule names fibres base output) Y) :=
  prior

end
end NatCubical.Glue.Sections.SignatureNativeGuardedJointIdentityPathKan
