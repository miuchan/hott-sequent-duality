import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativePrefixCodeLineCanonicalTerminal
import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureNativePrefixCodeLineRoofEquivalence
import CubicalSignatureNativePrefixCartesianPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeNonSingletonCodeLineGeometry

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow category)
open SignatureNativeMixedCodeLineExtension (Cones Marked)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice)
open SignatureNativePrefixCodeLineCanonicalTables (model)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeUniform inverseUniform)
open SignatureNativeNonSingletonEndpointUniformExample (ends fills labelCartesian)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (HypercoverSystem)

noncomputable section

variable {B : Context.{0}} (old : Prefix B) (arity : Shape old.paths)

def relative {X Y : old.models.Obj} (f : old.models.Hom X Y) (side : Bool) :
    UniformFillers (over := matching ((ends old arity side).change f)) Cofibrations.original :=
  SignatureNativePrefixCartesianEndpoints.matchingUniform (ends old arity side) f (labelCartesian old arity f)

/-- The actual terminal choice is available for two contractible Boolean
    endpoint families, even though neither endpoint fibre is singleton. -/
def terminalChoice : TerminalChoice old (ends old arity) :=
  SignatureNativePrefixCodeLineCanonicalTerminal.ofEndpointMatching old (fills old arity)
    (fun X => relative old arity (old.terminal.arrow X))

variable (supported : old.Supported arity)

def endpointSupport (side : Bool) : EndpointSupport old (ends old arity side) :=
  SignatureNativePrefixCartesianPullbacks.support old (ends old arity side) (labelCartesian old arity) supported

def cones : Cones old (ends old arity) :=
  SignatureNativePrefixCodeLineMatchingGlue.cones old (ends old arity) supported (endpointSupport old arity supported)
    (SignatureNativePrefixCodeLineKanRealignment.repairs old (ends old arity) supported (endpointSupport old arity supported))

/-- The full raw signed category has the original hypercover marks, with
    both earlier and whole matching pullbacks chosen over the actual arity. -/
def hypercovers : HypercoverSystem (D := category (ends old arity)) (Marked old (ends old arity)) where
  identities X := ⟨old.identityMarked X.old, ⟨identityUniform X.native⟩⟩
  composition {_ _ _} {f g} before after := ⟨old.composeMarked before.1 after.1,
    ⟨composeUniform f.native g.native (Classical.choice before.2) (Classical.choice after.2)⟩⟩
  isomorphisms {_ _} {f} inverse := by
    obtain ⟨inv⟩ := inverse
    exact ⟨old.isoMarked ⟨inv.inv.native.old,
      congrArg (fun arrow => arrow.native.old) inv.forward_inv,
      congrArg (fun arrow => arrow.native.old) inv.inv_forward⟩,
      ⟨inverseUniform f.native ⟨inv.inv.native, congrArg Arrow.native inv.forward_inv,
        congrArg Arrow.native inv.inv_forward⟩⟩⟩
  baseChange f g mark :=
    let pulled := (cones old arity supported).uniform f g mark
    ⟨pulled.val.cone, pulled.property⟩

/-- This is the actual higher initiality statement for the full category
    of signed lines with the Boolean vertex-table endpoints. -/
def initial {source : old.models.Obj} (prior : InitialAt (C := old.models) old.Marked source) :
    InitialAt (C := category (ends old arity)) (Marked old (ends old arity)) (model source (fills old arity source)) :=
  SignatureNativePrefixCodeLineCanonicalRoofs.initial (fills old arity)
    (fun f mark => SignatureNativeCodeLineCanonicalMarking.marked (fills old arity) f mark (relative old arity f))
    (hypercovers old arity supported) prior

/-- Both endpoints may be chosen whole lines with non-singleton signed
    fibres. Forgetting the line identifies their whole marked roof nerves. -/
def roofEquivalence (source target : Model (ends old arity)) :=
  SignatureNativePrefixCodeLineRoofEquivalence.equivalence (fills old arity)
    (fun side {_ _} move _ => ⟨relative old arity move side⟩) (hypercovers old arity supported) source target

end
end NatCubical.Glue.Sections.SignatureNativeNonSingletonCodeLineGeometry
