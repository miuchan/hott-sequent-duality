import CubicalSignatureNativeLoweredGuardedRoofs
import CubicalSignatureNativePrefixCodeLineEmptyRoofInitiality
import CubicalSignatureNativePrefixCodeLineSingletonRoofs
import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureNativeReachableCodeLineInitiality

namespace NatCubical.Glue.Sections.SignatureNativeLoweredRoofCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeMixedRecipeCompiler (Leaf Checked)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeRawRoofInitiality (Model sortStep)
open SignatureNativePrefixCodeLineModels (Endpoint category)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds emptyModel)
open SignatureNativePrefixCodeLineSingletonRoofs (EndpointSingletons line)
open SignatureNativePrefixCodeLineCanonicalRoofs (initialFromEndpoints)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open SignatureNativeLoweredGuardedRoofs (CoveredAt install)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (HypercoverSystem)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

inductive LineAdmission {A : Shape P.paths} (ends : Bool → Endpoint A) (X : P.models.Obj) : Type (u+1) where
  | empty : EmptyEnds ends X → LineAdmission ends X
  | singleton : EndpointSingletons P ends → LineAdmission ends X
  | uniform (fills : ∀ Y : P.models.Obj, ∀ side,
      UniformFillers (over := ((ends side).family Y).family.projection) Cofibrations.original)
      (relative : ∀ side, Preserves (P := P) (ends side)) : LineAdmission ends X
  | reachable
      (source : ∀ side, SignatureNativeReachableCodeLineInitiality.Fill (ends := ends) X side)
      (relative : ∀ side, Preserves (P := P) (ends side))
      (targets : ∀ target : SignatureNativePrefixCodeLineModels.Model ends,
        Nonempty (SignatureNativeReachableCodeLineInitiality.Fill (ends := ends) target.old false)) :
      LineAdmission ends X

/-- Install the same choices on both the direct and lowered line heads. -/
def installLine {A : Shape P.paths} {ends : Bool → Endpoint A} (prior : Model P)
    (covers : HypercoverSystem (D := category ends) (Marked P ends)) (ready : LineAdmission ends prior.object) :
    Σ X : SignatureNativePrefixCodeLineModels.Model ends, InitialAt (C := category ends) (Marked P ends) X :=
  match ready with
  | .empty empty => ⟨emptyModel ends prior.object empty, SignatureNativePrefixCodeLineEmptyRoofInitiality.initial P ends prior empty⟩
  | .singleton fibres => ⟨line P ends fibres prior.object,
      SignatureNativePrefixCodeLineSingletonRoofs.initial P ends fibres covers prior.outgoing⟩
  | .uniform fills relative => ⟨SignatureNativePrefixCodeLineCanonicalTables.model prior.object (fills prior.object),
      initialFromEndpoints fills prior.object relative covers prior.outgoing⟩
  | .reachable source relative targets => ⟨SignatureNativePrefixCodeLineCanonicalTables.model prior.object source,
      SignatureNativeReachableCodeLineInitiality.initial source relative covers prior.outgoing targets⟩

theorem installLine_retains {A : Shape P.paths} {ends : Bool → Endpoint A} (prior : Model P)
    (covers : HypercoverSystem (D := category ends) (Marked P ends)) (ready : LineAdmission ends prior.object) :
    (installLine prior covers ready).1.old = prior.object := by
  cases ready <;> rfl

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}
  {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

/-- Test the actual terminal declaration after opening its original mixed
    binder spine. In either identity branch, retain both interpreted ends. -/
def Admission (X : P.models.Obj) : Leaf host P recipe site → Type (u+1)
  | .universe _ => PUnit
  | .decoded _ data => ULift (PLift (CoveredAt data.guard.rule X))
  | .identity header data => LineAdmission (endpoints _ header data.lower data.upper) X
  | .namedIdentity _ data => LineAdmission data.ends X

def installLeaf (leaf : Leaf host P recipe site) (prior : Model P) (ready : Admission prior.object leaf) :
    Model leaf.next := by
  cases leaf with
  | «universe» => exact (sortStep _).apply prior
  | decoded _ data => exact install data.guard.rule data.guard.evaluation prior ready.down.down
  | identity _ data =>
    let built := installLine prior (SignatureNativeMixedCodeLineEvaluated.adjoin P data.operations).hypercovers ready
    exact ⟨built.1, built.2⟩
  | namedIdentity _ data =>
    let built := installLine prior data.next.hypercovers ready
    exact ⟨built.1, built.2⟩

theorem installLeaf_retains (leaf : Leaf host P recipe site) (prior : Model P) (ready : Admission prior.object leaf) :
    (ancestor leaf).functor.obj (installLeaf leaf prior ready).object = prior.object := by
  cases leaf with
  | «universe» => rfl
  | decoded _ _ => rfl
  | identity _ data => exact installLine_retains prior (SignatureNativeMixedCodeLineEvaluated.adjoin P data.operations).hypercovers ready
  | namedIdentity _ data => exact installLine_retains prior data.next.hypercovers ready

/-- A lowered head uses the verified model of its exact installed prefix,
    with its existing lexical openings and original marks. -/
def installHead (head : Checked (host := host) site written) (prior : Model P)
    (ready : Admission prior.object head.result.leaf) : Model (Head.lowered head).next :=
  installLeaf head.result.leaf prior ready

end
end NatCubical.Glue.Sections.SignatureNativeLoweredRoofCompilation
