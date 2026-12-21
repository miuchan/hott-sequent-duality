import CubicalSignatureNativeRealizedInitiality
import CubicalSignatureNativeGuardedEndpointRoofLifting
import CubicalSignatureNativeLoweredGuardedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCoveredRealizedInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativeRawTapeCompiler (Head Represented ResolvedEndpoint)
open SignatureNativeMixedRecipeCompiler (Leaf Checked)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativeGuardedEndpointRoofLifting
  (CoveredAt ThinAt RoofLifts boundaryModel covered_before projectRoofs liftRoofs originalToLift RightLift)
open SignatureNativeLoweredGuardedRoofs (LeafCoveredAt)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativeRealizedInitiality (Outgoing HeadAdmission alongFree)
open SignatureNativeRawRoofInitiality (sortStep)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open OperationalHypercovers (Cocycle)
open RoofNerves

universe u v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)
  {B : Context.{u}} {P : Prefix B}

section EndpointGuard

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)

private abbrev Field := SignatureNativePrefixGuardedEndpoints.Model rule
private abbrev newRoofs (source target : Field rule) :=
  Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => P.Marked move.old) source target

/-- The original literal lift comparison propagates realized
    initiality from the earlier model along the actual guarded roofs. -/
def endpointOutgoing (source : Field rule) (prior : Outgoing eval P source.old)
    (thin : ThinAt rule source.old) (lifts : ∀ target : Field rule, RoofLifts rule source target)
    (target : Field rule) : Inverse (eval.roofPoint (newRoofs rule source target)) :=
  eval.retractPoint (prior target.old)
    (projectRoofs rule source target) (liftRoofs rule source target (lifts target) thin)
    (.reverse (.step (Nerve.transformationHomotopy (originalToLift rule source target (lifts target) thin))))

variable {start : P.models.Obj}

/-- At a covered earlier model use the already checked guarded
    boundary as the whole chosen field. Old roof apices read back
    the same coverage along the original left legs. -/
def endpointCovered (covered : CoveredAt rule start) (prior : Outgoing eval P start)
    (target : Field rule) : Inverse (eval.roofPoint (newRoofs rule (boundaryModel rule start covered) target)) :=
  endpointOutgoing eval rule (boundaryModel rule start covered) prior
    (fun point outside => (outside (covered point)).elim)
    (fun _ roof => RightLift.ofCovered rule (covered_before rule roof.left covered)) target

def installedEndpoint (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
    (supported : P.Supported D) (matching : EndpointSupport P entry)
    (prior : SignatureNativeRealizedInitiality.Model eval P) (covered : CoveredAt rule prior.object) :
    SignatureNativeRealizedInitiality.Model eval (adjoin rule names terminal supported matching) :=
  ⟨boundaryModel rule prior.object covered, endpointCovered eval rule covered prior.outgoing⟩

end EndpointGuard

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}
  {start : P.models.Obj}

/-- Install the exact selected represented guard head with its
    original boundary and realized outgoing property. -/
def representedCovered (head : Represented host site code) (covered : CoveredAt head.boundary.rule start) :
    HeadAdmission eval (Head.represented head) start where
  field := boundaryModel head.boundary.rule start covered
  retains := rfl
  propagate prior := endpointCovered eval head.boundary.rule covered prior

/-- The same original guard coverage is used after resolving a
    checked endpoint before opening its bound slot. -/
def resolvedCovered (head : ResolvedEndpoint host site code) (covered : CoveredAt head.rule start) :
    HeadAdmission eval (Head.resolvedEndpoint head) start where
  field := boundaryModel head.rule start covered
  retains := rfl
  propagate prior := endpointCovered eval head.rule covered prior

section CarrierGuard

open SignatureNativeLoweredGuardedRoofs (field project restore originalToRestored)

variable (rule : SignatureNativeGuardedCellModels.Rule P.carrier)
  (covered : SignatureNativeLoweredGuardedRoofs.CoveredAt rule start)

/-- The actual restored carrier-guard roofs compare by their
    original strict graph at every simplex. -/
def carrierOutgoing (prior : Outgoing eval P start) (target : SignatureNativeGuardedCellModels.Model rule) :
    Inverse (eval.roofPoint (Cocycle.category (D := SignatureNativeGuardedCellModels.category rule)
      (fun {_ _} move => P.Marked move.old) (field rule start covered) target)) :=
  eval.retractPoint (prior target.old) (project rule covered target) (restore rule covered target)
    (.reverse (.step (Nerve.transformationHomotopy (originalToRestored rule covered target))))

def installedCarrier (evaluate : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), Evaluation rule (P.paths f))
    (prior : Outgoing eval P start) : SignatureNativeRealizedInitiality.Model eval (P.guard rule evaluate) :=
  ⟨field rule start covered, carrierOutgoing eval rule covered prior⟩

end CarrierGuard

section Lowered

variable {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

private def installLeaf (leaf : Leaf host P recipe site) (covered : LeafCoveredAt start leaf) :
    Σ field : leaf.next.models.Obj, PLift ((ancestor leaf).functor.obj field = start) ×
      (Outgoing eval P start → Outgoing eval leaf.next field) := by
  cases leaf with
  | «universe» site =>
    let step := sortStep site.input
    exact ⟨step.free.obj start, ⟨rfl⟩, fun prior => (alongFree eval step ⟨start, prior⟩).outgoing⟩
  | decoded read values =>
    exact ⟨SignatureNativeLoweredGuardedRoofs.field values.guard.rule start covered, ⟨rfl⟩,
      fun prior => carrierOutgoing eval values.guard.rule covered prior⟩
  | identity _ _ => exact covered.elim
  | namedIdentity _ _ => exact covered.elim

/-- Both the original lowered universe and covered decoded leaves
    propagate the realized property under the actual binder spine. -/
def loweredCovered (head : Checked (host := host) site written) (covered : LeafCoveredAt start head.result.leaf) :
    HeadAdmission eval (Head.lowered head) start :=
  let tested := installLeaf eval head.result.leaf covered
  ⟨tested.1, tested.2.1.down, tested.2.2⟩

end Lowered

end
end NatCubical.Glue.Sections.SignatureNativeCoveredRealizedInitiality
