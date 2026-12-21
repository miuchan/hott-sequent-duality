import CubicalSignatureNativeGuardedEndpointRoofLifting
import CubicalSignatureNativeReachedRoofCompilation
import CubicalSignatureNativeFullGuardedJTape
import CubicalSignatureNativeHeadRoofAdmission

namespace NatCubical.Glue.Sections.SignatureNativeReachedJRoofContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (argument)
open SignatureNativeFullGuardedJTape (rawSignature compiler_runs compiledHead continuation resolved)
open SignatureNativeCodeSlotResolver (Choices resolver)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawTapeCompiler (readHead readHead_resolvedEndpoint)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeGuardedEndpointRoofLifting (CoveredAt resolvedCovered)
open SignatureNativeReachedRoofCompilation (ReachedPlan atModel compiledModel)
open SignatureNativeSemanticRoofCompilation (Plan)
open SignatureNativeFreeFragmentCompilation (universe_terminal)
open SignatureNativeHeadRoofAdmission (Admitted)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) {annotation : RawTerm} (written : CheckedRefl earlier annotation)
  (choices : Choices B host) (slots : CodeSlots host site) (prior : Model P)

local notation "Written" => rawSignature
  (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) (annotation := annotation)

private abbrev jIdentity (domain first motive method last proof annotation : RawTerm) :=
  SignatureNativeGuardedLocalizedJReflexivity.identitySource
    (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) annotation

local notation "Source" => jIdentity domain first motive method last proof annotation

variable (covered : ∀ {d : Nat} (point : (site.input.space prior.object).At d),
  face.Holds ((site.parameter.map prior.object).apply point))

include covered in
private theorem resolved_guard : CoveredAt (resolved earlier face written).rule prior.object :=
  fun point => covered (((argument earlier face).map prior.object).apply point)

/-- The actual resolved identity uses guard coverage at the reached
    model, and the following universe uses its intrinsic free step. -/
def plan (chosen : readHead (resolver choices) slots (.decode Source) = some (compiledHead earlier face written)) :
    ReachedPlan (resolver choices) slots prior Written :=
  let next := resolvedCovered (resolved earlier face written) prior (resolved_guard earlier face written prior covered)
  ReachedPlan.selected (resolver choices) (compiledHead earlier face written) chosen next
    (atModel (resolver choices)
      (Plan.universeHead (resolver choices) universe_terminal (fun head _ => .finish ((resolver choices).advance _ head))) next)

/-- The original executable run retains the earlier model and gives
    contractions of every outgoing marked roof nerve at its final prefix. -/
def model
    (ordinary : SignatureNativeCodeSlotResolver.represented choices slots Source = none)
    (reads : choices.resolvedEndpoint slots Source = some (resolved earlier face written)) :
    Model (continuation earlier face written choices slots).finalPrefix :=
  compiledModel (resolver choices) (compiler_runs earlier face written choices slots ordinary reads)
    (plan earlier face written choices slots prior covered (readHead_resolvedEndpoint (resolver choices) slots ordinary reads))

/-- The combined head conditions certify the same written continuation. -/
def admission : Admitted host (continuation earlier face written choices slots).tape prior :=
  .cons (.covered (resolved_guard earlier face written prior covered)) (.cons PUnit.unit (.nil _))

theorem admission_model
    (ordinary : SignatureNativeCodeSlotResolver.represented choices slots Source = none)
    (reads : choices.resolvedEndpoint slots Source = some (resolved earlier face written)) :
    (admission earlier face written choices slots prior covered).model =
      model earlier face written choices slots prior covered ordinary reads := rfl

theorem retains_prior
    (ordinary : SignatureNativeCodeSlotResolver.represented choices slots Source = none)
    (reads : choices.resolvedEndpoint slots Source = some (resolved earlier face written)) :
    (model earlier face written choices slots prior covered ordinary reads).object.old.old = prior.object := rfl

theorem checks :
    checkSignature host scope Written = some (continuation earlier face written choices slots).finalScope :=
  (continuation earlier face written choices slots).tape.checks

end
end NatCubical.Glue.Sections.SignatureNativeReachedJRoofContinuation
