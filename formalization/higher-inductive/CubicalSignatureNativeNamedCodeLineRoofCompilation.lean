import CubicalSignatureNativePrefixCodeLineEmptyRoofInitiality
import CubicalSignatureNativePrefixCodeLineSingletonRoofs
import CubicalSignatureNativeReachedRoofCompilation

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeLineRoofCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawTapeCompiler (Resolver Head readHead)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeReachedRoofCompilation (ReachedPlan)
open SignatureNativeSemanticRoofCompilation (Plan)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds emptyModel)
open SignatureNativePrefixCodeLineSingletonRoofs (EndpointSingletons line)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (checked : Checked host site first last)

/-- The exact named branch retains whole roof initiality when the two
    written endpoint totals are empty at the particular reached model. -/
def emptyStep (prior : Model P) (empty : EmptyEnds checked.ends prior.object) : Model checked.next :=
  ⟨emptyModel checked.ends prior.object empty,
    SignatureNativePrefixCodeLineEmptyRoofInitiality.initial P checked.ends prior empty⟩

/-- A named line between singleton endpoint diagrams has the same
    higher initiality as the preceding actual model. -/
def singletonStep (fibres : EndpointSingletons P checked.ends) (prior : Model P) : Model checked.next :=
  ⟨line P checked.ends fibres prior.object,
    SignatureNativePrefixCodeLineSingletonRoofs.initial P checked.ends fibres checked.next.hypercovers prior.outgoing⟩

theorem emptyStep_old (prior : Model P) (empty : EmptyEnds checked.ends prior.object) :
    (emptyStep checked prior empty).object.old = prior.object := rfl

theorem singletonStep_old (fibres : EndpointSingletons P checked.ends) (prior : Model P) :
    (singletonStep checked fibres prior).object.old = prior.object := rfl

variable (resolver : Resolver B host) (state : resolver.State site) {rest : RawSignature}
  (selected : readHead resolver state (.codeIdentity first last) = some (.namedCodeLine checked))

include selected in
private theorem selected_eq {head : Head host site (.codeIdentity first last)}
    (found : readHead resolver state (.codeIdentity first last) = some head) : head = .namedCodeLine checked :=
  Option.some.inj (found.symm.trans selected)

/-- A singleton named line can be inserted as one native semantic step
    while leaving the choice of the subsequent declarations open. -/
def singletonPlan (fibres : EndpointSingletons P checked.ends)
    (later : Plan resolver (resolver.advance state (.namedCodeLine checked)) rest) :
    Plan resolver state (.codeIdentity first last :: rest) :=
  .next (fun _ found => (selected_eq checked resolver state selected found).symm ▸ singletonStep checked fibres)
    (fun _ found => (selected_eq checked resolver state selected found).symm ▸ later)

/-- Discharge the emptiness requirement only at the reached model, then
    continue with the exact advanced state selected by the driver. -/
def emptyReached (prior : Model P) (empty : EmptyEnds checked.ends prior.object)
    (later : ReachedPlan resolver (resolver.advance state (.namedCodeLine checked)) (emptyStep checked prior empty) rest) :
    ReachedPlan resolver state prior (.codeIdentity first last :: rest) :=
  ReachedPlan.selected resolver (.namedCodeLine checked) selected (emptyStep checked prior empty) later

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeLineRoofCompilation
