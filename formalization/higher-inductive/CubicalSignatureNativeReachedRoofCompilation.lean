import CubicalSignatureNativeSemanticRoofCompilation

namespace NatCubical.Glue.Sections.SignatureNativeReachedRoofCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature SignatureDerives)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Resolver Head Tape Result readHead compile compile_exact)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeSemanticRoofCompilation (Plan)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady CertifiedTape compile_complete)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}
  {P Q : Prefix B} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}

/-- Each semantic step is justified at the actual model reached by the
    preceding steps. Its continuation uses the model it constructs and
    the state advanced by the original compiler. -/
inductive ReachedPlan (resolver : Resolver B host) :
    {P : Prefix B} → {scope : Scope.{u}} → {site : Site P.paths scope} →
      resolver.State site → Model P → RawSignature → Type (u+3) where
  | finish {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      (state : resolver.State site) (prior : Model P) : ReachedPlan resolver state prior []
  | next {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      {state : resolver.State site} {prior : Model P} {written : RawType} {rest : RawSignature}
      (install : ∀ head : Head host site written, readHead resolver state written = some head → Model head.next)
      (later : ∀ (head : Head host site written) (selected : readHead resolver state written = some head),
        ReachedPlan resolver (resolver.advance state head) (install head selected) rest) :
      ReachedPlan resolver state prior (written :: rest)

variable (resolver : Resolver B host)

/-- A known exact resolver read needs only its selected model and tail. -/
def ReachedPlan.selected {state : resolver.State site} {prior : Model P} {written : RawType} {rest : RawSignature}
    (head : Head host site written) (reads : readHead resolver state written = some head)
    (model : Model head.next) (later : ReachedPlan resolver (resolver.advance state head) model rest) :
    ReachedPlan resolver state prior (written :: rest) := by
  let install (other : Head host site written) (found : readHead resolver state written = some other) : Model other.next :=
    (Option.some.inj (reads.symm.trans found)) ▸ model
  refine .next install ?_
  intro other found
  have same : head = other := Option.some.inj (reads.symm.trans found)
  subst other
  exact later

/-- A semantic plan uniform in its starting model applies at each
    particular starting model. This retains the exact old constructions. -/
def atModel : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {state : resolver.State site}
    {written : RawSignature}, Plan resolver state written → (prior : Model P) → ReachedPlan resolver state prior written
  | _, _, _, state, [], .finish _, prior => .finish state prior
  | _, _, _, _, _ :: _, .next install later, prior =>
    .next (fun head picked => install head picked prior)
      (fun head picked => atModel (later head picked) (install head picked prior))

variable {written : RawSignature}

def runTape (tape : Tape host site written finish) :
    (state : resolver.State site) → (prior : Model P) → ReachedPlan resolver state prior written →
      tape.Fits resolver state → Model Q := by
  induction tape with
  | nil _ => exact fun _ prior _ _ => prior
  | cons head _ runRest =>
    intro state prior plan selected
    cases plan with
    | next install later =>
      exact runRest (resolver.advance state head) (install head selected.1) (later head selected.1) selected.2

theorem runTape_atModel (tape : Tape host site written finish) :
    ∀ (state : resolver.State site) (plan : Plan resolver state written) (prior : Model P)
      (selected : tape.Fits resolver state),
    runTape resolver tape state prior (atModel resolver plan prior) selected =
      SignatureNativeSemanticRoofCompilation.runTape resolver tape state plan selected prior := by
  induction tape with
  | nil _ => intro _ _ _ _; rfl
  | cons head _ same =>
    intro state plan prior selected
    cases plan with
    | next install later =>
      exact same (resolver.advance state head) (later head selected.1) (install head selected.1 prior) selected.2

/-- Follow the compiled tape with the chosen model at every step. The
    returned witness is in the actual final marked category. -/
def compiledModel {state : resolver.State site} {result : Result resolver site written} {prior : Model P}
    (accepted : compile resolver site state written = some result)
    (plan : ReachedPlan resolver state prior written) : Model result.finalPrefix :=
  runTape resolver result.tape state prior plan ((compile_exact resolver state result).mp accepted).1

section Native

variable {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) conversion external applications identity

/-- The original derivation, checker coverage and reached-model plan
    yield a verified model at the exact declarative final scope. -/
theorem compile_from_derivation (state : State host site) (ready : StateReady state)
    (derivation : SignatureDerives host scope written final) (geometry : CertifiedTape Driver state written)
    {prior : Model P} (plan : ReachedPlan Driver state prior written) :
    ∃ result : Result Driver site written,
      compile Driver site state written = some result ∧ result.finalScope = final ∧ Nonempty (Model result.finalPrefix) := by
  obtain ⟨result, accepted, sameScope⟩ := compile_complete conversion external applications identity state ready derivation geometry
  exact ⟨result, accepted, sameScope, ⟨compiledModel Driver accepted plan⟩⟩

end Native
end
end NatCubical.Glue.Sections.SignatureNativeReachedRoofCompilation
