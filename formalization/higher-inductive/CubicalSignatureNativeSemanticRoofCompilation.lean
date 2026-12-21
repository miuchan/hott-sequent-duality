import CubicalSignatureNativeFreeFragmentCompilation

namespace NatCubical.Glue.Sections.SignatureNativeSemanticRoofCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature SignatureDerives)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Resolver Head Tape Result readHead compile compile_exact)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeFreeFragmentCompilation (HeadCoverage UniverseTerminal universeHeadStep)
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

/-- Semantic instructions for the heads selected by the existing
    compiler. Each head can carry roof contractions by any verified
    construction on its actual native model category. -/
inductive Plan (resolver : Resolver B host) :
    {P : Prefix B} → {scope : Scope.{u}} → {site : Site P.paths scope} →
      resolver.State site → RawSignature → Type (u+3) where
  | finish {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} (state : resolver.State site) :
      Plan resolver state []
  | next {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      {state : resolver.State site} {written : RawType} {rest : RawSignature}
      (install : ∀ head : Head host site written, readHead resolver state written = some head →
        Model P → Model head.next)
      (later : ∀ head : Head host site written, readHead resolver state written = some head →
        Plan resolver (resolver.advance state head) rest) :
      Plan resolver state (written :: rest)

variable (resolver : Resolver B host)

namespace Plan

/-- A universe at the end of an arbitrary written binder spine
    supplies its native roof comparison directly. -/
def universeHead {state : resolver.State site} {written : RawType} {rest : RawSignature}
    (ended : UniverseTerminal written)
    (later : ∀ head : Head host site written, readHead resolver state written = some head →
      Plan resolver (resolver.advance state head) rest) : Plan resolver state (written :: rest) :=
  .next (fun head _ prior => (universeHeadStep head ended).apply prior) later

/-- The previously derived strict fragment remains usable between
    steps that use a different proof of roof initiality. -/
def covered {state : resolver.State site} {written : RawType} {rest : RawSignature}
    (geometry : ∀ head : Head host site written, readHead resolver state written = some head → HeadCoverage head)
    (later : ∀ head : Head host site written, readHead resolver state written = some head →
      Plan resolver (resolver.advance state head) rest) : Plan resolver state (written :: rest) :=
  .next (fun head selected prior => (Classical.choice (geometry head selected).step).apply prior) later

def ofCoverage : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    (state : resolver.State site) (written : RawSignature),
    SignatureNativeFreeFragmentCompilation.Coverage resolver state written → Plan resolver state written
  | _, _, _, state, [], _ => .finish state
  | _, _, _, state, _ :: rest, geometry =>
    covered resolver (fun head selected => (geometry head selected).1)
      (fun head selected => ofCoverage (resolver.advance state head) rest (geometry head selected).2)

end Plan

variable {written : RawSignature}

/-- Run the model constructions along the literal installed tape,
    following exactly the compiler's states and selected heads. -/
def runTape (tape : Tape host site written finish) :
    (state : resolver.State site) → Plan resolver state written → tape.Fits resolver state →
      Model P → Model Q := by
  induction tape with
  | nil _ => exact fun _ _ _ => id
  | cons head _ runRest =>
    intro state plan selected prior
    cases plan with
    | next install later =>
      exact runRest (resolver.advance state head) (later head selected.1) selected.2
        (install head selected.1 prior)

/-- The returned model belongs to the final native prefix of the
    actual successful compilation, with its original roof marks. -/
def compiledModel {state : resolver.State site} {result : Result resolver site written}
    (accepted : compile resolver site state written = some result)
    (plan : Plan resolver state written) (prior : Model P) : Model result.finalPrefix :=
  runTape resolver result.tape state plan ((compile_exact resolver state result).mp accepted).1 prior

section Native

variable {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) conversion external applications identity

/-- A declarative derivation with checker coverage reaches the same final
    scope and the semantic plan supplies higher initiality of that prefix. -/
theorem compile_from_derivation (state : State host site) (ready : StateReady state)
    (derivation : SignatureDerives host scope written final) (geometry : CertifiedTape Driver state written)
    (plan : Plan Driver state written) (prior : Model P) :
    ∃ result : Result Driver site written,
      compile Driver site state written = some result ∧ result.finalScope = final ∧ Nonempty (Model result.finalPrefix) := by
  obtain ⟨result, accepted, sameScope⟩ := compile_complete conversion external applications identity state ready derivation geometry
  exact ⟨result, accepted, sameScope, ⟨compiledModel Driver accepted plan prior⟩⟩

end Native

end
end NatCubical.Glue.Sections.SignatureNativeSemanticRoofCompilation
