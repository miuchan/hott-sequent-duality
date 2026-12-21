import CubicalSignatureNativeCertifiedLocalizedCompilation
import CubicalSignatureNativeGuardedFieldAdjunction
import CubicalSignatureNativeFullGuardAdjunction

namespace NatCubical.Glue.Sections.SignatureNativeFreeFragmentCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawType RawSignature Scope SignatureDerives)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeMixedRecipeCompiler (Checked Opening Leaf)
open SignatureNativeRawTapeCompiler (Head Tape Resolver Result readHead compile compile_exact)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady CertifiedTape compile_complete)
open SignatureNativeCertifiedLocalizedCompilation (FreePlan)
open SignatureNativeRawRoofInitiality (Step Model sortStep Admits ofCompilation)
open SignatureNativeGuardedFieldAdjunction
  (Sections FullGuard Fibres ThinOffGuard thin_ofFullGuard thin_ofSingleton)
open SignatureNativeKanLeftLifting (Lifts)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}

/-- The written terminal declaration is a universe, with any finite
    mixture of checked external and positive products before it. -/
def UniverseTerminal (written : RawType) : Prop :=
  Opening.skipBinders (Opening.binderCount written) written = .typeUniverse

theorem universe_terminal : UniverseTerminal .typeUniverse := rfl

theorem external_universe_terminal {domain : Nat} {body : RawType} (ended : UniverseTerminal body) :
    UniverseTerminal (.externalProduct domain body) := ended

theorem positive_universe_terminal {domain : SignatureKaposiKovacsSyntax.RawTerm} {body : RawType}
    (ended : UniverseTerminal body) : UniverseTerminal (.positiveProduct domain body) := ended

private def leafUniverseStep {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (leaf : Leaf host P recipe site)
    (ended : written = .typeUniverse) : Step P leaf.next := by
  subst written
  cases leaf
  exact sortStep _

private def productUniverseStep {written : RawType} (checked : Checked (host := host) site written)
    (ended : UniverseTerminal written) :
    Step P checked.result.next := by
  have terminal : checked.result.terminal = .typeUniverse := by
    rw [← checked.result.terminal_syntax, checked.result.opened_all]
    exact ended
  exact leafUniverseStep checked.result.leaf terminal

/-- Universe-valued mixed products use the original arity and the
    original final model category returned by the checking run. -/
def universeHeadStep {written : RawType} (head : Head host site written) (ended : UniverseTerminal written) :
    Step P head.next := by
  cases head with
  | «universe» => exact sortStep site.input
  | lowered checked => exact productUniverseStep checked ended
  | represented _ => cases ended
  | resolvedEndpoint _ => cases ended
  | codeLine _ => cases ended
  | namedCodeLine _ => cases ended
  | resolvedCodeLine _ _ => cases ended

section Fields

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}

/-- Geometric conditions on the actual selected field. On a partial
    guard, left lifting gives a section and thinness is required only
    at the original unguarded arguments. -/
inductive FieldCoverage (rule : Rule entry motion) : Prop where
  | covered : FullGuard rule → FieldCoverage rule
  | singleton : Nonempty (Fibres rule) → FieldCoverage rule
  | leftLift : (∀ X, Lifts (rule.includeGuard.map X)) → ThinOffGuard rule → FieldCoverage rule

private theorem FieldCoverage.sections {rule : Rule entry motion} (evidence : FieldCoverage rule) :
    Nonempty { _sections : Sections rule // ThinOffGuard rule } := by
  cases evidence with
  | covered full => exact ⟨⟨Sections.ofFullGuard rule full, thin_ofFullGuard rule full⟩⟩
  | singleton fibres =>
    obtain ⟨fibres⟩ := fibres
    exact ⟨⟨Sections.ofSingleton rule fibres, thin_ofSingleton rule fibres⟩⟩
  | leftLift lifts thin => exact ⟨⟨Sections.ofLifts rule lifts, thin⟩⟩

end Fields

/-- The terminal rule reached after all actual product binders is a
    universe or a carrier-valued declaration whose guard is full. -/
def LoweredCoverage {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} : Leaf host P recipe site → Prop
  | .universe _ => True
  | .decoded _ values => SignatureNativeFullGuardAdjunction.Full values.guard.rule
  | .identity _ _ => False
  | .namedIdentity _ _ => False

def loweredStep {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (leaf : Leaf host P recipe site)
    (covered : LoweredCoverage leaf) : Step P leaf.next := by
  cases leaf with
  | «universe» site => exact sortStep site.input
  | decoded _ values =>
    exact SignatureNativeFullGuardAdjunction.step values.guard.rule covered values.guard.evaluation
  | identity _ _ => exact covered.elim
  | namedIdentity _ _ => exact covered.elim

/-- The native compiler may select either a represented declaration or
    a resolved endpoint. Both use the original guarded field rules. -/
inductive HeadCoverage : {written : RawType} → Head host site written → Prop where
  | universe {written : RawType} {head : Head host site written} : UniverseTerminal written → HeadCoverage head
  | lowered {written : RawType} {head : Checked (host := host) site written} :
      LoweredCoverage head.result.leaf → HeadCoverage (.lowered head)
  | represented {term : SignatureKaposiKovacsSyntax.RawTerm}
      {head : SignatureNativeRawTapeCompiler.Represented host site term} :
      FieldCoverage head.boundary.rule → HeadCoverage (.represented head)
  | resolved {term : SignatureKaposiKovacsSyntax.RawTerm}
      {head : SignatureNativeRawTapeCompiler.ResolvedEndpoint host site term} :
      FieldCoverage head.rule → HeadCoverage (.resolvedEndpoint head)
  | markedAdjunction {written : RawType} {head : Head host site written} :
      Nonempty (Step P head.next) → HeadCoverage head

theorem HeadCoverage.step {written : RawType} {head : Head host site written}
    (covered : HeadCoverage head) : Nonempty (Step P head.next) := by
  cases covered with
  | «universe» ends => exact ⟨universeHeadStep _ ends⟩
  | lowered covers => exact ⟨loweredStep _ covers⟩
  | represented geometry =>
    obtain ⟨sections, thin⟩ := geometry.sections
    exact ⟨SignatureNativeGuardedFieldAdjunction.step _ sections thin _ _ _ _⟩
  | resolved geometry =>
    obtain ⟨sections, thin⟩ := geometry.sections
    exact ⟨SignatureNativeGuardedFieldAdjunction.step _ sections thin _ _ _ _⟩
  | markedAdjunction found => exact found

variable (resolver : Resolver B host)

/-- Apply the geometric conditions only to the heads that the original
    resolver actually selects, with the original advanced state. -/
def Coverage : {P : Prefix B} → {scope : Scope.{u}} → {site : Site P.paths scope} →
    (state : resolver.State site) → RawSignature → Prop
  | _, _, _, _, [] => True
  | _, _, _, state, written :: rest =>
    ∀ head, readHead resolver state written = some head →
      HeadCoverage head ∧ Coverage (resolver.advance state head) rest

theorem coverage_universe_tape : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    (state : resolver.State site) (written : RawSignature),
    (∀ source ∈ written, UniverseTerminal source) → Coverage resolver state written
  | _, _, _, _, [], _ => True.intro
  | _, _, _, state, source :: rest, ended => by
    intro head _
    exact ⟨.universe (ended source (List.mem_cons_self ..)),
      coverage_universe_tape (resolver.advance state head) rest (fun other present =>
        ended other (List.mem_cons_of_mem _ present))⟩

def freePlan : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    (state : resolver.State site) (written : RawSignature), Coverage resolver state written → FreePlan resolver state written
  | _, _, _, state, [], _ => .finish state
  | _, _, _, state, _source :: rest, covered =>
    .free (fun head selected => (Classical.choice ((covered head selected).1.step)).toFreeStep)
      (fun head selected => freePlan (resolver.advance state head) rest (covered head selected).2)

variable {Q : Prefix B} {final : Scope.{u}} {finish : Site Q.paths final} {written : RawSignature}

def roofAdmits (tape : Tape host site written finish) :
    (state : resolver.State site) → Coverage resolver state written → tape.Fits resolver state → Admits host tape := by
  induction tape with
  | nil site => exact fun _ _ _ => .nil site
  | cons head tail recurse =>
    intro state covered follows
    let picked := covered head follows.1
    exact .free (Classical.choice picked.1.step) (recurse (resolver.advance state head) picked.2 follows.2)

/-- A successful run with the stated geometric tests has a chosen
    model with contractions of the actual full roof nerves. -/
def compiled_model {state : resolver.State site} {result : Result resolver site written}
    (accepted : compile resolver site state written = some result)
    (covered : Coverage resolver state written) (prior : Model P) : Model result.finalPrefix :=
  ofCompilation resolver result
    (roofAdmits resolver result.tape state covered ((compile_exact resolver state result).mp accepted).1) prior

section Native

variable {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) conversion external applications identity

/-- The original native checker and compiler reach the supplied
    declarative scope, and the exact final marked model category has
    an object with a contracted outgoing roof nerve at every target. -/
theorem compile_covered (state : State host site) (ready : StateReady state)
    (derivation : SignatureDerives host scope written final)
    (geometry : CertifiedTape Driver state written)
    (covered : Coverage Driver state written) (prior : Model P) :
    ∃ result : Result Driver site written,
      compile Driver site state written = some result ∧ result.finalScope = final ∧ Nonempty (Model result.finalPrefix) := by
  obtain ⟨result, accepted, sameScope⟩ :=
    compile_complete conversion external applications identity state ready derivation geometry
  exact ⟨result, accepted, sameScope, ⟨compiled_model Driver accepted covered prior⟩⟩

end Native

end
end NatCubical.Glue.Sections.SignatureNativeFreeFragmentCompilation
