import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativeRawCodeFrontend
import CubicalSignatureNativeNamedCodeSlots
import CubicalSignatureNativePrefixDecodedDeclarationCertificates
import CubicalSignatureNativePrefixCodeLineCertificates
import CubicalSignatureNativePrefixCodeLineKanRealignment
import CubicalSignatureNativeRawApplicationFrontend
import CubicalSignatureNativeRestrictedCodeSlots
import CubicalSignatureNativeResolvedCodeIdentityInstallation

namespace NatCubical.Glue.Sections.SignatureNativeCodeSlotResolver

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeRawCodeFrontend (CodeSlots Read elaborateWithMotions)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeMixedRecipeCompiler (Queries Lowered)
open SignatureNativeMixedHeadInstallation (ancestor earlier bind_reads_earlier)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeRawTapeCompiler (Represented RepresentedLine ResolvedEndpoint Head Resolver)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- Fresh universe leaves and their checked substitutions require no
    externally supplied semantic certificate. Leaves interpreted by the
    host or a general external product keep their local requirements. -/
def intrinsic {source : RawTerm} (tree : CodeDerivation host site source) :
    (leaves : tree.LeafMotions) → Option (Requirements tree leaves) := by
  induction tree with
  | known _ => exact fun _ => none
  | fresh _ => exact fun _ => some PUnit.unit
  | retainUniverse _ older => exact older
  | shift _ _ _ _ older => exact older
  | positive _ _ older => exact older
  | decodedPositive _ _ older => exact older
  | externalProduct _ _ _ => exact fun _ => none

section Lowered

variable (restriction : Restriction P Q) (coordinates : restriction.Coordinates)

private def retainedRead {source : RawTerm} (checked : Read host site source) :
    Read host (SignatureNativeRetainedWrittenBoundaries.site restriction coordinates site) source :=
  let old := checked.tree.evaluate
  let earlier := endpoint restriction old.endpoint
  let atNext := SignatureNativeRetainedWrittenBoundaries.site restriction coordinates site
  let names : ∀ X, (earlier.family X).classify = (atNext.chart X).thenMap old.code.name :=
    fun _ => Russell.classify_decodeFibrant _
  let interpreted : Meaning host atNext source := ⟨old.code, old.checked, Action.ofEndpoint atNext earlier names⟩
  let exactly : interpreted.endpoint = earlier := Action.ofEndpoint_exact atNext earlier names
  Read.known interpreted (exactly.symm ▸ motions restriction (checked.tree.motions checked.leaves))

variable {written : RawType} {formed : SignatureLexicalTypeClosure.TypeForm scope.total}
  {recipe : SignatureKaposiKovacsDisplayedProductRecursion.Recipe host scope written formed}
  (head : Lowered recipe site) (slots : CodeSlots host site)

private def forgetHead : Substitution (SignatureNativeMixedHeadInstallation.bind head) (earlier head) where
  arity := Morphism.id (earlier head).input
  lexical := (ScopeWeakening.bind scope formed).map
  chart X := bind_reads_earlier head X

/-- A general installed head retains every previously represented code
    at its shifted address and reads it over the actual earlier models. -/
def underLowered : CodeSlots host (SignatureNativeMixedHeadInstallation.bind head) where
  variableAt
    | 0 => none
    | slot + 1 => (slots.variableAt slot).map fun read =>
      Read.retain slot (forgetHead head) (ScopeWeakening.bind scope formed) rfl
        (retainedRead (ancestor head.leaf)
          (SignatureNativePrefixRestrictions.ofTelescope_coordinates (head.leaf.prepend (.endAt _))) read)

end Lowered

section Resolved

variable {source : RawTerm} (installed : ResolvedEndpoint host site source) (slots : CodeSlots host site)

private def forgetResolved : Substitution installed.bound
    (SignatureNativeRetainedWrittenBoundaries.site installed.installation.restriction installed.installation.coordinates site) where
  arity := installed.argument
  lexical := (ScopeWeakening.bind scope installed.formed).map
  chart X := installed.lexical X

private def retainResolved {address : Nat} (read : Read host site (.variable address)) :
    Read host installed.bound (.variable (address + 1)) :=
  Read.retain address (forgetResolved installed) (ScopeWeakening.bind scope installed.formed) rfl
    (retainedRead installed.installation.restriction installed.installation.coordinates read)

/-- The newly resolved member occupies its original lexical position.
    The earlier code slots are replayed using the actual installed chart. -/
def underResolvedEndpoint : CodeSlots host installed.bound where
  variableAt
    | 0 => none
    | slot + 1 => (slots.variableAt slot).map (retainResolved installed)

private theorem decodedFormation {formed : SignatureLexicalTypeClosure.TypeForm scope.total}
    (derives : RawType.Derives host scope (.decode source) formed) : ∃ code, formed = .decoded code := by
  cases derives
  exact ⟨_, rfl⟩

theorem underResolvedEndpoint_complete (complete : slots.Complete) : (underResolvedEndpoint installed slots).Complete := by
  intro address code accepted
  cases address with
  | zero =>
    obtain ⟨decoded, exactForm⟩ := decodedFormation installed.checked
    have rejected : (RawTerm.code host (scope.bind installed.formed) (.variable 0)).isNone := by
      rw [exactForm]
      rfl
    rw [accepted] at rejected
    cases rejected
  | succ address =>
    obtain ⟨old, checked⟩ := CodeSlots.code_before (ScopeWeakening.bind scope installed.formed) accepted
    obtain ⟨read, found⟩ := complete checked
    exact ⟨retainResolved installed read, congrArg (Option.map (retainResolved installed)) found⟩

end Resolved

section ResolvedLine

open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (header restriction coordinates earlierSite bound bound_old)

variable {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

abbrev resolvedLineWeakening := ScopeWeakening.bind scope (header lower upper).type

/-- The original binder chart forgets only the newly bound line.
    The earlier code is still interpreted over the original ancestor. -/
def resolvedLineSubstitution : Substitution (bound lower upper) (earlierSite lower upper) where
  arity := Morphism.id _
  lexical := (resolvedLineWeakening lower upper).map
  chart := bound_old lower upper

abbrev resolvedLineRetained {slot : Nat} (read : Read host site (.variable slot)) :=
  SignatureNativeRestrictedCodeSlots.retained (restriction lower upper) (coordinates lower upper)
    (resolvedLineSubstitution lower upper) (resolvedLineWeakening lower upper) rfl rfl read

/-- The fresh code path is a proof, and every previous code occupies
    its shifted lexical address with the original stored motion. -/
def underResolvedLine (slots : CodeSlots host site) : CodeSlots host (bound lower upper) :=
  SignatureNativeRestrictedCodeSlots.append (restriction lower upper) (coordinates lower upper)
    (resolvedLineSubstitution lower upper) (resolvedLineWeakening lower upper) rfl rfl slots

theorem underResolvedLine_retained (slots : CodeSlots host site) {slot : Nat} {read : Read host site (.variable slot)}
    (present : slots.variableAt slot = some read) :
    (underResolvedLine lower upper slots).variableAt (slot+1) = some (resolvedLineRetained lower upper read) :=
  SignatureNativeRestrictedCodeSlots.retained_at _ _ _ _ rfl rfl slots present

theorem underResolvedLine_complete (slots : CodeSlots host site) (complete : slots.Complete) :
    (underResolvedLine lower upper slots).Complete := by
  intro slot code accepted
  cases slot with
  | zero => cases accepted
  | succ slot =>
    obtain ⟨_, prior⟩ := CodeSlots.code_before (resolvedLineWeakening lower upper) accepted
    obtain ⟨value, present⟩ := complete prior
    exact ⟨resolvedLineRetained lower upper value, underResolvedLine_retained lower upper slots present⟩

end ResolvedLine

/-- The remaining semantic choices are indexed by the actual code read
    produced by the syntax front end. -/
structure Choices (B : Context.{u}) (host : Host.{u}) where
  read : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, CodeSlots host site →
    (source : RawTerm) → Option (Read host site source) := fun {_ _ _} => elaborateWithMotions
  binders : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, CodeSlots host site → Queries host P
  requirements : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (checked : Read host site source), Option (Requirements checked.tree checked.leaves)
  boundary : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (checked : Read host site source), Option (Boundary checked.tree.evaluate (checked.tree.motions checked.leaves))
  line : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
    (lower : Read host site first) (upper : Read host site last),
    Option (Endpoints P (lineEnds lower.tree.evaluate upper.tree.evaluate))
  resolvedEndpoint : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, CodeSlots host site →
    (source : RawTerm) → Option (ResolvedEndpoint host site source) := fun _ _ => none

def representRead (choices : Choices B host) {source : RawTerm}
    (read : Read host site source) : Option (Represented host site source) :=
  match choices.requirements read, choices.boundary read with
  | some requirements, some boundary =>
    some ⟨read.tree, read.leaves, boundary,
      SignatureNativePrefixDecodedDeclarationCertificates.declaration read.tree read.leaves requirements boundary⟩
  | _, _ => none

/-- Run the raw code reader at each reached site. Only the remaining
    leaf certificate and typed boundary are requested for a decoded head. -/
def represented (choices : Choices B host) (slots : CodeSlots host site) (code : RawTerm) : Option (Represented host site code) :=
  (choices.read slots code).bind (representRead choices)

open SignatureNativePrefixCodeLineCertificates (PathRequirements matching arity)

/-- Gather exact path requirements for a fresh universe read and its
    checked substitutions. The remaining opaque leaves can be handled
    by a caller's local path choices. -/
def intrinsicPaths {source : RawTerm} (tree : CodeDerivation host site source) : Option (PLift (PathRequirements tree)) := by
  induction tree with
  | known _ => exact none
  | fresh _ => exact some ⟨True.intro⟩
  | retainUniverse _ older => exact older
  | shift _ _ _ _ older => exact older
  | positive _ _ older => exact older
  | decodedPositive _ _ older => exact older
  | externalProduct _ _ _ => exact none

/-- When both actual code reads have intrinsic certificates, there is
    no additional signed Kan query to compile a code line. -/
def intrinsicLine {first last : RawTerm} (low : Read host site first) (high : Read host site last) :
    Option (Endpoints P (lineEnds low.tree.evaluate high.tree.evaluate)) :=
  match intrinsic low.tree low.leaves, intrinsic high.tree high.leaves, intrinsicPaths low.tree, intrinsicPaths high.tree with
  | some first, some last, some lowPaths, some highPaths =>
    some (SignatureNativePrefixCodeLineKanRealignment.checkedLine low.tree high.tree low.leaves high.leaves
      first last lowPaths.down highPaths.down)
  | _, _, _, _ => none

/-- Build the exact code-line conditions from the two actual source
    endpoints and their chosen signed Kan operations. -/
def certifiedLine {first last : RawTerm} (low : Read host site first) (high : Read host site last)
    (lowInputs : Requirements low.tree low.leaves) (highInputs : Requirements high.tree high.leaves)
    (lowPaths : PathRequirements low.tree) (highPaths : PathRequirements high.tree)
    (kan : SignatureNativePrefixCodeLineMatchingGlue.Repairs P (lineEnds low.tree.evaluate high.tree.evaluate)
      (arity (site := site)) (matching low.tree high.tree low.leaves high.leaves lowInputs highInputs)) :
    Endpoints P (lineEnds low.tree.evaluate high.tree.evaluate) :=
  SignatureNativePrefixCodeLineCertificates.compile low.tree high.tree low.leaves high.leaves
    lowInputs highInputs lowPaths highPaths kan

def codeLine (choices : Choices B host) (slots : CodeSlots host site) (first last : RawTerm) :
    Option (RepresentedLine host site first last) := do
  let lower ← choices.read slots first
  let upper ← choices.read slots last
  match choices.line lower upper with
  | some supported => some ⟨lower.tree, upper.tree, supported⟩
  | none => none

/-- Use the same slot table for application bodies at their actual
    opened sites, preserving ordinary variable and product reads. -/
def Choices.withApplications (choices : Choices B host)
    (bodies : ∀ P : Prefix B, SignatureNativeRawApplicationFrontend.Bodies host P) (depth : Nat) : Choices B host :=
  { choices with read := fun {P _ _} => SignatureNativeRawApplicationFrontend.readCode (bodies P) depth }

/-- The raw tape driver now computes the successor slot table along
    with the actual model category and next lexical scope. -/
def resolver (choices : Choices B host) : Resolver B host where
  State := CodeSlots host
  queries := choices.binders
  represented := represented choices
  codeLine := codeLine choices
  advance slots head :=
    match head with
    | .universe => slots.underUniverse
    | .lowered installed => underLowered installed.result slots
    | .represented installed => slots.guardedAppend installed.declaration
    | .resolvedEndpoint installed => underResolvedEndpoint installed slots
    | .codeLine installed => slots.codeLineAppend installed.conditions
    | .namedCodeLine installed => SignatureNativeNamedCodeSlotRetention.append installed slots
    | .resolvedCodeLine lower upper => underResolvedLine lower upper slots
  resolvedEndpoint := choices.resolvedEndpoint

end
end NatCubical.Glue.Sections.SignatureNativeCodeSlotResolver
