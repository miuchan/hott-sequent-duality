import CubicalSignatureNativeRawMemberSlotIdentityCompiler
import CubicalSignatureNativeMixedIndexSearch
import CubicalSignatureNativeScopedNamedProduct
import CubicalSignatureNativeRawAutomaticLocalizedPointQuery
import CubicalSignatureNativeRawInstalledLocalizedCodeJ
import CubicalSignatureNativeCodeJIdentityMotive
import CubicalSignatureNativeMotiveUniverseSpines
import CubicalSignatureNativeMotiveDecodedSpines
import CubicalSignatureNativeTapeContinuation
import CubicalSignatureNativeIndexedCodeLineRecipeSearch
import CubicalSignatureNativeSemanticCodeLineSearch
import CubicalSignatureNativeBatchedComputedIdentity
import CubicalSignatureNativeBatchedLocalizedOperand
import CubicalSignatureNativeLocalizedEndpointReconstruction
import CubicalSignatureNativeResolvedCodePathReader

namespace NatCubical.Glue.Sections.SignatureNativeAutomaticPointQueries

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Queries Index Positive Decoded Lowered Leaf Opening lower)
open SignatureNativeRawAutomaticDomains (indexCandidates external_index positive_index)
open SignatureNativeRawTapeCompiler (Head Result readHead compile compile_after_head compile_append)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawMemberSlotIdentityCompiler
  (State resolver initial readAtState codeIn nativeReader openTables native_external_product_replays guardCertificate guardCertificate_product
    derived_external_product_head readNamedLine_replays named_code_identity_head external_application_head native_external_application_replays
    scoped_external_product_head retained_code_head legacy_product_line_unavailable installed_positive_application_head
    readPositiveAt readMemberAtState readPositiveAt_replays readMemberAtState_refl reflectedRead atNativeCode certifiedApplications
    spinePacket spineOperands retainedCodeJ installed_spine_head retainedCodeJ_head readUnaryAt_nested
    decodedSpineRead readMemberAtState_decoded guardCertificateAt_recorded readNamedLine_certified
    readCodePathAtState readSpineCodeJAtState_replays readMemberAtState_spineCodeJ)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeFreshExternalUniverseTape (ExternalFunctions CertifiedExternalFunctions CertifiedRead)
open SignatureNativeFreshPositiveUniverseTape (Entry Functions)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureExternalProducts (Argument)
open SignatureNativeCodeSlotResolver (Choices intrinsic intrinsicLine)
open SignatureNativePrefixGuardedEndpointSource (Boundary)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

private def matchIndex (site : Site P.paths scope) (code : Term scope.total russellUniverse.{u})
    (candidate : Morphism site.input (indices P.paths)) : Option (Index site code) := by
  classical
  exact if named : ∀ X, (site.chart X).thenMap code.name = (candidate.map X).thenMap (classify (P.carrier.obj X)) then
    some ⟨candidate, named⟩
  else none

/-- Recover a semantic index directly from the native arity and the
    classifier of the code selected by the original lexical checker. -/
def findIndex (site : Site P.paths scope) (code : Term scope.total russellUniverse.{u}) : Option (Index site code) :=
  (indexCandidates site.generated).findSome? (matchIndex site code)

theorem findIndex_complete {code : Term scope.total russellUniverse.{u}}
    {candidate : Morphism site.input (indices P.paths)} (present : candidate ∈ indexCandidates site.generated)
    (named : ∀ X, (site.chart X).thenMap code.name = (candidate.map X).thenMap (classify (P.carrier.obj X))) :
    ∃ picked, findIndex site code = some picked := by
  have selected : matchIndex site code candidate = some ⟨candidate, named⟩ := by
    simp only [matchIndex, dite_eq_left named]
  exact Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr ⟨candidate, present, by simp [selected]⟩)

/-- Reuse the ordinary point declaration at the selected index. The
    empty guard imposes no face equations on the added point. -/
def point {written : RawTerm} (read : CodeRead host site written) : Decoded read :=
  { face := SignatureNativePrefixBoundarySystems.empty scope.base
    boundary := {
      map _ := ⟨fun q => (Extent.empty_elim q.property).elim, fun q _ => (Extent.empty_elim q.property).elim⟩
      natural _ := Map.equal_of_apply_eq fun q => (Extent.empty_elim q.property).elim
      preserves _ := Map.equal_of_apply_eq fun q => (Extent.empty_elim q.property).elim }
    over _ := Map.equal_of_apply_eq fun q => (Extent.empty_elim q.property).elim }

/-- Open the original positive code at its computed native fibre and
    install plain decoded leaves at the actual reached arities. -/
def queries (host : Host.{u}) (P : Prefix B) : Queries host P where
  positive := fun {_} site {written code} checked =>
    (findIndex site code).map fun picked => Positive.fibre (picked.read (written := written) checked)
  decoded := fun {_} site {written code} checked =>
    (findIndex site code).map fun picked => ⟨picked, point (picked.read (written := written) checked)⟩
  identity := fun {_} _ {_ _} _ => none

/-- Canonical choices for declarations without supplied face data.
    Intrinsic decoded and code-line reads still take their native route. -/
def choices (B : Context.{u}) (host : Host.{u}) : Choices B host where
  binders := fun {atPrefix _ _} _ => queries host atPrefix
  requirements read := intrinsic read.tree read.leaves
  boundary read := some (Boundary.unconstrained read.tree.evaluate (read.tree.motions read.leaves))
  line := intrinsicLine

private theorem legacy_product_requirements {token : Nat} {body last : RawTerm}
    (lower : Read host site (.infinitaryProduct token body)) (upper : Read host site last) :
    (choices B host).line lower upper = none := by
  rcases lower with ⟨derivation, leaves⟩
  cases derivation <;> rfl

section External

variable {domain : Fibrant.{u+1,u} scope.base} {token address : Nat}
  (selected : host.external.type scope.base token = some domain)
  (old : CodeRead host site (.variable address)) (present : old.index ∈ indexCandidates site.generated)

private theorem openedCode : ∃ code : Term (scope.underExternal domain).total russellUniverse.{u},
    RawTerm.code host (scope.underExternal domain) (.variable address) = some code ∧
    code.name = (domain.reindex scope.parameters).family.projection.thenMap old.code.name := by
  exact (ScopeWeakening.external scope domain).variable_code old.checked

private abbrev productSource := RawType.externalProduct token (.decode (.variable address))

include selected old present in
/-- An ordinary external binder followed by an earlier native code
    needs no new domain or terminal query. The compiler derives the
    exact opened index by using the binder's first projection. -/
theorem external_point_lowered :
    ∃ result : SignatureNativeMixedRecipeCompiler.Checked (host := host) site
        (productSource (token := token) (address := address)),
      SignatureNativeMixedRecipeCompiler.compile (queries host P) site (productSource (token := token) (address := address)) = some result := by
  obtain ⟨code, checked, named⟩ := openedCode (domain := domain) old
  let earlier := SignatureNativePrefixExternalBindings.oldInput site.parameter domain
  have agrees : ∀ X, ((site.externalBinder domain).chart X).thenMap code.name =
      ((earlier.thenMap old.index).map X).thenMap (classify (P.carrier.obj X)) := by
    intro X
    rw [named]
    exact (congrArg (fun map => map.thenMap old.code.name) (site.external_chart_old domain X)).trans
      (congrArg (earlier.map X).thenMap (old.agrees X))
  obtain ⟨found, picked⟩ := findIndex_complete (external_index domain present) agrees
  let tail : Recipe host (scope.underExternal domain) (.decode (.variable address)) (.decoded code) := .decoded checked
  let recipe := Recipe.external selected tail
  let leaf := Leaf.decoded (found.read checked) (point (found.read checked))
  let result := Lowered.underExternal selected tail (Lowered.finish leaf)
  refine ⟨⟨_, recipe, result⟩, SignatureNativeMixedRecipeCompiler.compile_replays (queries host P) recipe ?_⟩
  simp only [recipe, tail, lower, queries, picked, Option.map_some]
  rfl

end External

section Positive

variable {domain : RawTerm} {address : Nat} (arity : CodeRead host site domain)
  (arityPresent : arity.index ∈ indexCandidates site.generated)
  (old : CodeRead host site (.variable address)) (present : old.index ∈ indexCandidates site.generated)

private abbrev positiveSource := RawType.positiveProduct domain (.decode (.variable (address + 1)))

include arity arityPresent old present in
/-- A positive product can select its domain automatically, even if
    several structural indices have the same classifier. Every selected
    opening inherits the native index of the earlier output code. -/
theorem positive_point_lowered :
    ∃ result : SignatureNativeMixedRecipeCompiler.Checked (host := host) site
        (positiveSource (domain := domain) (address := address)),
      SignatureNativeMixedRecipeCompiler.compile (queries host P) site (positiveSource (domain := domain) (address := address)) =
        some result := by
  obtain ⟨chosen, chosenAt⟩ := findIndex_complete arityPresent arity.agrees
  let read := chosen.read arity.checked
  let opened := site.positiveBinder read.code read.index read.agrees
  obtain ⟨code, raw, named⟩ := (ScopeWeakening.decoded scope arity.code).variable_code old.checked
  have checked : RawTerm.code host (scope.decoded arity.code) (.variable (address + 1)) = some code := raw
  let earlier := site.selectedOld read.index
  have agrees : ∀ X, (opened.chart X).thenMap code.name =
      ((earlier.thenMap old.index).map X).thenMap (classify (P.carrier.obj X)) := by
    intro X
    rw [named]
    exact (congrArg (fun map => map.thenMap old.code.name) (site.positive_chart_old read.code read.index read.agrees X)).trans
      (congrArg (earlier.map X).thenMap (old.agrees X))
  obtain ⟨found, picked⟩ := findIndex_complete (positive_index read present) agrees
  let tail : Recipe host (scope.decoded arity.code) (.decode (.variable (address + 1))) (.decoded code) := .decoded checked
  let recipe := Recipe.positive arity.checked tail
  let leaf := Leaf.decoded (found.read checked) (point (found.read checked))
  let result := Lowered.underPositive arity.checked tail (Positive.fibre read) (Lowered.finish leaf)
  refine ⟨⟨_, recipe, result⟩, SignatureNativeMixedRecipeCompiler.compile_replays (queries host P) recipe ?_⟩
  have enters : (queries host P).positive site arity.checked = some (Positive.fibre read) := by
    simp only [queries, chosenAt]
    rfl
  have readLeaf : (queries host P).decoded opened checked = some ⟨found, point (found.read checked)⟩ := by
    change (findIndex opened code).map _ = _
    rw [picked]
    rfl
  have reaches : lower (queries host P) tail opened = some (Lowered.finish leaf) := by
    exact congrArg
      (fun (result : Option ((index : Index opened code) × Decoded (index.read checked))) =>
        result.map (fun picked => (Lowered.finish (Leaf.decoded (picked.1.read checked) picked.2) : Lowered tail opened)))
      readLeaf
  simp only [recipe, lower, enters, Option.bind_eq_bind]
  change (do let next ← lower (queries host P) tail opened; pure (next.underPositive arity.checked tail (.fibre read))) = _
  rw [reaches]
  rfl

end Positive

section Runtime

/-- Read an original J call whose proof variable refers to a retained localized code line. -/
def readResolvedCodeJAtState (state : State host site) (start motive method endpoint proof : RawTerm) :
    Option (SignatureNativeResolvedCodePathReader.Call host site start motive method endpoint proof) :=
  SignatureNativeResolvedCodePathReader.readCall state.codePathSpines start motive method endpoint proof

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

def localizedCodeJPoint (state : State host site) (source : RawTerm) :
    Option (SignatureNativeRawTapeCompiler.ResolvedEndpoint host site source) :=
  let read := readMemberAtState (choices B host) converts external applications state
  SignatureNativeRawInstalledLocalizedCodeJ.queryAll (choices B host) state.codes state.certificates
    state.codePathSpines read read
    (fun {_ _ _ _ _ _} found center openedCodes =>
      SignatureNativeCodeJIdentityMotive.readAtWithTables converts external applications found center openedCodes read
        (identity scope.base) (SignatureNativeMotiveUniverseSpines.openedFunctions center state.universeSpines)
        (SignatureNativeMotiveDecodedSpines.openedFunctions center state.decodedSpines))
    state.universeSpines (readAtState (choices B host) converts external applications state) state.decodedSpines source

def localizedPoint (state : State host site) (source : RawTerm) :
    Option (SignatureNativeRawTapeCompiler.ResolvedEndpoint host site source) :=
  (SignatureNativeRawAutomaticLocalizedPointQuery.query (choices B host) state.codes state.certificates state.members
    converts external applications (identity scope.base)
    (some (readMemberAtState (choices B host) converts external applications state)) source).orElse fun _ =>
      localizedCodeJPoint converts external applications identity state source

theorem localizedPoint_codeJ (state : State host site) (function start motive method endpoint proof : RawTerm) :
    let source := RawTerm.positiveApply function (.codeJ start motive method endpoint proof)
    localizedPoint converts external applications identity state source =
      localizedCodeJPoint converts external applications identity state source := rfl

/-- Resolve each endpoint independently. A retained computation or
    generated native index precedes the installed J descent and the
    search over strict native classifier maps. -/
def computedOperand (state : State host site) (source : RawTerm) :
    Option (SignatureNativeRawComputedJInstallation.Checked host site source) :=
  let retained := (readAtState (choices B host) converts external applications state source).bind fun read =>
    (SignatureNativeRawMemberSlotIdentityCompiler.guardCertificateAt (choices B host) converts external applications state read).map
      fun fibre => ⟨read, fibre⟩
  retained.orElse fun _ =>
    (SignatureNativeComputedEndpointIdentityReads.readOperand host site source).orElse fun _ =>
      (SignatureNativeBatchedComputedIdentity.readOperand (choices B host) converts external applications identity state source).orElse fun _ =>
        (SignatureNativeSemanticCodeLineSearch.readOperand host site source).orElse fun _ =>
          SignatureNativeLocalizedEndpointReconstruction.readAtState (choices B host) converts external applications identity state source

/-- Keep the finite-index packet when it already reads the pair.
    Otherwise combine two independently certified actual endpoint reads. -/
def computedNamedLine (state : State host site) (first last : RawTerm) :
    Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) :=
  (SignatureNativeComputedEndpointIdentityReads.readLine host site first last).orElse fun _ => do
    let lower ← computedOperand converts external applications identity state first
    let upper ← computedOperand converts external applications identity state last
    return SignatureNativeComputedEndpointIdentityReads.line lower upper

/-- Reuse a certified original operand when available. Otherwise keep
    the actual localized operand and all of its original resolution data. -/
def localizedOperand (state : State host site) (source : RawTerm) :
    Option (SignatureNativeLocalizedDecodedPoint.Checked host site source) :=
  ((computedOperand converts external applications identity state source).map fun found =>
    SignatureNativeLocalizedDecodedPoint.fromOriginal found.1 found.2).orElse fun _ =>
      SignatureNativeBatchedLocalizedOperand.readLocalizedOperand (choices B host) converts external applications identity state source

def localizedLine (state : State host site) (first last : RawTerm) :
    Option (SignatureNativeLocalizedDecodedPoint.Checked host site first ×
      SignatureNativeLocalizedDecodedPoint.Checked host site last) := do
  let lower ← localizedOperand converts external applications identity state first
  let upper ← localizedOperand converts external applications identity state last
  return (lower, upper)

/-- Run the ordinary mixed tape compiler with structural point choices
    and the actual retained-member and code-line state. -/
abbrev native : SignatureNativeRawTapeCompiler.Resolver B host :=
  let ordinary := resolver (choices B host) converts external applications identity
  { ordinary with
    resolvedEndpoint := fun {_ _ reached} state source =>
      (ordinary.resolvedEndpoint state source).orElse fun _ =>
        match SignatureNativeMixedRecipeCompiler.compile (ordinary.queries state) reached (.decode source) with
        | some _ => none
        | none => localizedPoint converts external applications identity state source
    namedLine := fun {_ _ _} state first last =>
      (ordinary.namedLine state first last).orElse fun _ =>
        computedNamedLine converts external applications identity state first last
    resolvedLine := fun {_ _ _} state first last =>
      localizedLine converts external applications identity state first last
    productFallback := fun {atPrefix _ reached} state source =>
      (SignatureNativeMixedIndexSearch.compile (queries host atPrefix) reached source).orElse fun _ =>
        (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state source).orElse fun _ =>
          (SignatureNativeIndexedCodeLineRecipeSearch.compile (queries host atPrefix) reached source).orElse fun _ =>
            (SignatureNativeScopedNamedProduct.compileWith (choices B host) converts external applications
              (computedNamedLine converts external applications identity) state source).orElse fun _ =>
                SignatureNativeSemanticCodeLineSearch.compile (host := host) reached source }

local notation "Native" => native converts external applications identity
local notation "Ordinary" => resolver (choices B host) converts external applications identity

private theorem native_keeps_decode (state : State host site) {source : RawTerm}
    {head : Head host site (.decode source)} (found : readHead Ordinary state (.decode source) = some head) :
    readHead Native state (.decode source) = some head := by
  cases represented : (Ordinary).represented state source with
  | some _ => simpa [native, readHead, represented] using found
  | none =>
    cases resolved : (Ordinary).resolvedEndpoint state source with
    | some _ => simpa [native, readHead, represented, resolved] using found
    | none =>
      cases lowered : SignatureNativeMixedRecipeCompiler.compile ((Ordinary).queries state) site (.decode source) with
      | none => simp [readHead, represented, resolved, lowered] at found
      | some _ => simpa [native, readHead, represented, resolved, lowered] using found

/-- When ordinary routes cannot install the decoded point, the native
    compiler can use the certified localized result over the whole resolution. -/
theorem localizedPoint_installed (state : State host site) {source : RawTerm}
    (represented : (Ordinary).represented state source = none)
    (resolved : (Ordinary).resolvedEndpoint state source = none)
    (lowered : SignatureNativeMixedRecipeCompiler.compile ((Ordinary).queries state) site (.decode source) = none)
    {point : SignatureNativeRawTapeCompiler.ResolvedEndpoint host site source}
    (found : localizedPoint converts external applications identity state source = some point) :
    readHead Native state (.decode source) = some (.resolvedEndpoint point) := by
  simp [readHead, represented, resolved, lowered, found]

theorem compile_localized_point_after_prefix (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached) {source : RawTerm}
    (represented : (Ordinary).represented reached.state source = none)
    (resolved : (Ordinary).resolvedEndpoint reached.state source = none)
    (lowered : SignatureNativeMixedRecipeCompiler.compile ((Ordinary).queries reached.state) reached.finalSite (.decode source) = none)
    {point : SignatureNativeRawTapeCompiler.ResolvedEndpoint host reached.finalSite source}
    (found : localizedPoint converts external applications identity reached.state source = some point) :
    (compile Native site state (written ++ [.decode source, .typeUniverse])).isSome := by
  have atHead := localizedPoint_installed converts external applications identity reached.state represented resolved lowered found
  have after : (compile Native reached.finalSite reached.state [.decode source, .typeUniverse]).isSome := by
    rw [compile_after_head Native reached.state atHead [_]]
    rfl
  obtain ⟨_, continued⟩ := Option.isSome_iff_exists.mp after
  rw [compile_append Native state before continued]
  rfl

/-- A certified localized point guarantees a successful compiler route.
    An earlier strict route can still take priority. -/
theorem readHead_localized_point_available (state : State host site) {source : RawTerm}
    {point : SignatureNativeRawTapeCompiler.ResolvedEndpoint host site source}
    (found : localizedPoint converts external applications identity state source = some point) :
    (readHead Native state (.decode source)).isSome := by
  cases represented : (Ordinary).represented state source with
  | some _ => simp [readHead, represented]
  | none =>
    cases resolved : (Ordinary).resolvedEndpoint state source with
    | some _ => simp [readHead, represented, resolved]
    | none =>
      cases lowered : SignatureNativeMixedRecipeCompiler.compile ((Ordinary).queries state) site (.decode source) with
      | some _ => simp [readHead, represented, resolved, lowered]
      | none =>
        rw [localizedPoint_installed converts external applications identity state represented resolved lowered found]
        rfl

/-- A localized constructor is followed by any written suffix at the
    actual installed head, with the exact final tape and state. -/
theorem compile_localized_suffix (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {source : RawTerm} {point : SignatureNativeRawTapeCompiler.ResolvedEndpoint host reached.finalSite source}
    (found : localizedPoint converts external applications identity reached.state source = some point)
    (suffix : RawSignature) :
    ∃ head : Head host reached.finalSite (.decode source),
      readHead Native reached.state (.decode source) = some head ∧
        compile Native site state (written ++ (.decode source :: suffix)) =
          (compile Native head.bound ((Native).advance reached.state head) suffix).map fun tail =>
            ⟨tail.finalPrefix, tail.finalScope, tail.finalSite,
              reached.tape.append (.cons head tail.tape), tail.state⟩ := by
  obtain ⟨head, available⟩ := Option.isSome_iff_exists.mp
    (readHead_localized_point_available converts external applications identity reached.state found)
  refine ⟨head, available, ?_⟩
  rw [SignatureNativeTapeContinuation.compile_suffix Native state before,
    compile_after_head Native reached.state available, Option.map_map]
  rfl

/-- Continue an accepted tape when the selected code eliminator and its
    positive application admit the certified filler resolution. -/
theorem compile_localized_codeJ_point (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function start motive method endpoint proof : RawTerm}
    {source : RawTerm} (isCall : source = .positiveApply function (.codeJ start motive method endpoint proof))
    {point : SignatureNativeRawTapeCompiler.ResolvedEndpoint host reached.finalSite source}
    (found : localizedCodeJPoint converts external applications identity reached.state source = some point) :
    (compile Native site state (written ++ [.decode source, .typeUniverse])).isSome := by
  have query : localizedPoint converts external applications identity reached.state source = some point := by
    subst source
    exact (localizedPoint_codeJ converts external applications identity reached.state function start motive method endpoint proof).trans found
  obtain ⟨_, _, resumed⟩ :=
    compile_localized_suffix converts external applications identity state before query [.typeUniverse]
  rw [resumed]
  rfl

private theorem productFallback_accepts (state : State host site) {written : RawType}
    (outer : 0 < Opening.binderCount written) (ready : ((Native).productFallback state written).isSome) :
    (readHead Native state written).isSome := by
  have attaches (ordinary : Option (SignatureNativeMixedRecipeCompiler.Checked (host := host) site written)) :
      ((ordinary.map Head.lowered).orElse fun _ => ((Native).productFallback state written).map Head.lowered).isSome := by
    cases ordinary with
    | none => simpa only [Option.map_none, Option.orElse_none, Option.isSome_map] using ready
    | some _ => rfl
  cases written with
  | typeUniverse | decode | codeIdentity => cases outer
  | positiveProduct | externalProduct => exact attaches _

/-- The original scoped branch retains its exact choice before any
    later computed search is considered. -/
theorem keeps_scoped_product (state : State host site) {written : RawType}
    (outer : 0 < Opening.binderCount written)
    (direct : SignatureNativeMixedRecipeCompiler.compile (queries host P) site written = none)
    (mixed : SignatureNativeMixedIndexSearch.compile (queries host P) site written = none)
    {read : SignatureNativeMixedRecipeCompiler.Checked (host := host) site written}
    (scopedExact : SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written = some read) :
    readHead Native state written = some (.lowered read) := by
  have fallback : (Native).productFallback state written = some read := by
    change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ =>
      (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written).orElse fun _ => _) = _
    rw [mixed, Option.orElse_none, scopedExact]
    rfl
  have selected :
      ((SignatureNativeMixedRecipeCompiler.compile (queries host P) site written).map Head.lowered).orElse
        (fun _ => ((Native).productFallback state written).map Head.lowered) = some (.lowered read) := by
    rw [direct, fallback]
    rfl
  cases written with
  | typeUniverse | decode | codeIdentity => cases outer
  | positiveProduct | externalProduct => exact selected

private theorem fallback_available {A : Type _} (preferred : Option A) {rest : Unit → Option A}
    (ready : (rest ()).isSome) : (preferred.orElse rest).isSome := by
  cases preferred with
  | none => exact ready
  | some _ => rfl

/-- The actual batched-J read suffices for an operand of the default
    named line, including a line with an endpoint from another reader. -/
theorem computedOperand_batched (state : State host site) {source : RawTerm}
    (ready : (SignatureNativeBatchedComputedIdentity.readOperand (choices B host) converts external applications identity
      state source).isSome) : (computedOperand converts external applications identity state source).isSome := by
  unfold computedOperand
  apply fallback_available
  apply fallback_available
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ready
  rw [found]
  rfl

theorem computedOperand_carrier (state : State host site) {source : RawTerm}
    (read : CodeRead host site source) : (computedOperand converts external applications identity state source).isSome := by
  unfold computedOperand
  apply fallback_available
  apply fallback_available
  apply fallback_available
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ((SignatureNativeSemanticCodeLineSearch.infer_iff source).mpr ⟨read⟩)
  simp only [SignatureNativeSemanticCodeLineSearch.readOperand, found, Option.map_some, Option.orElse_some, Option.isSome_some]

theorem computedNamedLine_available (state : State host site) {first last : RawTerm}
    (lower : (computedOperand converts external applications identity state first).isSome)
    (upper : (computedOperand converts external applications identity state last).isSome) :
    (computedNamedLine converts external applications identity state first last).isSome := by
  unfold computedNamedLine
  apply fallback_available
  obtain ⟨_, foundLower⟩ := Option.isSome_iff_exists.mp lower
  obtain ⟨_, foundUpper⟩ := Option.isSome_iff_exists.mp upper
  simp only [foundLower, foundUpper, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- The generated-arity fallback selects the actual named line when
    neither of the original readers has already selected a head. -/
theorem indexed_code_identity_head (state : State host site) {first last : RawTerm}
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    {found : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (indexed : SignatureNativeComputedEndpointIdentityReads.readLine host site first last = some found) :
    readHead Native state (.codeIdentity first last) = some (.namedCodeLine found) := by
  simp only [readHead, ordinary, named, computedNamedLine, indexed, Option.orElse_none, Option.orElse_some]

theorem computed_code_identity_head (state : State host site) {first last : RawTerm}
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    {found : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (computed : computedNamedLine converts external applications identity state first last = some found) :
    readHead Native state (.codeIdentity first last) = some (.namedCodeLine found) := by
  simp only [readHead, ordinary, named, computed, Option.orElse_none]

/-- If a strict original line has not been read, the selected
    localized operands install an identity over their common resolution. -/
theorem resolved_code_identity_head (state : State host site) {first last : RawTerm}
    (ordinary : (Ordinary).codeLine state first last = none)
    (named : (Ordinary).namedLine state first last = none)
    (computed : computedNamedLine converts external applications identity state first last = none)
    {lower : SignatureNativeLocalizedDecodedPoint.Checked host site first}
    {upper : SignatureNativeLocalizedDecodedPoint.Checked host site last}
    (resolved : localizedLine converts external applications identity state first last = some (lower, upper)) :
    readHead Native state (.codeIdentity first last) = some (.resolvedCodeLine lower upper) := by
  simp only [readHead, ordinary, named, computed, resolved, Option.orElse_none]

theorem computed_line_head_exists (state : State host site) {first last : RawTerm}
    (ready : (computedNamedLine converts external applications identity state first last).isSome) :
    (readHead Native state (.codeIdentity first last)).isSome := by
  obtain ⟨read, recorded⟩ := Option.isSome_iff_exists.mp ready
  cases ordinary : (Ordinary).codeLine state first last with
  | some _ => simp only [readHead, ordinary, Option.isSome_some]
  | none =>
    cases named : (Ordinary).namedLine state first last with
    | some _ => simp only [readHead, ordinary, named, Option.orElse_some, Option.isSome_some]
    | none => rw [computed_code_identity_head converts external applications identity state ordinary named recorded]; rfl

private theorem indexed_line_head_exists (state : State host site) {first last : RawTerm}
    (indexed : (SignatureNativeComputedEndpointIdentityReads.readLine host site first last).isSome) :
    (readHead Native state (.codeIdentity first last)).isSome := by
  obtain ⟨read, replay⟩ := Option.isSome_iff_exists.mp indexed
  cases ordinary : (Ordinary).codeLine state first last with
  | some value => simp only [readHead, ordinary, Option.isSome_some]
  | none =>
    cases named : (Ordinary).namedLine state first last with
    | some _ => simp only [readHead, ordinary, named, Option.orElse_some, Option.isSome_some]
    | none => rw [indexed_code_identity_head converts external applications identity state ordinary named replay]; rfl

private theorem ordinary_identity_lower_empty (state : State host site) (first last : RawTerm) :
    SignatureNativeMixedRecipeCompiler.compile ((Ordinary).queries state) site (.codeIdentity first last) = none := by
  unfold SignatureNativeMixedRecipeCompiler.compile
  split
  · rfl
  · rename_i checked found
    have derivation := (RawType.elaborate_iff (host := host)).mp found
    cases derivation with
    | codeIdentity before after =>
      rw [Recipe.ofDerives_replay (.identity before after)]
      rfl

/-- Successful original code-line choices retain their exact head,
    even when the new index search could also classify both endpoints. -/
theorem keeps_code_identity (state : State host site) {first last : RawTerm}
    {head : Head host site (.codeIdentity first last)}
    (accepted : readHead Ordinary state (.codeIdentity first last) = some head) :
    readHead Native state (.codeIdentity first last) = some head := by
  cases ordinary : (Ordinary).codeLine state first last with
  | some value => simpa only [readHead, ordinary] using accepted
  | none =>
    cases named : (Ordinary).namedLine state first last with
    | some _ => simpa only [readHead, ordinary, named, Option.orElse_some] using accepted
    | none =>
      simp only [readHead, ordinary, named, ordinary_identity_lower_empty converts external applications identity
        state first last, Option.map_none] at accepted
      cases accepted

private theorem indexed_line_product_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (outer : 0 < Opening.binderCount written)
    (covered : SignatureNativeIndexedCodeLineRecipeSearch.Coverage (queries host P) recipe site) :
    (readHead Native state written).isSome := by
  obtain ⟨answer, found⟩ := Option.isSome_iff_exists.mp
    (SignatureNativeIndexedCodeLineRecipeSearch.compile_complete (queries host P) covered)
  apply productFallback_accepts converts external applications identity state outer
  change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ =>
    (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written).orElse fun _ =>
      (SignatureNativeIndexedCodeLineRecipeSearch.compile (queries host P) site written).orElse fun _ =>
        (SignatureNativeScopedNamedProduct.compileWith (choices B host) converts external applications
          (computedNamedLine converts external applications identity) state written).orElse fun _ =>
            SignatureNativeSemanticCodeLineSearch.compile (host := host) site written).isSome
  rw [found]
  cases SignatureNativeMixedIndexSearch.compile (queries host P) site written <;>
    cases SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written <;> rfl

/-- Matched original endpoint classifiers give a native code identity
    at the root or under any covered sequence of original binders. -/
theorem indexed_line_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed}
    (covered : SignatureNativeIndexedCodeLineRecipeSearch.Coverage (queries host P) recipe site) :
    (readHead Native state written).isSome := by
  cases recipe with
  | universeType _ | decoded _ => cases covered
  | identity first last =>
    cases covered with
    | identity header lower upper =>
      obtain ⟨_, readLower⟩ := Option.isSome_iff_exists.mp lower
      obtain ⟨_, readUpper⟩ := Option.isSome_iff_exists.mp upper
      exact indexed_line_head_exists converts external applications identity state (Option.isSome_of_eq_some
        (SignatureNativeComputedEndpointIdentityReads.readLine_replays readLower readUpper))
  | positive checked body | external checked body =>
    exact indexed_line_product_covered converts external applications identity state
      (by simp [Opening.binderCount]) covered

private theorem semantic_product_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (outer : 0 < Opening.binderCount written)
    (route : SignatureNativeSemanticCodeLineSearch.Route host P recipe site) :
    (readHead Native state written).isSome := by
  apply productFallback_accepts converts external applications identity state outer
  change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ =>
    (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written).orElse fun _ =>
      (SignatureNativeIndexedCodeLineRecipeSearch.compile (queries host P) site written).orElse fun _ =>
        (SignatureNativeScopedNamedProduct.compileWith (choices B host) converts external applications
          (computedNamedLine converts external applications identity) state written).orElse fun _ =>
            SignatureNativeSemanticCodeLineSearch.compile (host := host) site written).isSome
  apply fallback_available
  apply fallback_available
  apply fallback_available
  apply fallback_available
  exact (SignatureNativeSemanticCodeLineSearch.compile_iff (recipe := recipe)).mpr ⟨route⟩

/-- A strict native classifier suffices at each opened binder and
    endpoint, even when finite generated-index search misses it. -/
theorem semantic_line_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed}
    (route : SignatureNativeSemanticCodeLineSearch.Route host P recipe site) : (readHead Native state written).isSome := by
  cases recipe with
  | universeType _ | decoded _ => cases route
  | identity before after =>
    cases route with
    | line first last =>
      exact computed_line_head_exists converts external applications identity state
        (computedNamedLine_available converts external applications identity state
          (computedOperand_carrier converts external applications identity state first)
          (computedOperand_carrier converts external applications identity state last))
  | positive checked body | external checked body =>
    exact semantic_product_covered converts external applications identity state
      (by simp [Opening.binderCount]) route

/-- Replaying the selected computed endpoints after the actual reached
    binders suffices for the native product compiler. -/
theorem computed_product_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (outer : 0 < Opening.binderCount written)
    (selected : (SignatureNativeScopedNamedProduct.lowerWith (choices B host) converts external applications
      (computedNamedLine converts external applications identity) recipe state).isSome) :
    (readHead Native state written).isSome := by
  have found := SignatureNativeScopedNamedProduct.compileWith_available (choices B host) converts external applications
    (computedNamedLine converts external applications identity) state selected
  apply productFallback_accepts converts external applications identity state outer
  change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ =>
    (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written).orElse fun _ =>
      (SignatureNativeIndexedCodeLineRecipeSearch.compile (queries host P) site written).orElse fun _ =>
        (SignatureNativeScopedNamedProduct.compileWith (choices B host) converts external applications
          (computedNamedLine converts external applications identity) state written).orElse fun _ =>
            SignatureNativeSemanticCodeLineSearch.compile (host := host) site written).isSome
  apply fallback_available
  apply fallback_available
  apply fallback_available
  obtain ⟨_, accepted⟩ := Option.isSome_iff_exists.mp found
  rw [accepted]
  rfl

/-- A checked path through the actual mixed scopes is accepted by the
    native compiler, including the contextual named terminal leaf. -/
theorem contextual_mixed_product_covered (state : State host site) {written : RawType}
    {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (outer : 0 < Opening.binderCount written)
    (selected : (SignatureNativeScopedNamedProduct.lower (choices B host) converts external applications recipe state).isSome) :
    (readHead Native state written).isSome := by
  have named := SignatureNativeScopedNamedProduct.compile_available (choices B host) converts external applications state selected
  apply productFallback_accepts converts external applications identity state outer
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp named
  change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ =>
    (SignatureNativeScopedNamedProduct.compile (choices B host) converts external applications state written).orElse fun _ =>
      (SignatureNativeIndexedCodeLineRecipeSearch.compile (queries host P) site written).orElse fun _ =>
        (SignatureNativeScopedNamedProduct.compileWith (choices B host) converts external applications
          (computedNamedLine converts external applications identity) state written).orElse fun _ =>
            SignatureNativeSemanticCodeLineSearch.compile (host := host) site written).isSome
  rw [found]
  cases SignatureNativeMixedIndexSearch.compile (queries host P) site written <;> rfl

theorem positive_named_code_product (state : State host site) {domain first last : RawTerm}
    {code : Term scope.total russellUniverse.{u}} (typed : RawTerm.code host scope domain = some code)
    (chosen : Positive host site domain code)
    (present : chosen ∈ SignatureNativePositiveBinderDomains.candidates (choices B host) converts external applications state typed)
    {read : SignatureNativeRawNamedCodeIdentity.Checked host chosen.opened first last}
    (named : SignatureNativeRawMemberSlotIdentityCompiler.readNamedLine (choices B host) converts external applications
      (SignatureNativeScopedNamedProduct.underPositive converts external applications state chosen (identity scope.base)) first last = some read) :
    (readHead Native state (.positiveProduct domain (.codeIdentity first last))).isSome := by
  let recipe := Recipe.identity read.header.lowerRead read.header.upperRead
  let opened := SignatureNativeScopedNamedProduct.underPositive converts external applications state chosen (identity scope.base)
  have terminal := SignatureNativeScopedNamedProduct.lower_terminal_replays (choices B host) converts external applications opened named
  have available := SignatureNativeScopedNamedProduct.lower_positive_available (choices B host) converts external applications state
    typed recipe chosen present (identity scope.base) (Option.isSome_of_eq_some terminal)
  exact contextual_mixed_product_covered converts external applications identity state (by simp [Opening.binderCount]) available

theorem positive_named_from_retained (state : State host site) {domain : RawTerm}
    {code : Term scope.total russellUniverse.{u}} (typed : RawTerm.code host scope domain = some code)
    (chosen : Positive host site domain code)
    (present : chosen ∈ SignatureNativePositiveBinderDomains.candidates (choices B host) converts external applications state typed)
    {address : Nat} {earlier : Read host site (.variable address)} (stored : state.codes.variableAt address = some earlier)
    {support : SupportedSlots state.codes} (available : state.certificates = some support) :
    (readHead Native state (.positiveProduct domain (.codeIdentity (.variable (address + 1)) (.variable (address + 1))))).isSome := by
  let opened := SignatureNativeScopedNamedProduct.underPositive converts external applications state chosen (identity scope.base)
  have shifted : ∃ read, opened.codes.variableAt (address + 1) = some read := by
    change ∃ read, (state.codes.openPositive chosen).variableAt (address + 1) = some read
    rw [state.codes.openPositive_retained, stored]
    exact ⟨_, rfl⟩
  obtain ⟨read, found⟩ := shifted
  have inherited : ∃ support, opened.certificates = some support := by
    change ∃ kept, state.certificates.map (SignatureNativePositiveSlotSupport.supported chosen state.codes) = some kept
    rw [available]
    exact ⟨_, rfl⟩
  obtain ⟨_, supports⟩ := inherited
  obtain ⟨_, cert⟩ := guardCertificateAt_recorded (choices B host) converts external applications opened found supports
  have codeAt : readAtState (choices B host) converts external applications opened (.variable (address + 1)) = some read := found
  have endpoints := readNamedLine_certified (choices B host) converts external applications opened codeAt codeAt cert cert
  exact positive_named_code_product converts external applications identity state typed chosen present endpoints

/-- A genuine relative positive argument keeps the earlier universe
    code available to the named terminal equality and to the subsequent tape. -/
theorem compile_relative_named_product (state : State host site) {domain first last : RawTerm}
    (type : CodeRead host site domain) (inArity : type.index ∈ indexCandidates site.generated)
    {lower : MemberRead host site first} {upper : MemberRead host site last}
    (lowerAt : readMemberAtState (choices B host) converts external applications state first = some lower)
    (upperAt : readMemberAtState (choices B host) converts external applications state last = some upper)
    {a : SignatureNativePrefixSourceIdentity.Endpoint type first} {b : SignatureNativePrefixSourceIdentity.Endpoint type last}
    (readsA : SignatureNativePositiveBinderDomains.readEndpoint type lower = some a)
    (readsB : SignatureNativePositiveBinderDomains.readEndpoint type upper = some b)
    {address : Nat} {earlier : Read host site (.variable address)} (stored : state.codes.variableAt address = some earlier)
    {support : SupportedSlots state.codes} (available : state.certificates = some support) :
    (compile Native site state [.positiveProduct (.memberIdentity domain first last)
      (.codeIdentity (.variable (address + 1)) (.variable (address + 1))), .typeUniverse]).isSome := by
  let binder := Positive.relative type a b
  have present := SignatureNativePositiveBinderDomains.relative_mem (choices B host) converts external applications state
    type inArity lowerAt upperAt readsA readsB
  obtain ⟨_, headAt⟩ := Option.isSome_iff_exists.mp
    (positive_named_from_retained converts external applications identity state binder.checked binder present stored available)
  rw [compile_after_head Native state headAt [_]]
  rfl

/-- The actual tape compiler accepts a mixed product whenever a complete
    sequence of structural index choices covers its original recipe. -/
theorem mixed_product_covered (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (outer : 0 < Opening.binderCount written)
    (covered : SignatureNativeMixedIndexSearch.Coverage (queries host P) recipe site) :
    (readHead Native state written).isSome := by
  have possible := SignatureNativeMixedIndexSearch.compile_complete (queries host P) covered
  apply productFallback_accepts converts external applications identity state outer
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp possible
  change ((SignatureNativeMixedIndexSearch.compile (queries host P) site written).orElse fun _ => _).isSome
  rw [found]
  rfl

/-- Read a named code line at the actual opened external site and
    install the resulting whole product through the ordinary compiler. -/
theorem external_named_code_product (state : State host site) {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
    (tested : host.external.type scope.base token = some domain) (admitted : Admits domain.family.projection)
    {first last : RawTerm}
    {read : SignatureNativeRawNamedCodeIdentity.Checked host (site.externalBinder domain) first last}
    (named : SignatureNativeRawMemberSlotIdentityCompiler.readNamedLine (choices B host) converts external applications
      (SignatureNativeScopedNamedProduct.underExternal converts external applications state admitted) first last = some read) :
    (readHead Native state (.externalProduct token (.codeIdentity first last))).isSome := by
  let body := Recipe.identity read.header.lowerRead read.header.upperRead
  have terminalAt := SignatureNativeScopedNamedProduct.lower_terminal_replays (choices B host) converts external applications
    (SignatureNativeScopedNamedProduct.underExternal converts external applications state admitted) named
  have lowered := SignatureNativeScopedNamedProduct.lower_external_replays (choices B host) converts external applications
    state tested body admitted terminalAt
  exact contextual_mixed_product_covered converts external applications identity state
    (by simp [Opening.binderCount]) (Option.isSome_of_eq_some lowered)

theorem external_point_head (state : State host site) {domain : Fibrant.{u+1,u} scope.base}
    {token address : Nat} (selected : host.external.type scope.base token = some domain)
    (old : CodeRead host site (.variable address)) (present : old.index ∈ indexCandidates site.generated) :
    ∃ head, readHead Native state (.externalProduct token (.decode (.variable address))) = some head := by
  obtain ⟨result, reads⟩ := external_point_lowered selected old present
  exact ⟨.lowered result, SignatureNativeRawTapeCompiler.readHead_externalLowered Native state reads⟩

theorem positive_point_head (state : State host site) {domain : RawTerm} {address : Nat}
    (arity : CodeRead host site domain) (arityPresent : arity.index ∈ indexCandidates site.generated)
    (old : CodeRead host site (.variable address)) (present : old.index ∈ indexCandidates site.generated) :
    ∃ head, readHead Native state (.positiveProduct domain (.decode (.variable (address + 1)))) = some head := by
  obtain ⟨result, reads⟩ := positive_point_lowered arity arityPresent old present
  exact ⟨.lowered result, SignatureNativeRawTapeCompiler.readHead_positiveLowered Native state reads⟩

theorem compile_external_point_then (state : State host site) {domain : Fibrant.{u+1,u} scope.base}
    {token address : Nat} (selected : host.external.type scope.base token = some domain)
    (old : CodeRead host site (.variable address)) (present : old.index ∈ indexCandidates site.generated)
    (rest : RawSignature) :
    ∃ head : Head host site (.externalProduct token (.decode (.variable address))),
      compile Native site state (.externalProduct token (.decode (.variable address)) :: rest) =
        (compile Native head.bound ((Native).advance state head) rest).map
          (fun next => ⟨next.finalPrefix, next.finalScope, next.finalSite, .cons head next.tape, next.state⟩) := by
  obtain ⟨head, atHead⟩ := external_point_head converts external applications identity state selected old present
  exact ⟨head, compile_after_head Native state atHead rest⟩

private abbrev universeHead {A : Context.{u}} (site : Site P.paths (Scope.empty A)) : Head host site .typeUniverse := .universe

private abbrev universeState {A : Context.{u}} (site : Site P.paths (Scope.empty A)) :=
  (Native).advance (initial site) (universeHead (host := host) site)

/-- Install the original universe, a whole named identity under its
    external argument, and the next written declaration. -/
theorem compile_external_named_identity {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {token : Nat} {domain : Fibrant.{u+1,u} A}
    (tested : host.external.type A token = some domain) (admitted : Admits domain.family.projection) :
    (compile Native site (initial site)
      [.typeUniverse, .externalProduct token (.codeIdentity (.variable 0) (.variable 0)), .typeUniverse]).isSome := by
  let first := universeHead (host := host) site
  let state := universeState converts external applications identity site
  let opened := SignatureNativeScopedNamedProduct.underExternal converts external applications state admitted
  have available : ∃ (read : Read host (first.bound.externalBinder domain) (.variable 0))
      (cert : FibreCertificate (P := first.next) read.tree.evaluate.endpoint (read.tree.motions read.leaves)),
      readAtState (choices B host) converts external applications opened (.variable 0) = some read ∧
      guardCertificate (choices B host) read = some cert := ⟨_, _, rfl, rfl⟩
  obtain ⟨_, _, found, named⟩ := available
  have endpoints := readNamedLine_replays (choices B host) converts external applications opened found found named named
  obtain ⟨_, bound⟩ := Option.isSome_iff_exists.mp
    (external_named_code_product converts external applications identity state tested admitted endpoints)
  rw [compile_after_head Native (initial site) (head := first) rfl [_, _], compile_after_head Native state bound [_]]
  rfl

private theorem universeProductRead {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {token : Nat} {domain : Fibrant.{u+1,u} A}
    (selected : host.external.type A token = some domain) (admitted : Admits domain.family.projection) :
    ∃ (read : Read host (universeHead (host := host) site).bound (.infinitaryProduct token (.variable 0)))
      (cert : FibreCertificate (P := (universeHead (host := host) site).next) read.tree.evaluate.endpoint
        (read.tree.motions read.leaves)),
      let state := universeState converts external applications identity site
      readAtState (choices B host) converts external applications state
        (.infinitaryProduct token (.variable 0)) = some read ∧ guardCertificate (choices B host) read = some cert := by
  let head := universeHead (host := host) site
  let state := universeState converts external applications identity site
  let reached := head.bound.externalBinder domain
  have leaf : ∃ (read : Read host reached (.variable 0))
      (cert : FibreCertificate (P := head.next) read.tree.evaluate.endpoint (read.tree.motions read.leaves)),
      codeIn (nativeReader (P := head.next) (choices B host) converts external applications)
        (openTables converts external applications state.readTables admitted) (.variable 0) = some read ∧
      guardCertificate (choices B host) read = some cert :=
    ⟨_, _, rfl, rfl⟩
  obtain ⟨body, _, bodyRead, bodyCert⟩ := leaf
  have checked := native_external_product_replays (choices B host) converts external applications state.readTables selected admitted bodyRead
  have named := guardCertificate_product (choices B host) selected body bodyCert
  exact ⟨_, _, checked, named⟩

/-- Compile the original two-declaration telescope from an empty scope.
    Its constructor returns an external product of the preceding
    universe code. The compiler synthesizes the path and guard data. -/
theorem compile_external_product_of_universe {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {token : Nat} {domain : Fibrant.{u+1,u} A}
    (selected : host.external.type A token = some domain) (admitted : Admits domain.family.projection) :
    (compile Native site (initial site) [.typeUniverse, .decode (.infinitaryProduct token (.variable 0))]).isSome := by
  let head := universeHead (host := host) site
  let state := universeState converts external applications identity site
  obtain ⟨_, _, checked, named⟩ := universeProductRead converts external applications identity site selected admitted
  obtain ⟨result, resultAt⟩ := derived_external_product_head (choices B host) converts external applications identity state checked named rfl
  rw [compile_after_head Native (initial site) (head := head) rfl [_],
    compile_after_head Native state (written := .decode (.infinitaryProduct token (.variable 0)))
      (native_keeps_decode converts external applications identity state resultAt) []]
  rfl

/-- A code identity between a computed Π and the earlier universe code
    installs the ordinary whole line and checks a suffix in its actual
    bound scope. No extra path or terminal annotations are needed. -/
theorem compile_external_product_code_line {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {token : Nat} {domain : Fibrant.{u+1,u} A}
    (selected : host.external.type A token = some domain) (admitted : Admits domain.family.projection) :
    (compile Native site (initial site)
      [.typeUniverse, .codeIdentity (.infinitaryProduct token (.variable 0)) (.variable 0), .decode (.variable 1)]).isSome := by
  let head := universeHead (host := host) site
  let state := universeState converts external applications identity site
  let first := RawTerm.infinitaryProduct token (.variable 0)
  let last := RawTerm.variable 0
  obtain ⟨low, lowCert, firstRead, firstCert⟩ := universeProductRead converts external applications identity site selected admitted
  have leaf : ∃ (read : Read host head.bound (.variable 0))
      (cert : FibreCertificate (P := head.next) read.tree.evaluate.endpoint (read.tree.motions read.leaves)),
      readAtState (choices B host) converts external applications state last = some read ∧
      guardCertificate (choices B host) read = some cert := ⟨_, _, rfl, rfl⟩
  obtain ⟨high, highCert, lastRead, lastCert⟩ := leaf
  have actual := readNamedLine_replays (choices B host) converts external applications state firstRead lastRead firstCert lastCert
  have missing := legacy_product_line_unavailable (choices B host) converts external applications identity state
    (token := token) (body := .variable 0) (last := last) legacy_product_requirements
  let line := Head.namedCodeLine ⟨low, high, lowCert, highCert⟩
  have installed : (Ordinary).namedLine state first last = some ⟨low, high, lowCert, highCert⟩ := actual
  have before : (Ordinary).codeLine state first last = none := missing
  have atLine : readHead Native state (.codeIdentity first last) = some line := by
    simp only [readHead, before, installed, Option.orElse_some]
    rfl
  let reached := (Native).advance state line
  have keeps : ∃ (read : Read host line.bound (.variable 1)) (support : SupportedSlots reached.codes),
      reached.codes.variableAt 1 = some read ∧ reached.certificates = some support ∧
      readAtState (choices B host) converts external applications reached (.variable 1) = some read :=
    ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨_, _, found, supported, accepted⟩ := keeps
  obtain ⟨_, pointAt⟩ := retained_code_head (choices B host) converts external applications identity reached found supported accepted rfl
  rw [compile_after_head Native (initial site) (head := head) rfl [_ ,_], compile_after_head Native state atLine [_],
    compile_after_head Native reached (written := .decode (.variable 1))
      (native_keeps_decode converts external applications identity reached pointAt) []]
  rfl

/-- Install an external universe-valued function, retain it through an
    intervening declaration, then compile a point of its selected code
    at the literal shifted function address. -/
theorem compile_external_application_after_universe {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {domainToken argumentToken : Nat} {domain : Fibrant.{u+1,u} A} {argument : Argument domain}
    (selected : host.external.type A domainToken = some domain)
    (argumentRead : host.external.term A argumentToken = some ⟨domain, argument⟩) :
    (compile Native site (initial site)
      [.externalProduct domainToken .typeUniverse, .typeUniverse, .decode (.externalApply (.variable 1) argumentToken)]).isSome := by
  let start := initial (host := host) site
  let function := SignatureNativeFreshExternalUniverse.head site selected
  let first := (Native).advance start function
  let middle : Head host function.bound .typeUniverse := .universe
  let later := (Native).advance first middle
  have fresh : first.functions.atAddress 0 argumentToken = some (SignatureNativeFreshExternalUniverse.interpret site selected argumentRead) :=
    SignatureNativeFreshExternalUniverse.readInstalled_replays site selected argumentRead
  have retained : ∃ result, later.functions.read (.externalApply (.variable 1) argumentToken) = some result := by
    have moved := ExternalFunctions.advance_older converts external applications first.functions middle (identity A) 0 argumentToken
    simp only [fresh] at moved
    exact ⟨_, moved⟩
  obtain ⟨result, kept⟩ := retained
  have packed : (later.externalCodes.read (.externalApply (.variable 1) argumentToken)).map CertifiedRead.read = some result :=
    (CertifiedExternalFunctions.read_erases later.externalCodes _).trans kept
  obtain ⟨packet, read, _⟩ := Option.map_eq_some_iff.mp packed
  have headAt := external_application_head (choices B host) converts external applications identity later read rfl
  rw [compile_after_head Native start (SignatureNativeFreshExternalUniverse.readHead_exact site selected Native start) [_ ,_],
    compile_after_head Native first (head := middle) rfl [_],
    compile_after_head Native later (written := .decode (.externalApply (.variable 1) argumentToken))
      (native_keeps_decode converts external applications identity later headAt) []]
  rfl

/-- An application of a retained function remains accepted inside a
    written external product. Its stored certificate crosses the same
    binder as its original code read. -/
theorem compile_product_of_installed_application {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {functionToken argumentToken profileToken : Nat} {domain profile : Fibrant.{u+1,u} A} {argument : Argument domain}
    (selected : host.external.type A functionToken = some domain)
    (argumentRead : host.external.term A argumentToken = some ⟨domain, argument⟩)
    (profileRead : host.external.type A profileToken = some profile) (admitted : Admits profile.family.projection) :
    (compile Native site (initial site) [.externalProduct functionToken .typeUniverse,
      .decode (.infinitaryProduct profileToken (.externalApply (.variable 0) argumentToken))]).isSome := by
  let start := initial (host := host) site
  let function := SignatureNativeFreshExternalUniverse.head site selected
  let state := (Native).advance start function
  let written := RawTerm.externalApply (.variable 0) argumentToken
  let reached := state.guardEvidence.underExternal converts external applications profile admitted
  have fresh : state.functions.atAddress 0 argumentToken = some (SignatureNativeFreshExternalUniverse.interpret site selected argumentRead) :=
    SignatureNativeFreshExternalUniverse.readInstalled_replays site selected argumentRead
  have carried := ExternalFunctions.externalBinder_replays converts external applications profile admitted _ state.functions fresh
  have kept : reached.functions.functions.atAddress 0 argumentToken = some _ := carried
  have packed : (reached.functions.read written).map CertifiedRead.read = some _ :=
    (CertifiedExternalFunctions.read_erases reached.functions written).trans kept
  obtain ⟨packet, atPacket, sameRead⟩ := Option.map_eq_some_iff.mp packed
  have atAddress : reached.functions.functions.atAddress 0 argumentToken = some packet.read := by
    rw [sameRead]
    exact kept
  have bodyRead := native_external_application_replays (choices B host) converts external applications
    (openTables converts external applications state.readTables admitted) atAddress
  have productRead := native_external_product_replays (choices B host) converts external applications
    state.readTables profileRead admitted bodyRead
  obtain ⟨_, bodyCert⟩ := SignatureNativeScopedGuardCertificates.read_recorded_application converts external applications
    (fun {_ _ _ _} checked => guardCertificate (choices B host) checked)
    (certifiedApplications (choices B host) converts external applications) reached atPacket
  obtain ⟨_, productCert⟩ := SignatureNativeScopedGuardCertificates.product_available converts external applications
    (fun {_ _ _ _} checked => guardCertificate (choices B host) checked)
    (certifiedApplications (choices B host) converts external applications) profileRead packet.read state.guardEvidence admitted bodyCert
  obtain ⟨_, installed⟩ := scoped_external_product_head (choices B host) converts external applications identity state productRead productCert rfl
  rw [compile_after_head Native start (SignatureNativeFreshExternalUniverse.readHead_exact site selected Native start) [_],
    compile_after_head Native state (written := .decode (.infinitaryProduct profileToken written))
      (native_keeps_decode converts external applications identity state installed) []]
  rfl

/-- A positive function ending in the universe can be installed and
    immediately used as the declared code of the next constructor.
    The application uses the certified section at the reached address. -/
theorem compile_installed_positive_application (state : State host site) {domainSource : RawTerm} {address : Nat}
    (domain : CodeRead host site domainSource)
    (chosen : ((Native).queries state).positive site domain.checked = some (.fibre domain))
    {operand : MemberRead host (SignatureNativeFreshPositiveUniverse.head domain).bound (.variable address)}
    (stored : ((Native).advance state (SignatureNativeFreshPositiveUniverse.head domain)).members.memberAt address = some operand)
    {packet : CertifiedRead host (SignatureNativeFreshPositiveUniverse.head domain).bound
      (.positiveApply (.variable 0) (.variable address))}
    (passes : (Entry.fresh domain).readSection operand = some packet) :
    (compile Native site state [.positiveProduct domainSource .typeUniverse,
      .decode (.positiveApply (.variable 0) (.variable address))]).isSome := by
  let function := SignatureNativeFreshPositiveUniverse.head domain
  let reached := (Native).advance state function
  have installed : readHead Native state (.positiveProduct domainSource .typeUniverse) = some function :=
    SignatureNativeRawTapeCompiler.readHead_positiveLowered Native state
      (SignatureNativeFreshPositiveUniverse.compile_installs domain ((Native).queries state) chosen)
  have selected : readPositiveAt (choices B host) converts external applications reached
      (.variable 0) (.variable address) = some packet := by
    change (reached.members.memberAt address).bind
      (fun operand => reached.positiveCodes.readSection operand (.variable 0)) = some packet
    rw [stored, Option.bind_some]
    change ((SignatureNativeFreshPositiveUniverse.recognize function).map Entry.install).bind
      (fun entry => entry.readSection operand) = some packet
    rw [SignatureNativeFreshPositiveUniverse.recognize_head, Option.map_some, Option.bind_some]
    exact passes
  have pointAt := installed_positive_application_head (choices B host) converts external applications identity reached selected rfl
  rw [compile_after_head Native state installed [_],
    compile_after_head Native reached (written := .decode (.positiveApply (.variable 0) (.variable address)))
      (native_keeps_decode converts external applications identity reached pointAt) []]
  rfl

private theorem appendDecoded (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {source : RawTerm} {head : Head host reached.finalSite (.decode source)}
    (found : readHead Ordinary reached.state (.decode source) = some head) :
    (compile Native site state (written ++ [.decode source])).isSome := by
  have visible : (compile Native reached.finalSite reached.state [.decode source]).isSome := by
    rw [compile_after_head Native reached.state
      (native_keeps_decode converts external applications identity reached.state found) []]
    rfl
  obtain ⟨_, later⟩ := Option.isSome_iff_exists.mp visible
  rw [compile_append Native state before later]
  rfl

/-- Continue any accepted raw prefix with an application to a recursively
    read member of the actual final scope. -/
theorem compile_positive_application_from_term (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function argument : RawTerm} {operand : MemberRead host reached.finalSite argument}
    (readOperand : readMemberAtState (choices B host) converts external applications reached.state argument = some operand)
    {packet : CertifiedRead host reached.finalSite (.positiveApply function argument)}
    (selected : reached.state.positiveCodes.readSection operand function = some packet) :
    (compile Native site state (written ++ [.decode (.positiveApply function argument)])).isSome := by
  have reads := readPositiveAt_replays (choices B host) converts external applications reached.state readOperand selected
  have headAt := installed_positive_application_head (choices B host) converts external applications identity reached.state reads rfl
  exact appendDecoded converts external applications identity state before headAt

theorem compile_retained_positive_application (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {functionAddress argumentAddress : Nat}
    {operand : MemberRead host reached.finalSite (.variable argumentAddress)}
    (stored : reached.state.members.memberAt argumentAddress = some operand)
    {packet : CertifiedRead host reached.finalSite (.positiveApply (.variable functionAddress) (.variable argumentAddress))}
    (selected : reached.state.positiveCodes.readSection operand (.variable functionAddress) = some packet) :
    (compile Native site state (written ++ [.decode (.positiveApply (.variable functionAddress) (.variable argumentAddress))])).isSome :=
  compile_positive_application_from_term converts external applications identity state before stored selected

/-- A positive function can receive the original written reflexivity
    proof after any accepted prefix. Reconstruct its whole line from the
    checked type and point, then check the actual function argument. -/
theorem compile_positive_with_reflexivity (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function domain point : RawTerm} {code : Read host reached.finalSite domain}
    (domainRead : readAtState (choices B host) converts external applications reached.state domain = some code)
    {member : SectionRead code.tree.evaluate (code.tree.motions code.leaves) point}
    (pointRead : (readMemberAtState (choices B host) converts external applications reached.state point).bind
      (atNativeCode code) = some member)
    {center : SelectedMember code.tree.evaluate (code.tree.motions code.leaves) point}
    (converted : member.select = some center)
    {packet : CertifiedRead host reached.finalSite (.positiveApply function (.memberRefl domain point))}
    (selected : reached.state.positiveCodes.readSection (reflectedRead code center) function = some packet) :
    (compile Native site state (written ++ [.decode (.positiveApply function (.memberRefl domain point))])).isSome :=
  compile_positive_application_from_term converts external applications identity state before
    (readMemberAtState_refl (choices B host) converts external applications reached.state domainRead pointRead converted) selected

/-- Use the actual member of an installed decoded function as the
    argument of a second installed function in the ordinary tape. -/
theorem compile_decoded_application_operand (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function producer : RawTerm} (step : Operand) {operand : MemberRead host reached.finalSite (step.apply producer)}
    (decoded : decodedSpineRead (nativeReader (choices B host) converts external applications) reached.state.readTables
      (step.apply producer) = some operand)
    {packet : CertifiedRead host reached.finalSite (.positiveApply function (step.apply producer))}
    (selected : reached.state.positiveCodes.readSection operand function = some packet) :
    (compile Native site state (written ++ [.decode (.positiveApply function (step.apply producer))])).isSome :=
  compile_positive_application_from_term converts external applications identity state before
    (readMemberAtState_decoded (choices B host) converts external applications reached.state step decoded) selected

/-- Feed the whole path of a saturated mixed application to the checked
    J kernel, then pass its reached member to a positive function. -/
theorem compile_positive_from_spine_codeJ (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function start motive method endpoint proof : RawTerm}
    {path : SignatureNativeInstalledCodePathSpines.Packet host reached.finalSite proof}
    (selectedPath : readCodePathAtState (choices B host) converts external applications reached.state proof = some path)
    {elimination : SignatureNativePrefixCodeJSource.Elimination host _ start motive method endpoint proof}
    (checked : SignatureNativeCodeJSpineReplay.read path start motive method endpoint = some elimination)
    {operand : MemberRead host reached.finalSite (.codeJ start motive method endpoint proof)}
    (located : SignatureNativeRawDependentMemberJOperands.readCodeJElimination reached.state.codes reached.state.members
      elimination = some operand)
    {packet : CertifiedRead host reached.finalSite (.positiveApply function (.codeJ start motive method endpoint proof))}
    (selected : reached.state.positiveCodes.readSection operand function = some packet) :
    (compile Native site state (written ++ [.decode (.positiveApply function (.codeJ start motive method endpoint proof))])).isSome :=
  compile_positive_application_from_term converts external applications identity state before
    (readMemberAtState_spineCodeJ (choices B host) converts external applications reached.state
      (readSpineCodeJAtState_replays (choices B host) converts external applications reached.state selectedPath checked)
      located) selected

/-- A fully consumed mixed function installs the decoded constructor
    after the original prefix, with its selected native certificate. -/
theorem compile_mixed_application_after_prefix (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {function : RawTerm} (step : Operand) (nested : ∀ address, function ≠ .variable address)
    {packet : CertifiedRead host reached.finalSite (step.apply function)}
    (found : spinePacket (nativeReader (choices B host) converts external applications) reached.state.readTables
      (step.apply function) = some packet) :
    (compile Native site state (written ++ [.decode (step.apply function)])).isSome := by
  obtain ⟨_, headRead⟩ := installed_spine_head (choices B host) converts external applications identity reached.state step
    (readUnaryAt_nested (choices B host) converts external applications reached.state function step nested) found rfl
  exact appendDecoded converts external applications identity state before headRead

/-- The original literal address and complete ordered operand list drive
    the ordinary compiler after a previously compiled prefix. -/
theorem compile_selected_spine_after_prefix (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {address : Nat} {entry : SignatureNativeInstalledUniverseSpines.Entry host reached.finalSite}
    (stored : reached.state.universeSpines.atAddress address = some entry)
    (first : Operand) (middle : List Operand) (last : Operand)
    {packet : CertifiedRead host reached.finalSite
      (SignatureNativeInstalledUniverseSpines.apply (.variable address) (first :: (middle ++ [last])))}
    (selected : entry.read (spineOperands (nativeReader (choices B host) converts external applications) reached.state.readTables
      (SignatureNativeInstalledUniverseSpines.apply (.variable address) (first :: (middle ++ [last])))).down
      address (first :: (middle ++ [last])) = some packet) :
    (compile Native site state (written ++ [.decode
      (SignatureNativeInstalledUniverseSpines.apply (.variable address) (first :: (middle ++ [last])))])).isSome := by
  let tailFunction := SignatureNativeInstalledUniverseSpines.apply (.variable address) (first :: middle)
  have shape : SignatureNativeInstalledUniverseSpines.apply (.variable address) (first :: (middle ++ [last])) =
      last.apply tailFunction := by
    change SignatureNativeInstalledUniverseSpines.apply (.variable address) ((first :: middle) ++ [last]) = _
    simp only [SignatureNativeInstalledUniverseSpines.apply, List.foldl_append, tailFunction]
    rfl
  have nested (other : Nat) : tailFunction ≠ .variable other := by
    intro same
    have parsed := SignatureNativeInstalledUniverseSpines.parse_apply address (first :: middle)
    change SignatureNativeInstalledUniverseSpines.parse tailFunction = _ at parsed
    rw [same, SignatureNativeInstalledUniverseSpines.parse] at parsed
    cases parsed
  have read : (spinePacket (nativeReader (choices B host) converts external applications) reached.state.readTables
      (last.apply tailFunction)).isSome := by
    rw [← shape]
    exact Option.isSome_of_eq_some (SignatureNativeInstalledUniverseSpines.Functions.readWith_replays
      reached.state.universeSpines _ address first (middle ++ [last]) stored selected)
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.mp read
  rw [shape]
  exact compile_mixed_application_after_prefix converts external applications identity state before last nested ready

/-- The ordinary compiler can name a checked code-J application from
    an exact earlier Russell-name match and its retained certificate. -/
theorem compile_retained_codeJ_after_prefix (state : State host site) {written : RawSignature}
    {reached : Result Native site written} (before : compile Native site state written = some reached)
    {producer start motive method endpoint proof : RawTerm}
    {code : Term reached.finalScope.total russellUniverse.{u}}
    (checked : RawTerm.code host reached.finalScope (.positiveApply producer (.codeJ start motive method endpoint proof)) = some code)
    {address : Nat} {old : Read host reached.finalSite (.variable address)}
    (stored : reached.state.codes.variableAt address = some old)
    {known : SupportedSlots reached.state.codes} (supported : reached.state.certificates = some known)
    (same : old.tree.evaluate.code.name = code.name) :
    (compile Native site state (written ++ [.decode (.positiveApply producer (.codeJ start motive method endpoint proof))])).isSome := by
  obtain ⟨cut, _, cutCode⟩ := SignatureNativeRawComputedJRetained.Cut.complete checked
  obtain ⟨backup, keeps⟩ := Option.isSome_iff_exists.mp
    (show (SignatureNativeScopedGuardCertificates.storedCode reached.state.codes reached.state.certificates old).isSome from by
      rw [SignatureNativeScopedGuardCertificates.storedCode_replays reached.state.codes reached.state.certificates stored supported]
      rfl)
  have available : ∃ cert, ((guardCertificate (choices B host) old).orElse (fun _ =>
      SignatureNativeScopedGuardCertificates.storedCode reached.state.codes reached.state.certificates old)) = some cert := by
    cases prior : guardCertificate (choices B host) old with
    | none => exact ⟨backup, keeps⟩
    | some cert => exact ⟨cert, rfl⟩
  obtain ⟨_, certAt⟩ := available
  obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp
    (SignatureNativeRawComputedJRetained.read_complete reached.state.codes (fun read =>
      (guardCertificate (choices B host) read).orElse (fun _ =>
        SignatureNativeScopedGuardCertificates.storedCode reached.state.codes reached.state.certificates read))
      cut stored (same.trans (congrArg Term.name cutCode).symm) certAt)
  let argument := RawTerm.codeJ start motive method endpoint proof
  cases unary : readPositiveAt (choices B host) converts external applications reached.state producer argument with
  | some packet =>
    have headRead := installed_positive_application_head (choices B host) converts external applications identity reached.state unary rfl
    exact appendDecoded converts external applications identity state before headRead
  | none =>
    cases spine : spinePacket (nativeReader (choices B host) converts external applications) reached.state.readTables
        (.positiveApply producer argument) with
    | some packet =>
      obtain ⟨_, headRead⟩ := installed_spine_head (choices B host) converts external applications identity reached.state
        (.positive argument) unary spine rfl
      exact appendDecoded converts external applications identity state before headRead
    | none =>
      obtain ⟨_, headRead⟩ := retainedCodeJ_head (choices B host) converts external applications identity reached.state unary spine selected rfl
      exact appendDecoded converts external applications identity state before headRead

end Runtime

end
end NatCubical.Glue.Sections.SignatureNativeAutomaticPointQueries
