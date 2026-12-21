import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeCodeSlotCompleteness

namespace NatCubical.Glue.Sections.SignatureNativeIntrinsicTapeCoverage

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsSyntax (Host RawSignature RawTerm RawType Scope SignatureDerives checkSignature checkSignature_iff)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeAutomaticPointQueries (choices findIndex_complete mixed_product_covered native point queries)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered Opening Positive)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawAutomaticDomains (indexCandidates)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawMemberSlotIdentityCompiler (State initial)
open SignatureNativeRawTapeCompiler (Head Resolver Result accepted compile compile_after_head readHead)
open SignatureSurface (Term)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- Witness the original recipe using actual code classifiers in the
    generated arity, including the reached display at every binder. -/
inductive Indexed (host : Host.{u}) (P : Prefix B) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Prop where
  | universe {scope : Scope.{u}} (site : Site P.paths scope) : Indexed host P (.universeType scope) site
  | decoded {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm} (read : CodeRead host site source)
      (present : read.index ∈ indexCandidates site.generated) : Indexed host P (.decoded read.checked) site
  | positive {scope : Scope.{u}} {site : Site P.paths scope} {domain : RawTerm} {body : RawType}
      (read : CodeRead host site domain) (present : read.index ∈ indexCandidates site.generated)
      {formed : TypeForm (scope.decoded read.code).total} {tail : Recipe host (scope.decoded read.code) body formed}
      (rest : Indexed host P tail (Positive.fibre read).opened) : Indexed host P (.positive read.checked tail) site
  | external {scope : Scope.{u}} {site : Site P.paths scope} {token : Nat} {body : RawType} {domain : Fibrant.{u+1,u} scope.base}
      {formed : TypeForm (scope.underExternal domain).total} {tail : Recipe host (scope.underExternal domain) body formed}
      (checked : host.external.type scope.base token = some domain)
      (rest : Indexed host P tail (site.externalBinder domain)) : Indexed host P (.external checked tail) site

private theorem decoded_choice {source : RawTerm} (read : CodeRead host site source)
    (present : read.index ∈ indexCandidates site.generated) :
    ((queries host P).decoded site read.checked).isSome := by
  obtain ⟨picked, found⟩ := findIndex_complete (site := site) present read.agrees
  change ((SignatureNativeAutomaticPointQueries.findIndex site read.code).map _).isSome
  rw [found]
  rfl

theorem Indexed.coverage {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (certified : Indexed host P recipe site) :
    SignatureNativeMixedIndexSearch.Coverage (queries host P) recipe site := by
  induction certified with
  | «universe» site => exact .universe site
  | decoded read present => exact .decoded (decoded_choice read present)
  | positive read present _ rest =>
    exact .positive (.fibre read) (SignatureNativeMixedIndexSearch.fibre_mem (queries host P) read present) rest
  | external _ _ rest => exact .external rest

/-- The native slot table includes every lexically available code and
    retains geometric certificates for both signed orientations. -/
structure StateReady (state : State host site) : Prop where
  complete : state.codes.Complete
  certificates : state.certificates.isSome

theorem StateReady.initial {A : Context.{u}} (site : Site P.paths (Scope.empty A)) :
    StateReady (initial (host := host) site) :=
  ⟨CodeSlots.empty_complete site, rfl⟩

/-- Retain the generated arities of universe and decoded recipes,
    lexical line certificates, and named computed endpoint recipes. -/
inductive HeadGeometry (host : Host.{u}) (P : Prefix B) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Prop where
  | indexed {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
      {recipe : Recipe host scope written formed} (certified : Indexed host P recipe site) : HeadGeometry host P recipe site
  | retainedLine {scope : Scope.{u}} {site : Site P.paths scope} {left right : Nat} {a b : Term scope.total russellUniverse.{u}}
      (first : RawTerm.code host scope (.variable left) = some a) (last : RawTerm.code host scope (.variable right) = some b) :
      HeadGeometry host P (.identity first last) site
  | indexedLine {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
      {recipe : Recipe host scope written formed}
      (certified : SignatureNativeIndexedCodeLineRecipeSearch.Coverage (queries host P) recipe site) :
      HeadGeometry host P recipe site
  | semanticLine {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
      {recipe : Recipe host scope written formed}
      (certified : Nonempty (SignatureNativeSemanticCodeLineSearch.Route host P recipe site)) :
      HeadGeometry host P recipe site

/-- Equip actual lexical declarations with geometric data. The continuation
    is requested only at the head the resolver selects. -/
inductive CertifiedTape (resolver : Resolver B host) :
    {P : Prefix B} → {scope : Scope.{u}} → {site : Site P.paths scope} →
    (state : resolver.State site) → RawSignature → Prop where
  | empty {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} (state : resolver.State site) :
      CertifiedTape resolver state []
  | extend {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      {state : resolver.State site} {written : RawType} {formed : TypeForm scope.total}
      {rest : RawSignature} (checked : RawType.Derives host scope written formed)
      (geometry : HeadGeometry host P (Recipe.ofDerives checked) site)
      (later : ∀ head : Head host site written, readHead resolver state written = some head →
        CertifiedTape resolver (resolver.advance state head) rest) :
      CertifiedTape resolver state (written :: rest)
  | localizedLine {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      {state : resolver.State site} {first last : RawTerm} {rest : RawSignature}
      (operands : (resolver.resolvedLine state first last).isSome)
      (later : ∀ head : Head host site (.codeIdentity first last),
        readHead resolver state (.codeIdentity first last) = some head →
        CertifiedTape resolver (resolver.advance state head) rest) :
      CertifiedTape resolver state (.codeIdentity first last :: rest)

/-- Head evidence is either a checked lexical recipe with its original
    geometric readings or two successfully read localized operands. -/
inductive CertifiedHead (resolver : Resolver B host) (state : resolver.State site) : RawType → Prop where
  | lexical {written : RawType} {formed : TypeForm scope.total} (checked : RawType.Derives host scope written formed)
      (geometry : HeadGeometry host P (Recipe.ofDerives checked) site) :
      CertifiedHead resolver state written
  | localized {first last : RawTerm} (operands : (resolver.resolvedLine state first last).isSome) :
      CertifiedHead resolver state (.codeIdentity first last)

theorem CertifiedTape.head {resolver : Resolver B host} {state : resolver.State site} {written : RawType} {rest : RawSignature}
    (certificate : CertifiedTape resolver state (written :: rest)) :
    CertifiedHead resolver state written ∧
      ∀ head : Head host site written, readHead resolver state written = some head →
        CertifiedTape resolver (resolver.advance state head) rest := by
  cases certificate with
  | extend checked geometry later => exact ⟨.lexical checked geometry, later⟩
  | localizedLine operands later => exact ⟨.localized operands, later⟩

theorem localized_operands_head {resolver : Resolver B host} (state : resolver.State site)
    {first last : RawTerm} (operands : (resolver.resolvedLine state first last).isSome) :
    (readHead resolver state (.codeIdentity first last)).isSome := by
  obtain ⟨⟨before, after⟩, found⟩ := Option.isSome_iff_exists.mp operands
  cases ordinary : resolver.codeLine state first last with
  | some _ => simp only [readHead, ordinary, Option.isSome_some]
  | none =>
    cases named : resolver.namedLine state first last with
    | some _ => simp only [readHead, ordinary, named, Option.isSome_some]
    | none => simp only [readHead, ordinary, named, found, Option.isSome_some]

section Runtime

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

local notation "Native" => native converts external applications identity

private theorem decode_with_lowered (resolver : Resolver B host) (state : resolver.State site) {source : RawTerm}
    (ready : (SignatureNativeMixedRecipeCompiler.compile (resolver.queries state) site (.decode source)).isSome) :
    (readHead resolver state (.decode source)).isSome := by
  cases represented : resolver.represented state source with
  | some _ => simp only [readHead, represented, Option.isSome_some]
  | none =>
    cases endpoint : resolver.resolvedEndpoint state source with
    | some _ => simp only [readHead, represented, endpoint, Option.isSome_some]
    | none => simpa only [readHead, represented, endpoint, Option.isSome_map] using ready

private theorem readDecoded (state : State host site) {source : RawTerm} (read : CodeRead host site source)
    (present : read.index ∈ indexCandidates site.generated) : (readHead Native state (.decode source)).isSome := by
  obtain ⟨picked, found⟩ := findIndex_complete (site := site) present read.agrees
  let recipe := Recipe.decoded read.checked
  let installed := Lowered.finish (Leaf.decoded (picked.read read.checked) (point (picked.read read.checked)))
  have lowered : SignatureNativeMixedRecipeCompiler.lower (queries host P) recipe site = some installed := by
    simp only [recipe, installed, SignatureNativeMixedRecipeCompiler.lower, queries, found, Option.map_some]
    rfl
  have selected := SignatureNativeMixedRecipeCompiler.compile_replays (queries host P) recipe lowered
  exact decode_with_lowered Native state (Option.isSome_of_eq_some selected)

theorem readHead_indexed (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (certified : Indexed host P recipe site) :
    (readHead Native state written).isSome := by
  have covered := certified.coverage
  cases certified with
  | «universe» => rfl
  | decoded read present => exact readDecoded converts external applications identity state read present
  | positive _ _ _ =>
    exact mixed_product_covered converts external applications identity state (by simp [Opening.binderCount]) covered
  | external _ _ =>
    exact mixed_product_covered converts external applications identity state (by simp [Opening.binderCount]) covered

private theorem readVariableLine (state : State host site) (ready : StateReady state) {left right : Nat}
    {a b : Term scope.total russellUniverse.{u}} (first : RawTerm.code host scope (.variable left) = some a)
    (last : RawTerm.code host scope (.variable right) = some b) :
    (readHead Native state (.codeIdentity (.variable left) (.variable right))).isSome := by
  obtain ⟨support, certified⟩ := Option.isSome_iff_exists.mp ready.certificates
  obtain ⟨_, before⟩ := ready.complete first
  obtain ⟨_, after⟩ := ready.complete last
  have reads := SignatureNativeSupportedCodeLineResolver.head_present state.codes (choices B host) support
    (Option.isSome_of_eq_some before) (Option.isSome_of_eq_some after)
  change (readHead (SignatureNativeSupportedCodeLineResolver.resolver (choices B host))
    (⟨state.codes, some support⟩ : SignatureNativeSupportedCodeLineResolver.State host site)
    (.codeIdentity (.variable left) (.variable right))).isSome at reads
  have original :
      (readHead (SignatureNativeRawMemberSlotIdentityCompiler.resolver (choices B host) converts external applications identity)
        state (.codeIdentity (.variable left) (.variable right))).isSome := by
    rw [SignatureNativeRawMemberSlotIdentityCompiler.code_identity_head, show state.codeState = ⟨state.codes, some support⟩ from by simp [certified]]
    exact reads
  obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp original
  exact Option.isSome_of_eq_some (SignatureNativeAutomaticPointQueries.keeps_code_identity converts external applications identity state selected)

theorem readHead_geometry (state : State host site) (ready : StateReady state)
    {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (certified : HeadGeometry host P recipe site) : (readHead Native state written).isSome := by
  cases certified with
  | indexed coverage => exact readHead_indexed converts external applications identity state coverage
  | retainedLine first last => exact readVariableLine converts external applications identity state ready first last
  | indexedLine coverage =>
    exact SignatureNativeAutomaticPointQueries.indexed_line_covered converts external applications identity state coverage
  | semanticLine geometry =>
    obtain ⟨route⟩ := geometry
    exact SignatureNativeAutomaticPointQueries.semantic_line_covered converts external applications identity state route

theorem readHead_complete (state : State host site) (ready : StateReady state)
    {written : RawType} {formed : TypeForm scope.total} (checked : RawType.Derives host scope written formed)
    (certified : HeadGeometry host P (Recipe.ofDerives checked) site) : (readHead Native state written).isSome :=
  readHead_geometry converts external applications identity state ready certified

theorem StateReady.advance (state : State host site) (ready : StateReady state)
    {written : RawType} {head : Head host site written} (selected : readHead Native state written = some head) :
    StateReady ((Native).advance state head) := by
  constructor
  · cases head with
    | «universe» => exact CodeSlots.Complete.underUniverse state.codes ready.complete
    | lowered installed =>
      have ordinary : written ≠ .typeUniverse := by
        intro same
        subst written
        cases selected
      intro slot code accepted
      exact SignatureNativeCodeSlotCompleteness.lower_complete state.codes installed ordinary ready.complete accepted
    | represented installed => exact CodeSlots.Complete.guardedAppend state.codes installed.declaration ready.complete
    | resolvedEndpoint installed => exact SignatureNativeCodeSlotResolver.underResolvedEndpoint_complete installed state.codes ready.complete
    | codeLine installed => exact CodeSlots.Complete.codeLineAppend state.codes installed.conditions ready.complete
    | namedCodeLine installed => exact SignatureNativeNamedCodeSlotRetention.complete installed state.codes ready.complete
    | resolvedCodeLine lower upper =>
      exact SignatureNativeCodeSlotResolver.underResolvedLine_complete lower upper state.codes ready.complete
  · obtain ⟨known, certified⟩ := Option.isSome_iff_exists.mp ready.certificates
    cases head <;> change (state.certificates.map _).isSome <;> rw [certified] <;> rfl

theorem compile_certified (state : State host site) {written : RawSignature} (certificate : CertifiedTape Native state written) :
    StateReady state → ∃ result, compile Native site state written = some result := by
  induction written generalizing P scope with
  | nil =>
    intro _
    exact ⟨_, rfl⟩
  | cons written rest recurse =>
    intro ready
    obtain ⟨evidence, later⟩ := certificate.head
    have selected : (readHead Native state written).isSome := by
      cases evidence with
      | lexical _ geometry => exact readHead_geometry converts external applications identity state ready geometry
      | localized operands => exact localized_operands_head (resolver := Native) state operands
    obtain ⟨head, found⟩ := Option.isSome_iff_exists.mp selected
    obtain ⟨_, compiled⟩ := recurse _ (later head found)
      (StateReady.advance converts external applications identity _ ready found)
    rw [compile_after_head Native _ found, compiled]
    exact ⟨_, rfl⟩

/-- Compile the original raw signature over its actual native prefixes.
    Its final lexical scope is the one in the supplied derivation. -/
theorem compile_complete (state : State host site) (ready : StateReady state)
    {written : RawSignature} {finish : Scope.{u}} (derivation : SignatureDerives host scope written finish)
    (certificate : CertifiedTape Native state written) :
    ∃ result, compile Native site state written = some result ∧ result.finalScope = finish := by
  obtain ⟨result, success⟩ := compile_certified converts external applications identity state certificate ready
  exact ⟨result, success, Option.some.inj ((accepted Native result).symm.trans ((checkSignature_iff host).mpr derivation))⟩

theorem compile_complete_empty {A : Context.{u}} (site : Site P.paths (Scope.empty A))
    {written : RawSignature} {finish : Scope.{u}} (derivation : SignatureDerives host (Scope.empty A) written finish)
    (certificate : CertifiedTape Native (initial (host := host) site) written) :
    ∃ result, compile Native site (initial (host := host) site) written = some result ∧ result.finalScope = finish :=
  compile_complete converts external applications identity (initial site) (StateReady.initial site) derivation certificate

end Runtime

end
end NatCubical.Glue.Sections.SignatureNativeIntrinsicTapeCoverage
