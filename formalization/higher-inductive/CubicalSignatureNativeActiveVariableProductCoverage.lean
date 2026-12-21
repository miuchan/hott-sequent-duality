import CubicalSignatureNativeFreeFragmentCompilation

namespace NatCubical.Glue.Sections.SignatureNativeActiveVariableProductCoverage

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm RawSignature RawType Scope checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativeRawAutomaticDomains (indexCandidates external_index positive_index)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeRawTapeCompiler (Result readHead compile compile_after_head compile_append accepted)
open SignatureNativeAutomaticPointQueries (native queries findIndex_complete)
open SignatureNativeMixedRecipeCompiler (Index Positive)
open SignatureNativeIntrinsicTapeCoverage (Indexed readHead_indexed)
open SignatureNativeFreeFragmentCompilation (UniverseTerminal compiled_model coverage_universe_tape)
open SignatureNativeRawRoofInitiality (Model)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A checked lexical variable whose classifier reads the active native
    family's actual index in the generated arity. -/
structure Reference (host : Host.{u}) (site : Site P.paths scope) (slot : Nat) where
  read : CodeRead host site (.variable slot)
  present : read.index ∈ indexCandidates site.generated

namespace Reference

variable {slot : Nat} (original : Reference host site slot)

/-- A chosen external opener pulls the original classifier along its
    actual earlier-argument projection and keeps the lexical address. -/
def externalBinder (domain : Fibrant.{u+1,u} scope.base) : Reference host (site.externalBinder domain) slot := by
  let moved := (ScopeWeakening.external scope domain).variable_code original.read.checked
  let inherited := oldInput site.parameter domain
  exact ⟨⟨Classical.choose moved, (Classical.choose_spec moved).1, inherited.thenMap original.read.index, by
    intro X
    rw [(Classical.choose_spec moved).2]
    exact (congrArg (fun chart => chart.thenMap original.read.code.name) (site.external_chart_old domain X)).trans
      (congrArg (inherited.map X).thenMap (original.read.agrees X))⟩, external_index domain original.present⟩

/-- The checked positive opening retains the same code at one older
    lexical position and applies the actual predecessor projection. -/
def positiveBinder {written : RawTerm} (domain : CodeRead host site written) :
    Reference host (site.positiveBinder domain.code domain.index domain.agrees) (slot + 1) := by
  let moved := (ScopeWeakening.decoded scope domain.code).variable_code original.read.checked
  let inherited := site.selectedOld domain.index
  exact ⟨⟨Classical.choose moved, (Classical.choose_spec moved).1, inherited.thenMap original.read.index, by
    intro X
    rw [(Classical.choose_spec moved).2]
    exact (congrArg (fun chart => chart.thenMap original.read.code.name)
      (site.positive_chart_old domain.code domain.index domain.agrees X)).trans
      (congrArg (inherited.map X).thenMap (original.read.agrees X))⟩, positive_index domain original.present⟩

/-- The original positive query selects a literal native fibre at the
    checked classifier, even if more than one index yields that name. -/
theorem selects_fibre :
    ∃ chosen : CodeRead host site (.variable slot), ∃ same : chosen.code = original.read.code,
      (queries host P).positive site original.read.checked = some (same ▸ Positive.fibre chosen) := by
  obtain ⟨picked, found⟩ := findIndex_complete original.present original.read.agrees
  refine ⟨picked.read original.read.checked, rfl, ?_⟩
  simp only [queries, found]
  rfl

end Reference

/-- A finite mixed spine may use the retained code as a positive domain
    repeatedly, and ends in a universe or a decoded occurrence of it. -/
inductive Spine where
  | universe
  | point
  | external (token : Nat) (rest : Spine)
  | positive (rest : Spine)

def Spine.written (spine : Spine) (slot : Nat) : RawType :=
  match spine with
  | .universe => .typeUniverse
  | .point => .decode (.variable slot)
  | .external token rest => .externalProduct token (rest.written slot)
  | .positive rest => .positiveProduct (.variable slot) (rest.written (slot+1))

/-- Only lexical external token reads remain to be supplied. All
    dependent positive index data are inherited from the original site. -/
def ExternalReads {host : Host.{u}} : (spine : Spine) → {scope : Scope.{u}} → {site : Site P.paths scope} →
    {slot : Nat} → Reference host site slot → Prop
  | .universe, _, _, _, _ => True
  | .point, _, _, _, _ => True
  | .external token rest, scope, _, _, original =>
    ∃ domain, host.external.type scope.base token = some domain ∧ ExternalReads rest (original.externalBinder domain)
  | .positive rest, _, _, _, original => ExternalReads rest (original.positiveBinder original.read)

/-- The ordinary lexical recipe supplies every external token read.
    In the positive case uniqueness of the original code check
    identifies the body scope with the retained classifier's opening. -/
theorem reads_of_recipe (spine : Spine) :
    ∀ {scope : Scope.{u}} {site : Site P.paths scope} {slot : Nat} {formed : TypeForm scope.total}
      (original : Reference host site slot), Recipe host scope (spine.written slot) formed → ExternalReads spine original := by
  induction spine with
  | «universe» => intro _ _ _ _ _ _; exact True.intro
  | point => intro _ _ _ _ _ _; exact True.intro
  | external token rest recurse =>
    intro current reached slot formed original recipe
    cases recipe with
    | external selected tail =>
      exact ⟨_, selected, recurse (original.externalBinder _) tail⟩
  | positive rest recurse =>
    intro current reached slot formed original recipe
    cases recipe with
    | @positive _ _ _ code _ checked tail =>
      have same : code = original.read.code := Option.some.inj (checked.symm.trans original.read.checked)
      subst code
      exact recurse (original.positiveBinder original.read) tail

structure Certified (host : Host.{u}) (site : Site P.paths scope) (written : RawType) where
  formed : TypeForm scope.total
  recipe : Recipe host scope written formed
  indexed : Indexed host P recipe site

/-- Build the actual lexical formation and its native coverage together.
    The recursive positive branch opens precisely the checked retained
    code and reads the original variable one position older. -/
def certify {host : Host.{u}} : (spine : Spine) → {scope : Scope.{u}} → {site : Site P.paths scope} →
    {slot : Nat} → (original : Reference host site slot) → ExternalReads spine original →
    Certified host site (spine.written slot)
  | .universe, scope, site, _, _, _ => ⟨.universeType, .universeType scope, .universe site⟩
  | .point, _, _, _, original, _ =>
    ⟨.decoded original.read.code, .decoded original.read.checked, .decoded original.read original.present⟩
  | .external _ rest, _, _, _, original, reads =>
    let domain := Classical.choose reads
    let selected := Classical.choose_spec reads
    let child := certify rest (original.externalBinder domain) selected.2
    ⟨_, .external selected.1 child.recipe, .external selected.1 child.indexed⟩
  | .positive rest, _, _, _, original, reads =>
    let child := certify rest (original.positiveBinder original.read) reads
    ⟨_, .positive original.read.checked child.recipe, .positive original.read original.present child.indexed⟩

namespace Spine

/-- With the host token reads the original unannotated source checker
    accepts the full mixed product spine. -/
theorem lexical_accepts (spine : Spine) {slot : Nat} (original : Reference host site slot)
    (reads : ExternalReads spine original) :
    RawType.elaborate host scope (spine.written slot) = some (certify spine original reads).formed :=
  (certify spine original reads).recipe.source_replay

end Spine

section Tape

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (kernel : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

local notation "Driver" => native (B := B) converts kernel applications identity

theorem readHead_available (state : State host site) (spine : Spine) {slot : Nat}
    (original : Reference host site slot) (reads : ExternalReads spine original) :
    (readHead Driver state (spine.written slot)).isSome :=
  readHead_indexed converts kernel applications identity state (certify spine original reads).indexed

theorem readHead_from_derivation (state : State host site) (spine : Spine) {slot : Nat}
    (original : Reference host site slot) {formed : TypeForm scope.total}
    (checked : RawType.Derives host scope (spine.written slot) formed) :
    (readHead Driver state (spine.written slot)).isSome :=
  readHead_available converts kernel applications identity state spine original
    (reads_of_recipe spine original (Recipe.ofDerives checked))

/-- The actual raw tape installs the mixed declaration and then checks a
    new written universe at the exact scope that this run produces. -/
theorem compile_then_universe (state : State host site) (spine : Spine) {slot : Nat}
    (original : Reference host site slot) (reads : ExternalReads spine original) :
    ∃ result, compile Driver site state [spine.written slot, .typeUniverse] = some result ∧
      checkSignature host scope [spine.written slot, .typeUniverse] = some result.finalScope := by
  obtain ⟨head, atHead⟩ := Option.isSome_iff_exists.mp (readHead_available converts kernel applications identity state spine original reads)
  have success : (compile Driver site state [spine.written slot, .typeUniverse]).isSome := by
    rw [compile_after_head Driver state atHead [_]]
    rfl
  obtain ⟨result, picked⟩ := Option.isSome_iff_exists.mp success
  exact ⟨result, picked, accepted Driver result⟩

/-- For a universe terminal the actual compiled positive telescope
    has a model with contracted outgoing marked roof nerves, by the
    original marked free step at its opened arity. -/
theorem compile_universe_model (state : State host site) (spine : Spine) {slot : Nat}
    (original : Reference host site slot) (reads : ExternalReads spine original)
    (universeResult : UniverseTerminal (spine.written slot)) (prior : Model P) :
    ∃ result, compile Driver site state [spine.written slot, .typeUniverse] = some result ∧
      checkSignature host scope [spine.written slot, .typeUniverse] = some result.finalScope ∧
      Nonempty (Model result.finalPrefix) := by
  obtain ⟨result, found, checked⟩ := compile_then_universe converts kernel applications identity state spine original reads
  have covers := coverage_universe_tape Driver state [spine.written slot, .typeUniverse] (fun written present => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact universeResult
    · exact SignatureNativeFreeFragmentCompilation.universe_terminal)
  exact ⟨result, found, checked, ⟨compiled_model Driver found covers prior⟩⟩

/-- Continue an actual accepted tape from its literal reached lexical
    scope, using the retained classifier there. -/
theorem compile_after_prefix (state : State host site)
    {prior : RawSignature} {reached : Result Driver site prior}
    (before : compile Driver site state prior = some reached) (spine : Spine) {slot : Nat}
    (original : Reference host reached.finalSite slot) (reads : ExternalReads spine original) :
    ∃ result, compile Driver site state (prior ++ [spine.written slot, .typeUniverse]) = some result ∧
      checkSignature host scope (prior ++ [spine.written slot, .typeUniverse]) = some result.finalScope := by
  obtain ⟨_, continued, _⟩ :=
    compile_then_universe converts kernel applications identity reached.state spine original reads
  have success : (compile Driver site state (prior ++ [spine.written slot, .typeUniverse])).isSome := by
    rw [compile_append Driver state before continued]
    rfl
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp success
  exact ⟨result, found, accepted Driver result⟩

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeActiveVariableProductCoverage
