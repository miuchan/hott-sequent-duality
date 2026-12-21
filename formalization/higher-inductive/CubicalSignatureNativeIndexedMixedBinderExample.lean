import CubicalSignatureNativeIndexedExternalApplicationFallback
import CubicalSignatureKaposiKovacsRetainedExternalReplay
import CubicalSignatureNativePositiveOpeningTransport

namespace NatCubical.Glue.Sections.SignatureNativeIndexedMixedBinderExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope RawTerm RawType checkSignature)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Queries)
open SignatureNativeRawMemberSlotIdentityCompiler (State resolver)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureFormedValueReplay (coreReads)
open SignatureKaposiKovacsRetainedExternalReplay (Spine Retained spine_rechecks)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units)
open SignatureNativeExternalKernelExample (host kernel)
open SignatureNativeIndexedExternalApplicationExample (site reached state operand candidate candidate_present)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeRawAutomaticDomains (indexCandidates positive_index external_index)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeAutomaticPointQueries (native queries)
open SignatureNativeRawTapeCompiler (compile compile_after_head accepted readHead)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

noncomputable section

private abbrev base := SignatureNativePathInputRule.Clock.{0}
private abbrev old := SignatureNativeMixedPrefixes.Prefix.native base
private abbrev Admitted {D C : Context.{0}} (_ : Map D C) : Prop := True

/-- A retained external cut rechecks through genuine weakening using
    only the original external host's token law. -/
private theorem replay {old next : Scope.{0}} (weakens : ScopeWeakening old next) (move : ScopeChange old next)
    (same : move.rename = weakeningRenaming weakens) {slot token : Nat}
    {code : Term old.total russellUniverse.{0}}
    (checked : RawTerm.code host old (.externalApply (.variable slot) token) = some code) :
    ∃ after : Term next.total russellUniverse.{0},
      RawTerm.code host next (.externalApply (.variable (slot + weakens.offset)) token) = some after ∧
      after.name = weakens.map.thenMap code.name := by
  have slots {slot : Nat} {first : Value old.total} (found : old.locals[slot]? = some first) :
      ∃ shifted, next.locals[move.rename.index slot]? = some shifted ∧ Retained move.rename.change first shifted := by
    rw [same]
    exact ⟨_, (weakens.locals slot).trans (congrArg (Option.map (Value.weaken weakens.map)) found),
      Retained.weaken weakens.map first⟩
  obtain ⟨value, accepted, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp checked)
  obtain ⟨moved, movedAt, retains⟩ :=
    (spine_rechecks kernel move True.intro (Spine.apply (.slot slot) token) slots) value accepted
  obtain ⟨_, erasedMoved, chart⟩ := coreReads.erase retains.chart (.code code) erased
  cases chart with
  | code named =>
    rw [same] at movedAt named
    exact ⟨_, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨moved, movedAt, erasedMoved⟩), named⟩

/-- The computed carrier code itself opens the genuine positive fibre.
    The external function shifts from slot zero to slot one. -/
abbrev positive := Positive.fibre candidate
abbrev positiveScope := reached.decoded candidate.code
abbrev shifted : RawTerm := .externalApply (.variable 1) 7

private theorem positive_replay :
    ∃ code : Term positiveScope.total russellUniverse.{0},
      RawTerm.code host positiveScope shifted = some code ∧
      code.name = (Russell.decodeFibrant candidate.code.name).family.projection.thenMap candidate.code.name :=
  replay (ScopeWeakening.decoded reached candidate.code) (Positive.scopeChange reached candidate.code) rfl candidate.checked

private def positiveCode := Classical.choose positive_replay
private theorem positiveChecks : RawTerm.code host positiveScope shifted = some positiveCode :=
  (Classical.choose_spec positive_replay).1
private theorem positiveName :
    positiveCode.name = (Russell.decodeFibrant candidate.code.name).family.projection.thenMap candidate.code.name :=
  (Classical.choose_spec positive_replay).2

/-- The shifted external application retains the exact old classifier
    through the positive arity projection. -/
def positiveCandidate : CodeRead host positive.opened shifted where
  code := positiveCode
  checked := positiveChecks
  index := positive.prior.thenMap candidate.index
  agrees X :=
    (congrArg ((positive.opened.chart X).thenMap) positiveName).trans
      ((congrArg (fun map => map.thenMap candidate.code.name) (positive.chart_prior X)).trans
        (congrArg (positive.prior.map X).thenMap (candidate.agrees X)))

theorem positive_present : positiveCandidate.index ∈ indexCandidates positive.opened.generated :=
  positive_index candidate candidate_present

private abbrev outerDomain := units positiveScope.base
private abbrev externalScope := positiveScope.underExternal outerDomain
abbrev opened := positive.opened.externalBinder outerDomain

private def externalMove : ScopeChange positiveScope externalScope where
  base := outerDomain.family.projection
  rename := weakeningRenaming (ScopeWeakening.external positiveScope outerDomain)
  parameters := Map.equal_of_apply_eq fun point => (outerDomain.family.reindexFamilyMap positiveScope.parameters).over point

private theorem external_replay :
    ∃ code : Term externalScope.total russellUniverse.{0},
      RawTerm.code host externalScope shifted = some code ∧
      code.name = (outerDomain.reindex positiveScope.parameters).family.projection.thenMap positiveCode.name :=
  replay (ScopeWeakening.external positiveScope outerDomain) externalMove rfl positiveChecks

private def externalCode := Classical.choose external_replay
private theorem externalChecks : RawTerm.code host externalScope shifted = some externalCode :=
  (Classical.choose_spec external_replay).1
private theorem externalName :
    externalCode.name = (outerDomain.reindex positiveScope.parameters).family.projection.thenMap positiveCode.name :=
  (Classical.choose_spec external_replay).2

/-- Opening the next written external binder leaves the shifted program
    in its original slot and retains its actual carrier classifier. -/
def terminalCandidate : CodeRead host opened shifted where
  code := externalCode
  checked := externalChecks
  index := (oldInput positive.opened.parameter outerDomain).thenMap positiveCandidate.index
  agrees X :=
    (congrArg (opened.chart X).thenMap externalName).trans
      ((congrArg (fun map => map.thenMap positiveCode.name) (positive.opened.external_chart_old outerDomain X)).trans
        (congrArg ((oldInput positive.opened.parameter outerDomain).map X).thenMap (positiveCandidate.agrees X)))

theorem terminal_present : terminalCandidate.index ∈ indexCandidates opened.generated :=
  external_index outerDomain positive_present

/-- A computed positive domain, followed by an ordinary external
    binder and a code identity between the actual shifted computations. -/
def declaration : RawType :=
  .positiveProduct operand (.externalProduct 8 (.codeIdentity shifted shifted))

private abbrev terminalRecipe :=
  SignatureKaposiKovacsDisplayedProductRecursion.Recipe.identity terminalCandidate.checked terminalCandidate.checked

private abbrev externalRecipe :=
  SignatureKaposiKovacsDisplayedProductRecursion.Recipe.external
    (token := 8) (show host.external.type positiveScope.base 8 = some outerDomain from rfl) terminalRecipe

private abbrev recipe :=
  SignatureKaposiKovacsDisplayedProductRecursion.Recipe.positive candidate.checked externalRecipe

private abbrev choices := queries host old

theorem original_checks : (RawType.elaborate host reached declaration).isSome :=
  Option.isSome_of_eq_some recipe.source_replay

theorem covered : SignatureNativeIndexedCodeLineRecipeSearch.Coverage choices recipe site :=
  SignatureNativeIndexedCodeLineRecipeSearch.Coverage.underIndexed choices candidate candidate_present
    (.external (SignatureNativeIndexedCodeLineRecipeSearch.Coverage.ofIndices
      choices terminalCandidate terminalCandidate terminal_present terminal_present))

theorem recipe_compiles :
    (SignatureNativeIndexedCodeLineRecipeSearch.compile choices site declaration).isSome :=
  SignatureNativeIndexedCodeLineRecipeSearch.compile_complete choices covered

private abbrev conversions : ConversionReplay host.identity host.identity := SignatureNativeRecursiveReplayExample.conversions
variable (applications : ApplicationReads host host Admitted)
private abbrev driver := native (B := base) conversions kernel applications fun _ => True.intro

private theorem ordinary_lower_missing :
    SignatureNativeMixedRecipeCompiler.lower choices recipe site = none := by
  simp only [recipe, externalRecipe, terminalRecipe, SignatureNativeMixedRecipeCompiler.lower]
  cases choices.positive site candidate.checked <;> rfl

private theorem ordinary_compile_none {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}}
    {host : SignatureKaposiKovacsSyntax.Host.{0}} (atSite : Site P.paths scope) (queries : Queries host P)
    {written : RawType} {formed : TypeForm scope.total} (recipe : Recipe host scope written formed)
    (missing : SignatureNativeMixedRecipeCompiler.lower queries recipe atSite = none) :
    SignatureNativeMixedRecipeCompiler.compile queries atSite written = none := by
  unfold SignatureNativeMixedRecipeCompiler.compile
  split
  · rfl
  · rename_i selected checks
    have equal := Option.some.inj (checks.symm.trans recipe.source_replay)
    subst selected
    dsimp only
    rw [Recipe.ofDerives_replay recipe, missing]
    rfl

private theorem ordinary_missing :
    SignatureNativeMixedRecipeCompiler.compile choices site declaration = none :=
  ordinary_compile_none site choices recipe ordinary_lower_missing

private theorem mixed_lower_missing :
    SignatureNativeMixedIndexSearch.lower choices recipe site = none := by
  simp only [recipe, externalRecipe, terminalRecipe, SignatureNativeMixedIndexSearch.lower]
  exact List.findSome?_eq_none_iff.mpr fun _ _ => rfl

private theorem mixed_compile_none {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}}
    {host : SignatureKaposiKovacsSyntax.Host.{0}} (atSite : Site P.paths scope) (queries : Queries host P)
    {written : RawType} {formed : TypeForm scope.total} (recipe : Recipe host scope written formed)
    (missing : SignatureNativeMixedIndexSearch.lower queries recipe atSite = none) :
    SignatureNativeMixedIndexSearch.compile queries atSite written = none := by
  unfold SignatureNativeMixedIndexSearch.compile
  rw [Option.attach_eq_some _ ⟨formed, recipe.source_replay⟩, Option.bind_some]
  dsimp only
  rw [Recipe.ofDerives_replay recipe, missing]
  rfl

private theorem mixed_missing :
    SignatureNativeMixedIndexSearch.compile choices site declaration = none :=
  mixed_compile_none site choices recipe mixed_lower_missing

private abbrev tableChoices := SignatureNativeAutomaticPointQueries.choices base host

private theorem retained_lower_missing :
    SignatureNativeScopedNamedProduct.lower tableChoices conversions kernel applications recipe state = none := by
  simp only [recipe, SignatureNativeScopedNamedProduct.lower, SignatureNativeScopedNamedProduct.lowerWith,
    dite_eq_left True.intro]
  refine List.findSome?_eq_none_iff.mpr fun chosen _ => ?_
  simp only [externalRecipe, terminalRecipe]
  rfl

private theorem retained_compile_none {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}}
    {atSite : Site P.paths scope} (state : State host atSite)
    {written : RawType} {formed : TypeForm scope.total} (recipe : Recipe host scope written formed)
    (missing : SignatureNativeScopedNamedProduct.lower (SignatureNativeAutomaticPointQueries.choices B host)
      conversions kernel applications recipe state = none) :
    SignatureNativeScopedNamedProduct.compile (SignatureNativeAutomaticPointQueries.choices B host)
      conversions kernel applications state written = none := by
  unfold SignatureNativeScopedNamedProduct.compile SignatureNativeScopedNamedProduct.compileWith
  rw [Option.attach_eq_some _ ⟨formed, recipe.source_replay⟩, Option.bind_some]
  dsimp only
  rw [Recipe.ofDerives_replay recipe]
  change (SignatureNativeScopedNamedProduct.lower (SignatureNativeAutomaticPointQueries.choices B host)
    conversions kernel applications recipe state).map _ = _
  rw [missing]
  rfl

private theorem retained_missing :
    SignatureNativeScopedNamedProduct.compile tableChoices conversions kernel applications state declaration = none :=
  retained_compile_none applications state recipe (retained_lower_missing applications)

/-- The default product head uses the new indexed recipe branch on
    these original nested binders. Its preceding branches all miss. -/
theorem indexed_head {selected : SignatureNativeMixedRecipeCompiler.Checked (host := host) site declaration}
    (source : SignatureNativeIndexedCodeLineRecipeSearch.compile choices site declaration = some selected) :
    readHead (driver applications) state declaration = some (.lowered selected) := by
  have ordinaryAt : SignatureNativeMixedRecipeCompiler.compile
      ((resolver tableChoices conversions kernel applications (fun _ => True.intro)).queries state) site declaration = none :=
    ordinary_missing
  have mixedAt := mixed_missing
  have legacyAt := retained_missing applications
  have indexedAt := source
  unfold declaration at ordinaryAt mixedAt legacyAt indexedAt
  simp only [declaration, readHead, ordinaryAt, mixedAt, legacyAt, indexedAt, Option.map_none, Option.orElse_none]
  rfl

theorem native_product : (readHead (driver applications) state declaration).isSome := by
  obtain ⟨selected, source⟩ := Option.isSome_iff_exists.mp recipe_compiles
  exact Option.isSome_of_eq_some (indexed_head applications source)

/-- The default compiler installs the whole original mixed product and
    checks the following universe at its actual installed bound scope. -/
theorem native_compiles :
    ∃ result, compile (driver applications) site state [declaration, .typeUniverse] = some result ∧
      checkSignature host reached [declaration, .typeUniverse] = some result.finalScope := by
  obtain ⟨head, read⟩ := Option.isSome_iff_exists.mp (native_product applications)
  have selected : (compile (driver applications) site state [declaration, .typeUniverse]).isSome := by
    rw [compile_after_head (driver applications) state read [.typeUniverse]]
    rfl
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp selected
  exact ⟨result, found, accepted (driver applications) result⟩

end
end NatCubical.Glue.Sections.SignatureNativeIndexedMixedBinderExample
