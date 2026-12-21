import CubicalSignatureNativeComputedEndpointIdentityReads
import CubicalSignatureNativeScopedNamedProduct

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCodeLineRecipeSearch

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativeMixedRecipeCompiler (Checked Lowered NamedIdentity Positive Queries)
open SignatureNativeMixedIndexSearch (candidates fibre_mem)
open SignatureNativeRawAutomaticDomains (indexCandidates)
open SignatureNativeComputedEndpointIdentityReads (infer infer_complete readLine readLine_replays)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private def terminal (site : Site P.paths scope) {first last : RawTerm} (header : Header host scope first last) :
    Option (NamedIdentity site header) :=
  (readLine host site first last).map fun (read : SignatureNativeRawNamedCodeIdentity.Checked host site first last) =>
    SignatureNativeScopedNamedProduct.sameHeader read.header header ▸ SignatureNativeScopedNamedProduct.terminalData read

variable (queries : Queries host P)

/-- Search the real dependent openings of an original checked recipe
    whose terminal declaration is a named code identity. The terminal
    endpoints are interpreted in the arity reached by the search. -/
def lower : {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    (recipe : Recipe host scope written formed) → (site : Site P.paths scope) → Option (Lowered recipe site)
  | _, _, _, .universeType _, _ => none
  | _, _, _, .decoded _, _ => none
  | _, _, _, .identity (a := a) (b := b) first last, site =>
    let header := Header.mk a b first last
    (terminal site header).map fun selected => Lowered.finish (.namedIdentity header selected)
  | _, _, _, .positive read tail, site =>
    (candidates (site := site) queries read).findSome? fun picked =>
      (lower tail picked.opened).map (Lowered.underPositive read tail picked)
  | _, _, _, .external (domain := domain) read tail, site =>
    (lower tail (site.externalBinder domain)).map (Lowered.underExternal read tail)
termination_by structural _ _ _ recipe _ => recipe

/-- A whole path through the written binders ending at two original
    endpoint codes classified by the reached native arity. -/
inductive Coverage (queries : Queries host P) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Prop where
  | identity {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
      (header : Header host scope first last) (firstAt : (infer host site first).isSome)
      (lastAt : (infer host site last).isSome) :
      Coverage queries (.identity header.lowerRead header.upperRead) site
  | positive {scope : Scope.{u}} {site : Site P.paths scope} {domain body code codomain}
      {checked : RawTerm.code host scope domain = some code} {child : Recipe host (scope.decoded code) body codomain}
      (picked : Positive host site domain code) (present : picked ∈ candidates queries checked)
      (rest : Coverage queries child picked.opened) : Coverage queries (.positive checked child) site
  | external {scope : Scope.{u}} {site : Site P.paths scope} {token body domain codomain}
      {checked : host.external.type scope.base token = some domain} {child : Recipe host (scope.underExternal domain) body codomain}
      (rest : Coverage queries child (site.externalBinder domain)) : Coverage queries (.external checked child) site

theorem Coverage.ofIndices {first last : RawTerm} (firstRead : CodeRead host site first) (lastRead : CodeRead host site last)
    (firstAt : firstRead.index ∈ indexCandidates site.generated) (lastAt : lastRead.index ∈ indexCandidates site.generated) :
    Coverage queries (.identity firstRead.checked lastRead.checked) site :=
  .identity ⟨firstRead.code, lastRead.code, firstRead.checked, lastRead.checked⟩
    (infer_complete host site firstRead firstAt) (infer_complete host site lastRead lastAt)

theorem Coverage.underIndexed {domain : RawTerm} {body : RawType} (read : CodeRead host site domain)
    (present : read.index ∈ indexCandidates site.generated)
    {formed : TypeForm (scope.decoded read.code).total} {child : Recipe host (scope.decoded read.code) body formed}
    (rest : Coverage queries child (Positive.fibre read).opened) : Coverage queries (.positive read.checked child) site :=
  .positive (.fibre read) (fibre_mem queries read present) rest

private theorem terminal_complete {first last : RawTerm} (header : Header host scope first last)
    (firstAt : (infer host site first).isSome) (lastAt : (infer host site last).isSome) :
    (terminal site header).isSome := by
  obtain ⟨a, firstAt⟩ := Option.isSome_iff_exists.mp firstAt
  obtain ⟨b, lastAt⟩ := Option.isSome_iff_exists.mp lastAt
  unfold terminal
  rw [readLine_replays firstAt lastAt]
  rfl

theorem lower_complete {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (covered : Coverage queries recipe site) : (lower queries recipe site).isSome := by
  induction covered with
  | identity header firstAt lastAt => simpa only [lower, Option.isSome_map] using terminal_complete header firstAt lastAt
  | positive picked present _ ih =>
    rw [lower]
    exact List.findSome?_isSome_iff.mpr ⟨picked, present, by simpa only [Option.isSome_map] using ih⟩
  | external _ ih => simpa only [lower, Option.isSome_map] using ih

theorem lower_sound {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (selected : (lower queries recipe site).isSome) : Coverage queries recipe site := by
  induction recipe with
  | universeType _ => exact (by simp [lower] at selected)
  | decoded _ => exact (by simp [lower] at selected)
  | @identity reached first last a b lo hi =>
    have someLine : (readLine host site first last).isSome := by
      simpa only [lower, terminal, Option.isSome_map] using selected
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp someLine
    unfold readLine SignatureNativeComputedEndpointIdentityReads.readOperand at found
    obtain ⟨left, leftAt, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨right, rightAt, _⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨loRead, loAt, _⟩ := Option.map_eq_some_iff.mp leftAt
    obtain ⟨hiRead, hiAt, _⟩ := Option.map_eq_some_iff.mp rightAt
    exact .identity (Header.mk _ _ lo hi) (Option.isSome_of_eq_some loAt) (Option.isSome_of_eq_some hiAt)
  | positive checked child ih =>
    rw [lower] at selected
    obtain ⟨picked, present, after⟩ := List.findSome?_isSome_iff.mp selected
    exact .positive picked present (ih (site := picked.opened) (by simpa only [Option.isSome_map] using after))
  | external checked child ih =>
    exact .external (ih (site := site.externalBinder _) (by simpa only [lower, Option.isSome_map] using selected))

theorem lower_iff {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed} :
    (lower queries recipe site).isSome ↔ Coverage queries recipe site :=
  ⟨lower_sound queries, lower_complete queries⟩

/-- Use the original checker and retain the checked recipe selected by it. -/
def compile (site : Site P.paths scope) (written : RawType) : Option (Checked (host := host) site written) :=
  (RawType.elaborate host scope written).attach.bind fun selected =>
    let recipe := Recipe.ofDerives ((RawType.elaborate_iff (host := host)).mp selected.property)
    (lower queries recipe site).map fun result => ⟨selected.val, recipe, result⟩

theorem compile_complete {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (covered : Coverage queries recipe site) : (compile queries site written).isSome := by
  unfold compile
  rw [Option.attach_eq_some _ ⟨formed, recipe.source_replay⟩, Option.bind_some]
  dsimp only
  rw [Recipe.ofDerives_replay recipe, Option.isSome_map]
  exact lower_complete queries covered

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCodeLineRecipeSearch
