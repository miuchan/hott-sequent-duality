import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignatureNativeRawAutomaticDomains

namespace NatCubical.Glue.Sections.SignatureNativeMixedIndexSearch

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativeMixedRecipeCompiler (Checked Decoded Identity Leaf Lowered Positive Queries)
open SignatureNativeRawAutomaticDomains (checkedDomainsAtIndices indexCandidates mem_checkedDomainsAtIndices)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private def fibre {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope written = some code) (read : CodeRead host site written) :
    Positive host site written code :=
  Option.some.inj (read.checked.symm.trans checked) ▸ Positive.fibre read

/-- Try the ordinary chosen binder first, then every compatible index
    extracted from the actual native arity. -/
def candidates (queries : Queries host P) {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope written = some code) : List (Positive host site written code) :=
  (queries.positive site checked).toList ++
    (checkedDomainsAtIndices checked (indexCandidates site.generated)).map (fibre checked)

theorem fibre_mem (queries : Queries host P) {written : RawTerm} (proof : CodeRead host site written)
    (present : proof.index ∈ indexCandidates site.generated) :
    Positive.fibre proof ∈ candidates queries proof.checked := by
  apply List.mem_append_right _
  exact List.mem_map.mpr ⟨proof, (mem_checkedDomainsAtIndices proof.checked _ proof).mpr present, rfl⟩

variable (queries : Queries host P)

/-- Backtrack when a locally valid positive binder leaves no complete
    interpretation for its actual dependent body. -/
def lower : {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    (recipe : Recipe host scope written formed) → (site : Site P.paths scope) → Option (Lowered recipe site)
  | _, _, _, .universeType _, site => some (Lowered.finish (.universe site))
  | _, _, _, .decoded source, site =>
    (queries.decoded site source).map fun picked => Lowered.finish (.decoded (picked.1.read source) picked.2)
  | _, _, _, .identity (a := a) (b := b) low high, site =>
    let header := Header.mk a b low high
    (queries.identity site header).map fun picked => Lowered.finish (.identity header picked)
  | _, _, _, .positive read tail, site =>
    (candidates (site := site) queries read).findSome? fun picked =>
      (lower tail picked.opened).map (Lowered.underPositive read tail picked)
  | _, _, _, .external (domain := domain) read tail, site =>
    (lower tail (site.externalBinder domain)).map (Lowered.underExternal read tail)
termination_by structural _ _ _ recipe _ => recipe

/-- A witness specifies successful local queries along one entire path
    of the original checked recipe. -/
inductive Coverage (queries : Queries host P) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Prop where
  | universe {scope : Scope.{u}} (site : Site P.paths scope) : Coverage queries (.universeType scope) site
  | decoded {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
      {checked : RawTerm.code host scope source = some code} (found : (queries.decoded site checked).isSome) :
      Coverage queries (.decoded checked) site
  | identity {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm} (header : Header host scope first last)
      (found : (queries.identity site header).isSome) : Coverage queries (.identity header.lowerRead header.upperRead) site
  | positive {scope : Scope.{u}} {site : Site P.paths scope} {domain body code codomain}
      {checked : RawTerm.code host scope domain = some code} {child : Recipe host (scope.decoded code) body codomain}
      (picked : Positive host site domain code) (present : picked ∈ candidates queries checked)
      (rest : Coverage queries child picked.opened) : Coverage queries (.positive checked child) site
  | external {scope : Scope.{u}} {site : Site P.paths scope} {token body domain codomain}
      {checked : host.external.type scope.base token = some domain} {child : Recipe host (scope.underExternal domain) body codomain}
      (rest : Coverage queries child (site.externalBinder domain)) : Coverage queries (.external checked child) site

theorem lower_complete {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (covered : Coverage queries recipe site) : (lower queries recipe site).isSome := by
  induction covered with
  | «universe» _ => rfl
  | decoded found => simpa only [lower, Option.isSome_map] using found
  | identity _ found => simpa only [lower, Option.isSome_map] using found
  | positive picked present _ ih =>
    rw [lower]
    exact List.findSome?_isSome_iff.mpr ⟨picked, present, by simpa only [Option.isSome_map] using ih⟩
  | external _ ih => simpa only [lower, Option.isSome_map] using ih

theorem lower_sound {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (selected : (lower queries recipe site).isSome) : Coverage queries recipe site := by
  induction recipe with
  | universeType _ => exact .universe site
  | decoded checked => exact .decoded (by simpa only [lower, Option.isSome_map] using selected)
  | identity low high =>
    exact .identity (Header.mk _ _ low high) (by simpa only [lower, Option.isSome_map] using selected)
  | positive checked child ih =>
    rw [lower] at selected
    obtain ⟨picked, present, after⟩ := List.findSome?_isSome_iff.mp selected
    exact .positive picked present (ih (site := picked.opened) (by simpa only [Option.isSome_map] using after))
  | external checked child ih =>
    exact .external (ih (site := site.externalBinder _) (by simpa only [lower, Option.isSome_map] using selected))

theorem lower_iff {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed} :
    (lower queries recipe site).isSome ↔ Coverage queries recipe site :=
  ⟨lower_sound queries, lower_complete queries⟩

/-- Read the original raw type before inspecting any native alternatives. -/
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
end NatCubical.Glue.Sections.SignatureNativeMixedIndexSearch
