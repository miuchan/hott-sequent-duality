import CubicalSignatureNativeIndexedCodeLineRecipeSearch

namespace NatCubical.Glue.Sections.SignatureNativeSemanticCodeLineSearch

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Checked Lowered Positive)
open SignatureNativeComputedEndpointIdentityReads (certify line)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- The semantic fallback uses the original checked code and an
    actual whole native classifier. A successful indexed search
    retains its original choice. -/
def infer (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) : Option (CodeRead host site source) :=
  (SignatureNativeComputedEndpointIdentityReads.infer host site source).orElse fun _ => by
    classical
    exact if available : Nonempty (CodeRead host site source) then some (Classical.choice available) else none

theorem infer_iff (source : RawTerm) :
    (infer host site source).isSome ↔ Nonempty (CodeRead host site source) := by
  unfold infer
  classical
  cases chosen : SignatureNativeComputedEndpointIdentityReads.infer host site source with
  | none =>
    rw [Option.orElse_none]
    by_cases available : Nonempty (CodeRead host site source)
    · simp [available]
    · simp [available]
  | some read => exact ⟨fun _ => ⟨read⟩, fun _ => rfl⟩

def readOperand (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) :
    Option (SignatureNativeRawComputedJInstallation.Checked host site source) :=
  (infer host site source).map certify

def readLine (host : Host.{u}) (site : Site P.paths scope) (first last : RawTerm) :
    Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) := do
  let lower ← readOperand host site first
  let upper ← readOperand host site last
  return line lower upper

theorem line_complete {first last : RawTerm} (lower : CodeRead host site first) (upper : CodeRead host site last) :
    (readLine host site first last).isSome := by
  obtain ⟨_, firstAt⟩ := Option.isSome_iff_exists.mp ((infer_iff first).mpr ⟨lower⟩)
  obtain ⟨_, lastAt⟩ := Option.isSome_iff_exists.mp ((infer_iff last).mpr ⟨upper⟩)
  simp [readLine, readOperand, firstAt, lastAt]

/-- A path through the exact original recipe, with whole classifier
    maps at the opened positive binders and the named terminal line. -/
inductive Route (host : Host.{u}) (P : Prefix B) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    Recipe host scope written formed → Site P.paths scope → Type (u+3) where
  | line {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
      (lower : CodeRead host site first) (upper : CodeRead host site last) :
      Route host P (.identity lower.checked upper.checked) site
  | positive {scope : Scope.{u}} {site : Site P.paths scope} {domain : RawTerm} {body : RawType}
      {code : Term scope.total russellUniverse.{u}} {checked : RawTerm.code host scope domain = some code}
      (picked : Positive host site domain code) {formed : TypeForm (scope.decoded code).total}
      {tail : Recipe host (scope.decoded code) body formed}
      (rest : Route host P tail picked.opened) :
      Route host P (.positive checked tail) site
  | external {scope : Scope.{u}} {site : Site P.paths scope} {token : Nat} {body : RawType}
      {domain : Fibrant.{u+1,u} scope.base} (checked : host.external.type scope.base token = some domain)
      {formed : TypeForm (scope.underExternal domain).total} {tail : Recipe host (scope.underExternal domain) body formed}
      (rest : Route host P tail (site.externalBinder domain)) :
      Route host P (.external checked tail) site

namespace Route

def underIndex {domain : RawTerm} {body : RawType} (read : CodeRead host site domain)
    {formed : TypeForm (scope.decoded read.code).total} {tail : Recipe host (scope.decoded read.code) body formed}
    (rest : Route host P tail (Positive.fibre read).opened) : Route host P (.positive read.checked tail) site :=
  .positive (.fibre read) rest

variable {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

/-- Compile the validated binders and the original pair of named
    endpoints. The same recipe determines all lexical indices. -/
def lower (route : Route host P recipe site) : Lowered recipe site := by
  induction route with
  | line first last =>
    exact .finish (.namedIdentity _ (SignatureNativeScopedNamedProduct.terminalData
      (SignatureNativeComputedEndpointIdentityReads.line (certify first) (certify last))))
  | @positive _ _ _ _ _ checked picked _ tail _ result =>
    exact .underPositive checked tail picked result
  | @external _ _ _ _ _ checked _ tail _ result =>
    exact .underExternal checked tail result

end Route

/-- Search for a complete semantic route through the actual original
    checked recipe. The fallback is classical, as the equality tests
    compare whole presheaf maps rather than finite syntax. -/
def compile (site : Site P.paths scope) (written : RawType) : Option (Checked (host := host) site written) :=
  (RawType.elaborate host scope written).attach.bind fun selected =>
    let recipe := Recipe.ofDerives ((RawType.elaborate_iff (host := host)).mp selected.property)
    by
      classical
      exact if reachable : Nonempty (Route host P recipe site) then
        some ⟨selected.val, recipe, (Classical.choice reachable).lower⟩
      else none

theorem compile_iff {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed} :
    (compile (host := host) site written).isSome ↔ Nonempty (Route host P recipe site) := by
  classical
  unfold compile
  rw [Option.attach_eq_some _ ⟨formed, recipe.source_replay⟩, Option.bind_some]
  dsimp only
  rw [Recipe.ofDerives_replay recipe]
  by_cases found : Nonempty (Route host P recipe site) <;> simp [found]

end
end NatCubical.Glue.Sections.SignatureNativeSemanticCodeLineSearch
