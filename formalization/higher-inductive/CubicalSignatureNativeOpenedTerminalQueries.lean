import CubicalSignatureNativeMixedRecipeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeOpenedTerminalQueries

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Opening Queries Lowered Leaf Index Decoded Positive lower)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)

universe u

noncomputable section
set_option maxHeartbeats 950000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {terminal : Site P.paths scope} {code : RawTerm}

section DecodedQuery

variable
  (read : CodeRead host terminal code) (body : Decoded read) (ordinary : Queries host P)

abbrev chosen : (index : Index terminal read.code) × Decoded (index.read read.checked) :=
  ⟨⟨read.index, read.agrees⟩, body⟩

/-- Supply the decoded query exactly at the already opened lexical site.
    The host independently selects the code, so its equality with the
    retained reading follows from the two successful lookups. -/
def withDecoded : Queries host P :=
  { ordinary with
    decoded := fun {reached} site {written actual} checked => by
      classical
      by_cases scopes : reached = scope
      · subst reached
        by_cases sites : site = terminal
        · subst site
          by_cases sources : written = code
          · subst written
            have codes : actual = read.code := Option.some.inj (checked.symm.trans read.checked)
            subst actual
            exact some (chosen read body)
          · exact ordinary.decoded terminal checked
        · exact ordinary.decoded site checked
      · exact ordinary.decoded site checked }

theorem decoded_reads : (withDecoded read body ordinary).decoded terminal read.checked = some (chosen read body) := by
  classical
  simp [withDecoded]

end DecodedQuery

section Opening

variable {initialScope : Scope.{u}} {initial : Site P.paths initialScope}
  {raw : RawType} {formed : TypeForm initialScope.total} {recipe : Recipe host initialScope raw formed}
  {terminalRaw : RawType} {terminalForm : TypeForm scope.total} {terminalRecipe : Recipe host scope terminalRaw terminalForm}

private abbrev PositiveQuery (host : Host.{u}) (P : Prefix B) :=
  ∀ {scope : Scope.{u}} (site : Site P.paths scope) {written code},
    RawTerm.code host scope written = some code → Option (Positive host site written code)

private def positiveReads (query : PositiveQuery host P)
    (opening : Opening host P recipe initial terminalRecipe terminal) : Prop := by
  induction opening with
  | done => exact True
  | @positive scope _ _ _ _ site checked _ picked _ _ _ _ _ _ ready =>
    exact query site checked = some picked ∧ ready
  | external _ _ _ _ ready => exact ready

/-- Only the positive-domain queries at the actual opened sites can
    need further choices. External domains are the original checks and
    the terminal decoded query is supplied independently. -/
abbrev PositiveReads (ordinary : Queries host P)
    (opening : Opening host P recipe initial terminalRecipe terminal) : Prop :=
  positiveReads ordinary.positive opening

variable (ordinary : Queries host P)

variable (leaf : Leaf host P terminalRecipe terminal)

/-- The actual structural lowering follows the given typed binder
    openings when its reached positive-domain queries return those
    same choices and the terminal query returns the checked leaf. -/
theorem lower_of_opening (opening : Opening host P recipe initial terminalRecipe terminal)
    (ready : PositiveReads ordinary opening)
    (atTerminal : lower ordinary terminalRecipe terminal = some (Lowered.finish leaf)) :
    lower ordinary recipe initial = some ⟨scope, terminalRaw, terminalForm, terminalRecipe, terminal, opening, leaf⟩ := by
  induction opening with
  | done => exact atTerminal
  | positive checked tail picked opened ih =>
    have pickedAt := ready.1
    have lowered := ih leaf ready.2 atTerminal
    simp only [lower, pickedAt, Option.bind_eq_bind, Option.bind_some, lowered] <;> rfl
  | external site checked tail opened ih =>
    have lowered := ih leaf ready atTerminal
    simp only [lower, lowered, Option.map_some] <;> rfl

end Opening
end
end NatCubical.Glue.Sections.SignatureNativeOpenedTerminalQueries
