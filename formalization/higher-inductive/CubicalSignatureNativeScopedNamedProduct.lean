import CubicalSignatureNativeRawMemberSlotIdentityCompiler
import CubicalSignatureNativePositiveBinderDomains
import CubicalSignatureNativePositiveBinderMembers
import CubicalSignatureNativePositiveSlotSupport

namespace NatCubical.Glue.Sections.SignatureNativeScopedNamedProduct

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeMixedRecipeCompiler (Checked Leaf Lowered NamedIdentity Positive)
open SignatureNativeRawMemberSlotIdentityCompiler (State readMemberAtState readNamedLine)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

def terminalData {first last : RawTerm} (read : SignatureNativeRawNamedCodeIdentity.Checked host site first last) :
    NamedIdentity site read.header where
  lower := read.lower.tree.evaluate.action
  upper := read.upper.tree.evaluate.action
  terminal := read.terminal
  terminal_old := rfl
  motion := read.motion
  named := read.named
  matching := read.matching
  kan := SignatureNativePrefixCodeLineKanRealignment.repairs P _ _ read.matching

/-- The original checker determines both code reads of a written line. -/
theorem sameHeader {first last : RawTerm} (before after : Header host scope first last) : before = after := by
  rcases before with ⟨low, high, lowAt, highAt⟩
  rcases after with ⟨left, right, leftAt, rightAt⟩
  cases Option.some.inj (lowAt.symm.trans leftAt)
  cases Option.some.inj (highAt.symm.trans rightAt)
  rfl

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (choices : Choices B host) (converts : ConversionReplay host.identity host.identity)
  (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)

def underExternal {domain : Fibrant.{u+1,u} scope.base} (state : State host site)
    (admitted : Admits domain.family.projection) : State host (site.externalBinder domain) :=
  let opened := state.guardEvidence.underExternal converts external applications domain admitted
  ⟨opened.codes, opened.members, opened.supported, opened.functions, opened.positives, opened.spines,
    opened.decodedSpines, opened.codePathSpines⟩

/-- Keep the complete reached state on the actual arity of the chosen
    positive opening. Older sources move one lexical position. -/
def underPositive {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (state : State host site) (binder : Positive host site source code) (admitted : Admits (Map.identityMap scope.base)) :
    State host binder.opened where
  codes := state.codes.openPositive binder
  members := SignatureNativePositiveBinderMembers.slots converts external applications admitted binder state.members
  certificates := state.certificates.map (SignatureNativePositiveSlotSupport.supported binder state.codes)
  externalCodes := SignatureNativeFreshExternalUniverseTape.CertifiedExternalFunctions.positiveBinder
    converts external applications binder admitted state.externalCodes
  positiveCodes := state.positiveCodes.positiveBinder binder
  universeSpines := state.universeSpines.positiveBinder binder
  decodedSpines := state.decodedSpines.positiveBinder binder
  codePathSpines := state.codePathSpines.positiveBinder binder

/-- The ordinary reached-state reader returns the original proof line
    as the new relative local. -/
theorem read_relative_zero (state : State host site) {annotation first last : RawTerm}
    (domain : CodeRead host site annotation) (a : Endpoint domain first) (b : Endpoint domain last)
    (admitted : Admits (Map.identityMap scope.base)) :
    readMemberAtState choices converts external applications
      (underPositive converts external applications state (.relative domain a b) admitted) (.variable 0) =
      some (SignatureNativePositiveRelativeFresh.fresh domain a b converts external applications admitted) := rfl

abbrev NamedReader (host : Host.{u}) (P : Prefix B) :=
  ∀ {scope : Scope.{u}} {site : Site P.paths scope}, State host site → (first last : RawTerm) →
    Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last)

private def terminalFrom (named : NamedReader host P) (state : State host site)
    {first last : RawTerm} (header : Header host scope first last) :
    Option (NamedIdentity site header) :=
  (named state first last).map
    fun (read : SignatureNativeRawNamedCodeIdentity.Checked host site first last) =>
    sameHeader read.header header ▸ terminalData read

abbrev terminal (state : State host site) {first last : RawTerm} (header : Header host scope first last) :=
  terminalFrom (readNamedLine choices converts external applications) state header

theorem terminal_replays (state : State host site) {first last : RawTerm}
    {read : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (selected : readNamedLine choices converts external applications state first last = some read) :
    terminal choices converts external applications state read.header = some (terminalData read) := by
  change (readNamedLine choices converts external applications state first last).map _ = _
  rw [selected]
  rfl

/-- Open the original mixed products with their actual retained code
    and member tables before selecting the terminal declaration. -/
def lowerWith (named : NamedReader host P) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} → {site : Site P.paths scope} →
    (recipe : Recipe host scope written formed) → State host site → Option (Lowered recipe site)
  | _, _, _, site, .universeType _, _ => some (Lowered.finish (.universe site))
  | _, _, _, site, .decoded checked, state =>
    ((choices.binders state.codes).decoded site checked).map fun selected =>
      Lowered.finish (.decoded (selected.1.read checked) selected.2)
  | _, _, _, _, .identity (a := a) (b := b) low high, state =>
    let header := Header.mk a b low high
    (terminalFrom named state header).map fun data =>
      Lowered.finish (.namedIdentity header data)
  | _, _, _, _, .external (domain := domain) checked body, state => by
    classical
    exact if admitted : Admits domain.family.projection then
      (lowerWith named body (underExternal converts external applications state admitted)).map
        (Lowered.underExternal checked body)
    else none
  | reached, _, _, _, .positive checked body, state => by
    classical
    exact if admitted : Admits (Map.identityMap reached.base) then
      (SignatureNativePositiveBinderDomains.candidates choices converts external applications state checked).findSome? fun binder =>
        (lowerWith named body (underPositive converts external applications state binder admitted)).map
          (Lowered.underPositive checked body binder)
    else none
termination_by structural _ _ _ _ recipe _ => recipe

abbrev lower {written : RawType} {formed : TypeForm scope.total}
    (recipe : Recipe host scope written formed) (state : State host site) :=
  lowerWith choices converts external applications (readNamedLine choices converts external applications) recipe state

theorem lower_external_replays (state : State host site) {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain) {body : RawType}
    {formed : TypeForm (scope.underExternal domain).total} (recipe : Recipe host (scope.underExternal domain) body formed)
    (admitted : Admits domain.family.projection) {found : Lowered recipe (site.externalBinder domain)}
    (opened : lower choices converts external applications recipe (underExternal converts external applications state admitted) = some found) :
    lower choices converts external applications (.external selected recipe) state = some (.underExternal selected recipe found) := by
  simp only [lower, lowerWith, dite_eq_left admitted, opened, Option.map_some]

theorem lower_terminal_replays (state : State host site) {first last : RawTerm}
    {read : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (selected : readNamedLine choices converts external applications state first last = some read) :
    lower choices converts external applications (.identity read.header.lowerRead read.header.upperRead) state =
      some (Lowered.finish (.namedIdentity read.header (terminalData read))) := by
  change (terminal choices converts external applications state read.header).map _ = _
  rw [terminal_replays choices converts external applications state selected]
  rfl

/-- A successful line read lowers any checked header for the same
    original identity declaration, using uniqueness of the checker output. -/
theorem lower_terminal_available (state : State host site) {first last : RawTerm}
    (header : Header host scope first last)
    {read : SignatureNativeRawNamedCodeIdentity.Checked host site first last}
    (selected : readNamedLine choices converts external applications state first last = some read) :
    (lower choices converts external applications (.identity header.lowerRead header.upperRead) state).isSome := by
  cases sameHeader header read.header
  exact Option.isSome_of_eq_some (lower_terminal_replays choices converts external applications state selected)

def compileWith (named : NamedReader host P) (state : State host site) (written : RawType) :
    Option (Checked (host := host) site written) :=
  (RawType.elaborate host scope written).attach.bind fun selected =>
    let recipe := Recipe.ofDerives ((RawType.elaborate_iff (host := host)).mp selected.property)
    (lowerWith choices converts external applications named recipe state).map fun result => ⟨selected.val, recipe, result⟩

abbrev compile (state : State host site) (written : RawType) :=
  compileWith choices converts external applications (readNamedLine choices converts external applications) state written

theorem compileWith_replays (named : NamedReader host P) (state : State host site)
    {written : RawType} {formed : TypeForm scope.total} (recipe : Recipe host scope written formed)
    {result : Lowered recipe site} (selected : lowerWith choices converts external applications named recipe state = some result) :
    compileWith choices converts external applications named state written = some ⟨formed, recipe, result⟩ := by
  unfold compileWith
  rw [Option.attach_eq_some _ ⟨formed, recipe.source_replay⟩, Option.bind_some]
  dsimp only
  rw [Recipe.ofDerives_replay recipe, selected]
  rfl

theorem compileWith_available (named : NamedReader host P) (state : State host site)
    {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
    (selected : (lowerWith choices converts external applications named recipe state).isSome) :
    (compileWith choices converts external applications named state written).isSome := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp selected
  exact Option.isSome_of_eq_some (compileWith_replays choices converts external applications named state recipe found)

theorem lower_positive_available (state : State host site) {body : RawType} {domain : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {formed : TypeForm (scope.decoded code).total}
    (checked : RawTerm.code host scope domain = some code) (recipe : Recipe host (scope.decoded code) body formed)
    (binder : Positive host site domain code)
    (present : binder ∈ SignatureNativePositiveBinderDomains.candidates choices converts external applications state checked)
    (admitted : Admits (Map.identityMap scope.base))
    (opened : (lower choices converts external applications recipe
      (underPositive converts external applications state binder admitted)).isSome) :
    (lower choices converts external applications (.positive checked recipe) state).isSome := by
  simp only [lower, lowerWith, dite_eq_left admitted, List.findSome?_isSome_iff]
  exact ⟨binder, present, by simpa only [Option.isSome_map] using opened⟩

theorem compile_replays (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    (recipe : Recipe host scope written formed) {result : Lowered recipe site}
    (selected : lower choices converts external applications recipe state = some result) :
    compile choices converts external applications state written = some ⟨formed, recipe, result⟩ :=
  compileWith_replays choices converts external applications (readNamedLine choices converts external applications) state recipe selected

theorem compile_available (state : State host site) {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (selected : (lower choices converts external applications recipe state).isSome) :
    (compile choices converts external applications state written).isSome := by
  obtain ⟨_, lowered⟩ := Option.isSome_iff_exists.mp selected
  exact Option.isSome_of_eq_some (compile_replays choices converts external applications state recipe lowered)

end
end NatCubical.Glue.Sections.SignatureNativeScopedNamedProduct
