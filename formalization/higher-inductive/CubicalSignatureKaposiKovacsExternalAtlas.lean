import CubicalSignatureKaposiKovacsConstructorBoundaryBridge
import CubicalSignatureUnifiedHeadNames

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsExternalAtlas

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope)
open PrincipalMatching PrincipalMatching.DecodedConstructors

universe u m

noncomputable section

section External

variable (host : Host.{u}) {B X : Context.{u}} (chart : Map B X) (domain : Fibrant.{u+1,u} X)

/-- A name is checked in the caller's external base against precisely
    the domain pulled back from this branch's written binder. -/
inductive ArgumentRead (token : Nat) : Argument (domain.reindex chart) → Prop where
  | checked {actual : Fibrant.{u+1,u} B} (argument : Argument actual)
      (found : host.external.term B token = some ⟨actual, argument⟩)
      (fits : actual = domain.reindex chart) :
      ArgumentRead token (fits ▸ argument)

private def readArgument (token : Nat) : Option (Argument (domain.reindex chart)) := by
  classical
  exact (host.external.term B token).bind fun ⟨actual, argument⟩ =>
    if fits : actual = domain.reindex chart then some (fits ▸ argument) else none

theorem argumentRead_exact {token : Nat} {argument : Argument (domain.reindex chart)} :
    ArgumentRead host chart domain token argument ↔ readArgument host chart domain token = some argument := by
  classical
  constructor
  · intro checked
    cases checked with
    | checked actual found fits =>
      unfold readArgument
      rw [found, Option.bind_some]
      exact dite_eq_left fits
  · intro accepted
    unfold readArgument at accepted
    obtain ⟨⟨actual, read⟩, found, picked⟩ := Option.bind_eq_some_iff.mp accepted
    change (if fits : actual = domain.reindex chart then some (fits ▸ read) else none) = some argument at picked
    by_cases fits : actual = domain.reindex chart
    · rw [dite_eq_left fits] at picked
      cases Option.some.inj picked
      exact .checked read found fits
    · rw [dite_eq_right fits] at picked
      cases picked

private abbrev NamedToken := { token : Nat // (readArgument host chart domain token).isSome }

private def tokenSection (tag : NamedToken host chart domain) : Argument (domain.reindex chart) :=
  (readArgument host chart domain tag.val).get tag.property

private def namedSections : Setoid (NamedToken host chart domain) where
  r left right := (tokenSection host chart domain left).term.name = (tokenSection host chart domain right).term.name
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun left right => left.trans right⟩

/-- The branch set is small because it is a quotient of checked token
    numbers. Aliases of the same named section select one branch. -/
abbrev Branch := ULift.{m,0} (Quotient (namedSections host chart domain))

def sectionName (branch : Branch.{u,m} host chart domain) : Map B (domain.reindex chart).family.total :=
  Quotient.lift (fun tag => (tokenSection host chart domain tag).term.name) (fun _ _ same => same) branch.down

theorem sectionName_injective {first next : Branch.{u,m} host chart domain}
    (same : sectionName host chart domain first = sectionName host chart domain next) : first = next := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  apply congrArg ULift.up
  revert same
  refine Quotient.inductionOn₂ first next ?_
  intro left right same
  exact Quotient.sound same

theorem sectionName_over (branch : Branch.{u,m} host chart domain) :
    ∀ {d} (point : B.At d),
      (domain.reindex chart).family.projection.apply ((sectionName host chart domain branch).apply point) = point := by
  obtain ⟨branch⟩ := branch
  refine Quotient.inductionOn branch ?_
  intro token point
  exact (tokenSection host chart domain token).over point

/-- Actual substitution in the original extended external parameter
    context, obtained with the Cartesian comparison, not a fresh read. -/
def branchChart (branch : Branch.{u,m} host chart domain) : Map B domain.family.total :=
  (sectionName host chart domain branch).thenMap (domain.family.reindexFamilyMap chart).value

theorem branchChart_over (branch : Branch.{u,m} host chart domain) :
    (branchChart host chart domain branch).thenMap domain.family.projection = chart := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((domain.family.reindexFamilyMap chart).over ((sectionName host chart domain branch).apply point)).trans
    (congrArg chart.apply (sectionName_over host chart domain branch point))

/-- The branch reader names an original argument section, with its
    actual external typing witness and no fresh choices of inhabitants. -/
def branchNames : HeadResolution.Names (Branch.{u,m} host chart domain) where
  read token := by
    classical
    exact if found : (readArgument host chart domain token).isSome then
      some ⟨Quotient.mk (namedSections host chart domain) ⟨token, found⟩⟩
    else none
  denotes token branch :=
    ∃ argument, ArgumentRead host chart domain token argument ∧ argument.term.name = sectionName host chart domain branch
  exact_read token branch := by
    classical
    by_cases found : (readArgument host chart domain token).isSome
    · rw [dite_eq_left found]
      constructor
      · intro selected
        cases Option.some.inj selected
        exact ⟨tokenSection host chart domain ⟨token, found⟩,
          (argumentRead_exact host chart domain).mpr (Option.some_get found).symm, rfl⟩
      · rintro ⟨argument, read, same⟩
        have chosen := Option.get_of_eq_some found ((argumentRead_exact host chart domain).mp read)
        apply congrArg some
        apply sectionName_injective host chart domain
        exact (congrArg (fun (value : Argument (domain.reindex chart)) => value.term.name) chosen).trans same
    · rw [dite_eq_right found]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨argument, read, _⟩
        exact (found (Option.isSome_of_eq_some ((argumentRead_exact host chart domain).mp read))).elim

/-- Every generated branch has a real host name, even when the external
    type itself has other sections which the host never names. -/
theorem branch_has_tag (branch : Branch.{u,m} host chart domain) :
    ∃ token, (branchNames host chart domain).denotes token branch := by
  obtain ⟨branch⟩ := branch
  refine Quotient.inductionOn branch ?_
  intro tag
  exact ⟨tag.val, tokenSection host chart domain tag,
    (argumentRead_exact host chart domain).mpr (Option.some_get tag.property).symm, rfl⟩

theorem covers_section (argument : Argument (domain.reindex chart)) :
    (∃ branch : Branch.{u,m} host chart domain, sectionName host chart domain branch = argument.term.name) ↔
      ∃ token selected, ArgumentRead host chart domain token selected ∧ selected.term.name = argument.term.name := by
  constructor
  · rintro ⟨branch, same⟩
    obtain ⟨token, actual, checked, named⟩ := branch_has_tag host chart domain branch
    exact ⟨token, actual, checked, named.trans same⟩
  · rintro ⟨token, selected, checked, same⟩
    let accepted := (argumentRead_exact host chart domain).mp checked
    let good := Option.isSome_of_eq_some accepted
    refine ⟨⟨Quotient.mk (namedSections host chart domain) ⟨token, good⟩⟩, ?_⟩
    exact (congrArg (fun (value : Argument (domain.reindex chart)) => value.term.name)
      (Option.get_of_eq_some good accepted)).trans same

end External

section Recipe

open SignatureKaposiKovacsSyntax (RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)

variable {host : Host.{u}} {B : Context.{u}}

/-- Use the same host reader for the named symbolic branch table. -/
def namedBranches {X : Context.{u}} (chart : Map B X) (domain : Fibrant.{u+1,u} X) :
    Names (ULift.{m,0} Nat) (Branch.{u,m} host chart domain) where
  denotes token branch := (branchNames host chart domain).denotes token.down branch
  lookup token := (branchNames host chart domain).read token.down
  exact token branch := (branchNames host chart domain).exact_read token.down branch

/-- External choices in an arbitrary actual checked recipe. Positive
    binders retain their input and consume no external name. -/
def Choices : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total},
    Recipe host scope written type → Map B scope.base → Type m
  | _, _, _, .universeType _, _ => PUnit
  | _, _, _, .decoded _, _ => PUnit
  | _, _, _, .identity _ _, _ => PUnit
  | _, _, _, .positive _ tail, chart => Choices tail chart
  | _, _, _, .external (domain := domain) _ tail, chart =>
    (branch : Branch.{u,m} host chart domain) × Choices tail (branchChart host chart domain branch)

/-- Read the actual external names, using the chart obtained from
    each previous checked external value. -/
def readChoice : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base),
    List Nat → Option (Choices.{u,m} recipe chart)
  | _, _, _, .universeType _, _, [] => some PUnit.unit
  | _, _, _, .universeType _, _, _ :: _ => none
  | _, _, _, .decoded _, _, [] => some PUnit.unit
  | _, _, _, .decoded _, _, _ :: _ => none
  | _, _, _, .identity _ _, _, [] => some PUnit.unit
  | _, _, _, .identity _ _, _, _ :: _ => none
  | _, _, _, .positive _ tail, chart, tokens => readChoice tail chart tokens
  | _, _, _, .external _ _, _, [] => none
  | _, _, _, .external (domain := domain) _ tail, chart, token :: rest =>
    ((branchNames host chart domain).read token).bind fun branch =>
      (readChoice tail (branchChart host chart domain branch) rest).map (Sigma.mk branch)

/-- Independently checked names at every actual external binder. The
    terminal branch requires exact exhaustion of the name list. -/
def ReadsChoice : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base),
    List Nat → Choices.{u,m} recipe chart → Prop
  | _, _, _, .universeType _, _, raw, _ => raw = []
  | _, _, _, .decoded _, _, raw, _ => raw = []
  | _, _, _, .identity _ _, _, raw, _ => raw = []
  | _, _, _, .positive _ tail, chart, raw, choice => ReadsChoice tail chart raw choice
  | _, _, _, .external _ _, _, [], _ => False
  | _, _, _, .external (domain := domain) _ tail, chart, token :: rest, choice =>
    let selected : (branch : Branch.{u,m} host chart domain) × Choices tail (branchChart host chart domain branch) := choice
    (branchNames host chart domain).denotes token selected.1 ∧
      ReadsChoice tail (branchChart host chart domain selected.1) rest selected.2

theorem readChoice_exact {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base)
    (tokens : List Nat) (choice : Choices.{u,m} recipe chart) :
    readChoice recipe chart tokens = some choice ↔ ReadsChoice recipe chart tokens choice := by
  induction recipe generalizing tokens with
  | universeType | decoded | identity =>
    cases tokens <;> cases choice <;> simp [readChoice, ReadsChoice]
  | positive _ _ ih => exact ih chart tokens choice
  | @external _ _ _ domain _ _ tail ih =>
    cases tokens with
    | nil => simp [readChoice, ReadsChoice]
    | cons token rest =>
      obtain ⟨branch, continuation⟩ := choice
      rw [readChoice]
      change _ ↔ (branchNames host chart domain).denotes token branch ∧
        ReadsChoice tail (branchChart host chart domain branch) rest continuation
      constructor
      · intro success
        obtain ⟨readBranch, found, later⟩ := Option.bind_eq_some_iff.mp success
        obtain ⟨next, seen, same⟩ := Option.map_eq_some_iff.mp later
        cases same
        exact ⟨((branchNames host chart domain).exact_read token _).mp found, (ih _ _ _).mp seen⟩
      · rintro ⟨found, seen⟩
        exact Option.bind_eq_some_iff.mpr ⟨branch, ((branchNames host chart domain).exact_read token branch).mpr found,
          Option.map_eq_some_iff.mpr ⟨continuation, (ih _ _ _).mpr seen, rfl⟩⟩

theorem choice_has_tags {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base) (choice : Choices.{u,m} recipe chart) :
    ∃ tokens, ReadsChoice recipe chart tokens choice := by
  induction recipe with
  | universeType | decoded | identity => exact ⟨[], rfl⟩
  | positive _ _ ih => exact ih chart choice
  | @external _ _ _ domain _ _ _ ih =>
    obtain ⟨branch, rest⟩ := choice
    obtain ⟨first, named⟩ := branch_has_tag host chart domain branch
    obtain ⟨tokens, later⟩ := ih (branchChart host chart domain branch) rest
    exact ⟨first :: tokens, named, later⟩

theorem readChoice_rejects {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base) (tokens : List Nat) :
    readChoice.{u,m} recipe chart tokens = none ↔ ∀ choice : Choices.{u,m} recipe chart, ¬ ReadsChoice recipe chart tokens choice := by
  constructor
  · intro refused choice found
    have impossible := (readChoice_exact recipe chart tokens choice).mpr found
    rw [refused] at impossible
    cases impossible
  · intro noChoice
    cases found : readChoice.{u,m} recipe chart tokens with
    | none => rfl
    | some choice => exact (noChoice choice ((readChoice_exact recipe chart tokens choice).mp found)).elim

/-- The actual terminal native result and the exact accumulated
    external chart of a selected branch. -/
structure Terminal (host : Host.{u}) (B : Context.{u}) where
  scope : Scope.{u}
  type : TypeForm scope.total
  written : RawType
  recipe : Recipe host scope written type
  chart : Map B scope.base

def terminalAt : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base),
    Choices.{u,m} recipe chart → Terminal host B
  | _, _, _, .universeType scope, chart, _ => ⟨scope, .universeType, .typeUniverse, .universeType scope, chart⟩
  | scope, _, _, .decoded read, chart, _ => ⟨scope, .decoded _, .decode _, .decoded read, chart⟩
  | scope, _, _, .identity first next, chart, _ => ⟨scope, .codeIdentity _ _, .codeIdentity _ _, .identity first next, chart⟩
  | _, _, _, .positive _ tail, chart, picked => terminalAt tail chart picked
  | _, _, _, .external (domain := domain) _ tail, chart, choice =>
    let selected : (branch : Branch.{u,m} host chart domain) × Choices tail (branchChart host chart domain branch) := choice
    terminalAt tail (branchChart host chart domain selected.1) selected.2

def terminalProjection : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base)
    (choice : Choices.{u,m} recipe chart), Map (terminalAt recipe chart choice).scope.base scope.base
  | scope, _, _, .universeType _, _, _ => Map.identityMap scope.base
  | scope, _, _, .decoded _, _, _ => Map.identityMap scope.base
  | scope, _, _, .identity _ _, _, _ => Map.identityMap scope.base
  | _, _, _, .positive _ tail, chart, choice => terminalProjection tail chart choice
  | _, _, _, .external (domain := domain) _ tail, chart, choice =>
    let selected : (branch : Branch.{u,m} host chart domain) × Choices tail (branchChart host chart domain branch) := choice
    (terminalProjection tail (branchChart host chart domain selected.1) selected.2).thenMap domain.family.projection

theorem terminal_over {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (chart : Map B scope.base) (choice : Choices.{u,m} recipe chart) :
    (terminalAt recipe chart choice).chart.thenMap (terminalProjection recipe chart choice) = chart := by
  induction recipe with
  | universeType | decoded | identity => exact Map.equal_of_apply_eq fun _ => rfl
  | positive _ _ ih => exact ih chart choice
  | @external _ _ _ domain _ _ tail ih =>
    obtain ⟨branch, selected⟩ := choice
    let moved := branchChart host chart domain branch
    change (((terminalAt tail moved selected).chart.thenMap (terminalProjection tail moved selected)).thenMap
      domain.family.projection) = chart
    exact (congrArg (fun map => map.thenMap domain.family.projection) (ih moved selected)).trans
      (branchChart_over host chart domain branch)

end Recipe

section Symbolic

open SignatureKaposiKovacsSyntax (RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsConstructorBoundaryBridge (Result)
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler (Alignment ExternalReader Written)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CellType CodeRef ConstructorType)

variable {host : Host.{u}} {B : Context.{u}} {SortLabel VarLabel : Type m}

set_option genSizeOf false in
/-- The host supplies the ordinary slot/result profiles. Every external
    index and its reader are generated from the checked external branch. -/
inductive Profiles : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total},
    Recipe host scope written type → Map B scope.base → Type m → Type (max (u+2) (m+1)) where
  | result {scope : Scope.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
      {read : RawTerm.code host scope source = some code} {chart : Map B scope.base} {slots : Type m}
      {classify : Nat → Option (CodeRef SortLabel VarLabel)} {cell : CellType SortLabel VarLabel RawTerm}
      (names : Names VarLabel slots) (checked : Result host scope classify source code cell) :
      Profiles (Recipe.decoded read) chart slots
  | positive {scope : Scope.{u}} {source : RawTerm} {body : RawType} {code : Term scope.total russellUniverse.{u}}
      {read : RawTerm.code host scope source = some code} {codomain : TypeForm (scope.decoded code).total}
      {tail : Recipe host (scope.decoded code) body codomain} {chart : Map B scope.base} {slots : Type m}
      {classify : Nat → Option (CodeRef SortLabel VarLabel)} {cell : CellType SortLabel VarLabel RawTerm}
      (names : Names VarLabel slots) (checked : Result host scope classify source code cell)
      (branches : Profiles tail chart (slots ⊕ PUnit.{m+1})) :
      Profiles (Recipe.positive read tail) chart slots
  | external {scope : Scope.{u}} {token : Nat} {body : RawType} {domain : Fibrant.{u+1,u} scope.base}
      {read : host.external.type scope.base token = some domain} {codomain : TypeForm (scope.underExternal domain).total}
      {tail : Recipe host (scope.underExternal domain) body codomain} {chart : Map B scope.base} {slots : Type m}
      (branches : ∀ branch : Branch.{u,m} host chart domain,
        Profiles tail (branchChart host chart domain branch) slots) :
      Profiles (Recipe.external read tail) chart slots

namespace Profiles

def constructorType : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    {recipe : Recipe host scope written type} {chart : Map B scope.base} {slots : Type m},
    Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart slots →
      ConstructorType SortLabel VarLabel (ULift.{m,0} Nat) RawTerm slots
  | _, _, _, _, _, _, .result (cell := cell) names _ => .result names cell
  | _, _, _, _, _, _, .positive (cell := cell) names _ tail =>
    .product PUnit names (fun _ => cell) (constructorType tail)
  | _, _, _, _, chart, _, .external (domain := domain) branches =>
    .external _ (namedBranches (host := host) chart domain) (fun branch => constructorType (branches branch))
termination_by structural _ _ _ _ _ _ profiles => profiles

def encodeChoice : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    {recipe : Recipe host scope written type} {chart : Map B scope.base} {slots : Type m}
    (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart slots),
    Choices.{u,m} recipe chart → profiles.constructorType.generate.Choice
  | _, _, _, _, _, _, .result _ _, choice => choice
  | _, _, _, _, _, _, .positive _ _ tail, choice => encodeChoice tail choice
  | _, _, _, _, chart, _, .external (domain := domain) (tail := recipe) branches, choice =>
    let chosen : (branch : Branch.{u,m} host chart domain) × Choices recipe (branchChart host chart domain branch) := choice
    ⟨chosen.1, encodeChoice (branches chosen.1) chosen.2⟩
termination_by structural _ _ _ _ _ _ profiles _ => profiles

def decodeChoice : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    {recipe : Recipe host scope written type} {chart : Map B scope.base} {slots : Type m}
    (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart slots),
    profiles.constructorType.generate.Choice → Choices.{u,m} recipe chart
  | _, _, _, _, _, _, .result _ _, choice => choice
  | _, _, _, _, _, _, .positive (tail := recipe) _ _ tail, choice => @decodeChoice _ _ _ recipe _ _ tail choice
  | _, _, _, _, chart, _, .external (domain := domain) branches, choice =>
    let chosen : (branch : Branch.{u,m} host chart domain) × (constructorType (branches branch)).generate.Choice := choice
    ⟨chosen.1, decodeChoice (branches chosen.1) chosen.2⟩
termination_by structural _ _ _ _ _ _ profiles _ => profiles

variable {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {recipe : Recipe host scope written type} {chart : Map B scope.base} {slots : Type m}
  (profiles : Profiles (SortLabel := SortLabel) (VarLabel := VarLabel) recipe chart slots)

theorem decode_encode (choice : Choices.{u,m} recipe chart) :
    profiles.decodeChoice (profiles.encodeChoice choice) = choice := by
  induction profiles with
  | result => rfl
  | positive _ _ _ ih => exact ih choice
  | external branches ih =>
    rcases choice with ⟨branch, chosen⟩
    exact congrArg (Sigma.mk branch) (ih branch chosen)

theorem encode_decode (choice : profiles.constructorType.generate.Choice) :
    profiles.encodeChoice (profiles.decodeChoice choice) = choice := by
  induction profiles with
  | result => rfl
  | positive _ _ _ ih => exact ih choice
  | external branches ih =>
    rcases choice with ⟨branch, chosen⟩
    exact congrArg (Sigma.mk branch) (ih branch chosen)

theorem generated_read (tokens : List Nat) :
    profiles.constructorType.generate.readChoice (tokens.map ULift.up) =
      (readChoice.{u,m} recipe chart tokens).map profiles.encodeChoice := by
  induction profiles generalizing tokens with
  | result => cases tokens <;> rfl
  | positive _ _ child ih => exact ih tokens
  | @external _ _ _ domain _ _ tail chart _ branches ih =>
    cases tokens with
    | nil => rfl
    | cons tag rest =>
      change ((branchNames host chart domain).read tag).bind (fun value =>
          ((branches value).constructorType.generate.readChoice (rest.map ULift.up)).map (Sigma.mk value)) =
        (((branchNames host chart domain).read tag).bind (fun value =>
          (readChoice tail (branchChart host chart domain value) rest).map (Sigma.mk value))).map _
      cases (branchNames host chart domain).read tag with
      | none => rfl
      | some value =>
        simp only [Option.bind_some, ih value rest]
        cases readChoice tail (branchChart host chart domain value) rest <;> rfl

/-- The exact native tag path is retained by the actual checked
    interleaved reader, including its ordinary slot layout. -/
theorem interleaved_read {J : SortCategory.{m,m}} {prior : Arity J}
    {declaration : Telescope J prior} {reader : ExternalReader (ULift.{m,0} Nat) declaration}
    (aligned : Alignment profiles.constructorType.generate declaration reader) (tokens : List Nat) :
    (reader.numeric (fun tag => ⟨tag⟩)).select tokens =
      (readChoice.{u,m} recipe chart tokens).map (fun selected => aligned.encode (profiles.encodeChoice selected)) := by
  have erased : ((reader.numeric (fun tag => ⟨tag⟩)).select tokens).map aligned.decode =
      (readChoice.{u,m} recipe chart tokens).map profiles.encodeChoice :=
    (congrArg (fun answer => answer.map aligned.decode) (reader.select_numeric (fun tag => ⟨tag⟩) tokens)).trans
      ((aligned.read_choice _).trans (profiles.generated_read tokens))
  have returned := congrArg (fun answer => answer.map aligned.encode) erased
  rw [Option.map_map, show aligned.encode ∘ aligned.decode = id from funext aligned.encode_decode, Option.map_id] at returned
  simpa only [Option.map_map, Function.comp_def, id] using returned

/-- Every checked interleaved instance selects the exact declaration
    and host-named path represented by the native atlas. -/
theorem interleaved_exact {J : SortCategory.{m,m}} {prior : Arity J}
    {declaration : Telescope J prior} {reader : ExternalReader (ULift.{m,0} Nat) declaration}
    (aligned : Alignment profiles.constructorType.generate declaration reader) (tokens : List Nat)
    (selected : declaration.Instance) :
    (reader.numeric (fun tag => ⟨tag⟩)).select tokens = some selected ↔
      ReadsChoice recipe chart tokens (profiles.decodeChoice (aligned.decode selected)) := by
  rw [profiles.interleaved_read aligned]
  constructor
  · intro resolved
    obtain ⟨choice, checked, same⟩ := Option.map_eq_some_iff.mp resolved
    rw [← same, aligned.decode_encode, profiles.decode_encode]
    exact (readChoice_exact recipe chart tokens choice).mp checked
  · intro checked
    exact Option.map_eq_some_iff.mpr ⟨_, (readChoice_exact recipe chart tokens _).mpr checked, by
      rw [profiles.encode_decode, aligned.encode_decode]⟩

theorem interleaved_has_tags {J : SortCategory.{m,m}} {prior : Arity J}
    {declaration : Telescope J prior} {reader : ExternalReader (ULift.{m,0} Nat) declaration}
    (aligned : Alignment profiles.constructorType.generate declaration reader) (selected : declaration.Instance) :
    ∃ tokens, (reader.numeric (fun tag => ⟨tag⟩)).select tokens = some selected := by
  obtain ⟨tokens, checked⟩ := choice_has_tags recipe chart (profiles.decodeChoice (aligned.decode selected))
  exact ⟨tokens, (profiles.interleaved_exact aligned tokens selected).mpr checked⟩

/-- The symbolic result at any selected path comes from the independently
    checked native terminal code in that branch's actual scope. -/
theorem terminal_checked (choice : Choices.{u,m} recipe chart) :
    let final := terminalAt recipe chart choice
    ∃ (source : RawTerm) (code : Term final.scope.total russellUniverse.{u})
      (classify : Nat → Option (CodeRef SortLabel VarLabel)),
      final.written = .decode source ∧ final.type = .decoded code ∧
      Result host final.scope classify source code (profiles.constructorType.resultAt (profiles.encodeChoice choice)) := by
  induction profiles with
  | result names checked => exact ⟨_, _, _, rfl, rfl, checked⟩
  | positive _ _ _ ih => exact ih choice
  | external _ ih =>
    obtain ⟨branch, chosen⟩ := choice
    exact ih branch chosen

end Profiles

end Symbolic

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsExternalAtlas
