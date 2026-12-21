import CubicalSignatureKaposiKovacsCodeCatalogue
import CubicalSignatureCheckedConstructorSources

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsComputedAtlas

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open GeneratedProfiles (CellType ConstructorType)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint annotationAt checkedTypeRecipe)
open SignatureKaposiKovacsCodeCatalogue (Catalogue Result sourceShape result_exact)
open SignatureKaposiKovacsExternalAtlas (Branch branchChart branchNames namedBranches Choices readChoice terminalAt)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel : Type m}
  (sorts : Names SortLabel J.Obj) {host : Host.{u}} {B : Context.{u}}

set_option genSizeOf false in
/-- A policy at a checked native recipe supplies names and declared-code
    catalogues. It can vary over the actual external branches. Each
    selected code and its identity endpoints are checked by compilation. -/
inductive Policy : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total},
    Recipe host scope written formed → Map B scope.base → Type m → Type (max (u + 2) (m + 1)) where
  | rejectUniverse {scope chart slots} : Policy (.universeType scope) chart slots
  | rejectCodeIdentity {scope chart slots first next a b}
      {left : RawTerm.code host scope first = some a} {right : RawTerm.code host scope next = some b} :
      Policy (.identity left right) chart slots
  | result {scope chart slots source code} {read : RawTerm.code host scope source = some code}
      (names : Names VarLabel slots) (catalogue : Catalogue sorts names scope.total) :
      Policy (.decoded read) chart slots
  | positive {scope chart slots source body code formed} {read : RawTerm.code host scope source = some code}
      {tail : Recipe host (scope.decoded code) body formed}
      (names : Names VarLabel slots) (catalogue : Catalogue sorts names scope.total)
      (bodyPolicy : Policy tail chart (slots ⊕ PUnit.{m + 1})) :
      Policy (.positive read tail) chart slots
  | external {scope : Scope.{u}} {chart slots token body domain formed} {read : host.external.type scope.base token = some domain}
      {tail : Recipe host (scope.underExternal domain) body formed}
      (branches : ∀ branch : Branch.{u,m} host chart domain, Policy tail (branchChart host chart domain branch) slots) :
      Policy (.external read tail) chart slots

set_option genSizeOf false in
/-- A compiled atlas keeps the checked code and complete typed identity
    displays at every retained domain and every named terminal branch. -/
inductive Atlas : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total},
    Recipe host scope written formed → Map B scope.base → Type m → Type (max (u + 2) (m + 1)) where
  | result {scope chart slots source code} {read : RawTerm.code host scope source = some code}
      {names : Names VarLabel slots} {catalogue : Catalogue sorts names scope.total}
      {cell : CellType SortLabel VarLabel RawTerm}
      (checked : Result host scope catalogue source code cell) : Atlas (.decoded read) chart slots
  | positive {scope chart slots source body code formed} {read : RawTerm.code host scope source = some code}
      {tail : Recipe host (scope.decoded code) body formed}
      {names : Names VarLabel slots} {catalogue : Catalogue sorts names scope.total}
      {cell : CellType SortLabel VarLabel RawTerm} (checked : Result host scope catalogue source code cell)
      (bodyAtlas : Atlas tail chart (slots ⊕ PUnit.{m + 1})) : Atlas (.positive read tail) chart slots
  | external {scope : Scope.{u}} {chart slots token body domain formed} {read : host.external.type scope.base token = some domain}
      {tail : Recipe host (scope.underExternal domain) body formed}
      (branches : ∀ branch : Branch.{u,m} host chart domain, Atlas tail (branchChart host chart domain branch) slots) :
      Atlas (.external read tail) chart slots

section Check

private def checkCode {scope : Scope.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    {slots : Type m} {names : Names VarLabel slots} (catalogue : Catalogue sorts names scope.total)
    (read : RawTerm.code host scope source = some code) :
    Option {cell : CellType SortLabel VarLabel RawTerm // Result host scope catalogue source code cell} :=
  (sourceShape host scope catalogue source).attach.map fun selected =>
    ⟨selected.val, result_exact.mpr ⟨read, selected.property⟩⟩

private theorem checkCode_present {scope : Scope.{u}} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    {slots : Type m} {names : Names VarLabel slots} (catalogue : Catalogue sorts names scope.total)
    (read : RawTerm.code host scope source = some code) :
    (checkCode sorts catalogue read).isSome = (sourceShape host scope catalogue source).isSome := by
  rw [checkCode, Option.isSome_map, Option.isSome_attach]

variable {sorts}

/-- Compute all supported profile witnesses from the selected checked
    recipe and the written catalogues. External branching is pointwise. -/
def check : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m},
    Policy (VarLabel := VarLabel) sorts recipe chart slots → Option (Atlas (VarLabel := VarLabel) sorts recipe chart slots)
  | _, _, _, _, _, _, .rejectUniverse => none
  | _, _, _, _, _, _, .rejectCodeIdentity => none
  | _, _, _, _, _, _, .result (read := read) _ catalogue =>
    (checkCode sorts catalogue read).map fun checked => .result checked.property
  | _, _, _, _, _, _, .positive (read := read) _ catalogue body =>
    (checkCode sorts catalogue read).bind fun checked => (check body).map fun tail => .positive checked.property tail
  | _, _, _, _, _, _, .external branches => by
    classical
    exact if available : ∀ branch, (check (branches branch)).isSome then
      some (.external (fun branch => (check (branches branch)).get (available branch))) else none
termination_by structural _ _ _ _ _ _ policy => policy

/-- Independent local acceptance of each source catalogue query in
    the written atlas. A reached unsupported leaf has no profile. -/
def Covered : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m},
    Policy (VarLabel := VarLabel) sorts recipe chart slots → Prop
  | _, _, _, _, _, _, .rejectUniverse => False
  | _, _, _, _, _, _, .rejectCodeIdentity => False
  | scope, _, _, _, _, _, .result (source := source) _ catalogue => (sourceShape host scope catalogue source).isSome
  | scope, _, _, _, _, _, .positive (source := source) _ catalogue body =>
    (sourceShape host scope catalogue source).isSome ∧ Covered body
  | _, _, _, _, _, _, .external branches => ∀ branch, Covered (branches branch)
termination_by structural _ _ _ _ _ _ policy => policy

theorem check_iff {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m}
    (policy : Policy (VarLabel := VarLabel) sorts recipe chart slots) : (check policy).isSome ↔ Covered policy := by
  classical
  induction policy with
  | rejectUniverse | rejectCodeIdentity => simp only [check, Covered, Option.isSome_none, Bool.false_eq_true]
  | result names catalogue => rw [check, Covered, Option.isSome_map, checkCode_present]
  | @positive scope chart slots source body code formed read recipe names catalogue policy tail =>
    simp only [check, Covered]
    have selected := checkCode_present sorts catalogue read
    cases found : checkCode sorts catalogue read with
    | none => simp only [found, Option.isSome_none] at selected; simp [← selected]
    | some chosen => simp only [found, Option.isSome_some] at selected; simp [← selected, tail]
  | external branches each =>
    rw [check, Covered]
    split
    · rename_i available
      exact ⟨fun _ branch => (each branch).mp (available branch), fun _ => rfl⟩
    · rename_i missing
      constructor
      · intro found
        cases found
      · intro covered
        exact (missing (fun branch => (each branch).mpr (covered branch))).elim

end Check

namespace Atlas

variable {sorts}

/-- The checked shapes determine the emitted constructor and its
    actual named external branches. -/
def constructorType : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m},
    Atlas (VarLabel := VarLabel) sorts recipe chart slots →
      ConstructorType SortLabel VarLabel (ULift.{m,0} Nat) RawTerm slots
  | _, _, _, _, _, _, .result (names := names) (cell := cell) _ => .result names cell
  | _, _, _, _, _, _, .positive (names := names) (cell := cell) _ body =>
    .product PUnit names (fun _ => cell) (constructorType body)
  | _, _, _, _, chart, _, .external (domain := domain) branches =>
    .external _ (namedBranches (host := host) chart domain) (fun branch => constructorType (branches branch))
termination_by structural _ _ _ _ _ _ atlas => atlas

def encodeChoice : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m}
    (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart slots),
    Choices.{u,m} recipe chart → atlas.constructorType.generate.Choice
  | _, _, _, _, _, _, .result _, selected => selected
  | _, _, _, _, _, _, .positive _ body, selected => encodeChoice body selected
  | _, _, _, _, chart, _, .external (domain := domain) (tail := recipe) branches, selected =>
    let chosen : (branch : Branch.{u,m} host chart domain) × Choices recipe (branchChart host chart domain branch) := selected
    ⟨chosen.1, encodeChoice (branches chosen.1) chosen.2⟩
termination_by structural _ _ _ _ _ _ atlas _ => atlas

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base} {slots : Type m}
  (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart slots)

/-- The actual tag tape of the original native recipe is preserved
    literally by the generated constructor header. -/
theorem generated_read (tokens : List Nat) :
    atlas.constructorType.generate.readChoice (tokens.map ULift.up) =
      (readChoice.{u,m} recipe chart tokens).map atlas.encodeChoice := by
  induction atlas generalizing tokens with
  | result => cases tokens <;> rfl
  | positive _ body ih => exact ih tokens
  | @external scope chart slots token body domain formed read tail branches ih =>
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

theorem encodeChoice_surjective : Function.Surjective atlas.encodeChoice := by
  induction atlas with
  | result => exact fun choice => ⟨choice, rfl⟩
  | positive _ body ih => exact ih
  | external branches each =>
    rintro ⟨branch, generated⟩
    obtain ⟨native, rfl⟩ := each branch generated
    exact ⟨⟨branch, native⟩, rfl⟩

/-- The checked external reader selects the original typed native
    branch, including the constructor's retained argument layout. -/
theorem interleaved_read {prior : Arity J} {declaration : Telescope J prior}
    {reader : ExternalReader (ULift.{m,0} Nat) declaration}
    (aligned : Alignment atlas.constructorType.generate declaration reader) (tokens : List Nat) :
    (reader.numeric (fun tag => ⟨tag⟩)).select tokens =
      (readChoice.{u,m} recipe chart tokens).map (fun selected => aligned.encode (atlas.encodeChoice selected)) := by
  have erased : ((reader.numeric (fun tag => ⟨tag⟩)).select tokens).map aligned.decode =
      (readChoice.{u,m} recipe chart tokens).map atlas.encodeChoice :=
    (congrArg (fun answer => answer.map aligned.decode) (reader.select_numeric (fun tag => ⟨tag⟩) tokens)).trans
      ((aligned.read_choice _).trans (atlas.generated_read tokens))
  have returned := congrArg (fun answer => answer.map aligned.encode) erased
  rw [Option.map_map, show aligned.encode ∘ aligned.decode = id from funext aligned.encode_decode, Option.map_id] at returned
  simpa only [Option.map_map, Function.comp_def, id] using returned

private def terminalNames : ∀ {slots : Type m}
    (type : ConstructorType SortLabel VarLabel (ULift.{m,0} Nat) RawTerm slots),
    type.generate.Choice → (scope : Type m) × Names VarLabel scope
  | _, .result names _, _ => ⟨_, names⟩
  | _, .product _ _ _ body, choice => terminalNames body choice
  | _, .external _ _ branches, choice => terminalNames (branches choice.1) choice.2

/-- The emitted result of every branch has the actual native code
    and its independently selected computed code witness. -/
theorem terminal_checked (choice : Choices.{u,m} recipe chart) :
    let final := terminalAt recipe chart choice
    ∃ (source : RawTerm) (code : Term final.scope.total russellUniverse.{u})
      (catalogue : Catalogue sorts (terminalNames atlas.constructorType (atlas.encodeChoice choice)).2 final.scope.total),
      final.written = .decode source ∧ final.type = .decoded code ∧
      Result host final.scope catalogue source code (atlas.constructorType.resultAt (atlas.encodeChoice choice)) := by
  induction atlas with
  | result checked => exact ⟨_, _, _, rfl, rfl, checked⟩
  | positive _ _ ih => exact ih choice
  | external _ ih =>
    obtain ⟨branch, chosen⟩ := choice
    exact ih branch chosen

theorem terminal_faces (choice : Choices.{u,m} recipe chart)
    (layer : Fin (atlas.constructorType.resultAt (atlas.encodeChoice choice)).identityDepth) :
    let final := terminalAt recipe chart choice
    let cell := atlas.constructorType.resultAt (atlas.encodeChoice choice)
    ∃ source : RawTerm, final.written = .decode source ∧
      ∀ side, ∃ (annotation : RawTerm) (domain : Term final.scope.total russellUniverse.{u}),
        annotationAt source layer.val = some annotation ∧ RawTerm.code host final.scope annotation = some domain ∧
          Nonempty (Endpoint host final.scope (cell.endpointAt layer side) domain) := by
  obtain ⟨source, _, _, written, _, checked⟩ := atlas.terminal_checked choice
  exact ⟨source, written, fun side => checked.endpoint layer side⟩

end Atlas

section Binder

open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureCheckedConstructorSources (Builder generatedBinder)
open SignatureIntrinsicBoundaries (BinderSource)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortEq : DecidableEq J.Obj}
  {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  (typed : TypeDerives host scope written formed) {chart : Map B scope.base}
  (policy : Policy (VarLabel := VarLabel) sorts (checkedTypeRecipe typed) chart PEmpty)

set_option hygiene false in
local notation "Checked" => Atlas (VarLabel := VarLabel) sorts (checkedTypeRecipe typed) chart PEmpty

variable (build : ∀ atlas : Checked, Builder (C := C) (sorts := sorts) (sortEq := sortEq) atlas.constructorType.generate)

/-- Build the actual guarded declaration binder from the recipe of a
    checked native declaration and its computed atlas. The scoped
    guard clauses are still supplied to the generated checked header. -/
def binderFromType : BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
    (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) :=
  fun Γ locals formation earlier => (check policy).bind fun atlas =>
    generatedBinder atlas.constructorType.generate (build atlas) Γ locals formation earlier

/-- A successful atlas produces the ordinary generated binder, so
    registration can be recovered from the same accepted append. -/
theorem binderFromType_replays (atlas : Checked) (selected : check policy = some atlas) :
    binderFromType sorts typed policy build = generatedBinder atlas.constructorType.generate (build atlas) := by
  funext Γ locals formation earlier
  rw [binderFromType, selected, Option.bind_some]

theorem binderFromType_rejects (missing : ¬ Covered policy) (earlier : AdaptiveSequential.Stage
    (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) C sorts sortEq) :
    binderFromType sorts typed policy build scope.total scope.locals formed earlier = none := by
  unfold binderFromType
  cases selected : check policy with
  | none => rfl
  | some atlas => exact (missing ((check_iff policy).mp (Option.isSome_of_eq_some selected))).elim

end Binder

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsComputedAtlas
