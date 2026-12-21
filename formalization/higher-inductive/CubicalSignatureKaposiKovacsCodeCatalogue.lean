import CubicalSignatureKaposiKovacsConstructorBoundaryBridge

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsCodeCatalogue

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeFormations (CodeView)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives code_iff)
open SignatureKaposiKovacsConstructorBoundaryBridge (Endpoint annotationAt)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler (Prefix)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (CodeRef CellType)

universe u m

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Slots : Type m}
  {sorts : Names SortLabel J.Obj} {names : Names VarLabel Slots}
  {Γ : Context.{u}}

/-- Separate declared sorts from declared retained slots, even if
    their two observed code maps happen to coincide. -/
inductive Declared (sorts : Names SortLabel J.Obj) (names : Names VarLabel Slots) :
    CodeRef SortLabel VarLabel → (J.Obj ⊕ Slots) → Prop where
  | sort {label : SortLabel} {sort : J.Obj} : sorts.denotes label sort → Declared sorts names (.sort label) (.inl sort)
  | slot {label : VarLabel} {slot : Slots} : names.denotes label slot → Declared sorts names (.argument label) (.inr slot)

/-- The catalogue supplies actual code observations in the checked
    scope for declared sort names and retained argument names. -/
structure Entry (sorts : Names SortLabel J.Obj) (names : Names VarLabel Slots) (Γ : Context.{u}) where
  reference : CodeRef SortLabel VarLabel
  address : J.Obj ⊕ Slots
  declared : Declared sorts names reference address
  code : Map Γ russellUniverse.{u}

abbrev Catalogue (sorts : Names SortLabel J.Obj) (names : Names VarLabel Slots) (Γ : Context.{u}) :=
  List (Entry sorts names Γ)

/-- The first matching entry is a specified position in the supplied
    order. Later aliases do not change it. -/
inductive FirstMatch (code : Map Γ russellUniverse.{u}) :
    Catalogue sorts names Γ → Entry sorts names Γ → Prop where
  | here {entry : Entry sorts names Γ} {later : Catalogue sorts names Γ}
      (same : entry.code = code) : FirstMatch code (entry :: later) entry
  | later {entry selected : Entry sorts names Γ} {rest : Catalogue sorts names Γ}
      (different : entry.code ≠ code) (tail : FirstMatch code rest selected) : FirstMatch code (entry :: rest) selected

theorem FirstMatch.observed {code : Map Γ russellUniverse.{u}}
    {catalogue : Catalogue sorts names Γ} {selected : Entry sorts names Γ}
    (found : FirstMatch code catalogue selected) : selected ∈ catalogue ∧ selected.code = code := by
  induction found with
  | here same => exact ⟨List.mem_cons_self, same⟩
  | later _ _ tail => exact ⟨List.mem_cons_of_mem _ tail.1, tail.2⟩

private def firstMatching (code : Map Γ russellUniverse.{u}) : Catalogue sorts names Γ → Option (Entry sorts names Γ)
  | [] => none
  | entry :: rest => by
    classical
    exact if entry.code = code then some entry else firstMatching code rest

private theorem firstMatching_exact (code : Map Γ russellUniverse.{u}) (catalogue : Catalogue sorts names Γ)
    (selected : Entry sorts names Γ) :
    firstMatching code catalogue = some selected ↔ FirstMatch code catalogue selected := by
  classical
  induction catalogue with
  | nil =>
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      cases impossible
  | cons entry rest ih =>
    by_cases same : entry.code = code
    · rw [firstMatching, ite_eq_left same]
      constructor
      · intro found
        cases Option.some.inj found
        exact .here same
      · intro found
        cases found with
        | here _ => rfl
        | later different _ => exact (different same).elim
    · rw [firstMatching, ite_eq_right same, ih]
      constructor
      · exact .later same
      · intro found
        cases found with
        | here codeEq => exact (same codeEq).elim
        | later _ later => exact later

private theorem firstMatch_exists (code : Map Γ russellUniverse.{u}) {catalogue : Catalogue sorts names Γ}
    (present : ∃ entry ∈ catalogue, (entry : Entry sorts names Γ).code = code) :
    ∃ selected, FirstMatch code catalogue selected := by
  classical
  induction catalogue with
  | nil =>
    obtain ⟨_, impossible, _⟩ := present
    cases impossible
  | cons entry later ih =>
    by_cases same : entry.code = code
    · exact ⟨entry, .here same⟩
    · obtain ⟨selected, member, equal⟩ := present
      rcases List.mem_cons.mp member with rfl | rest
      · exact (same equal).elim
      · obtain ⟨first, found⟩ := ih ⟨selected, rest, equal⟩
        exact ⟨first, .later same found⟩

/-- Reuse the first alias when all exact matching observations represent
    the same declared address. A sort/slot ambiguity is rejected. -/
def Chooses (code : Map Γ russellUniverse.{u}) (catalogue : Catalogue sorts names Γ) (selected : Entry sorts names Γ) : Prop :=
  FirstMatch code catalogue selected ∧
    ∀ other ∈ catalogue, other.code = code → other.address = selected.address

def resolve (code : Map Γ russellUniverse.{u}) (catalogue : Catalogue sorts names Γ) : Option (Entry sorts names Γ) := by
  classical
  exact (firstMatching code catalogue).bind fun selected =>
    if ∀ other ∈ catalogue, other.code = code → other.address = selected.address then some selected else none

theorem resolve_exact (code : Map Γ russellUniverse.{u}) (catalogue : Catalogue sorts names Γ)
    (selected : Entry sorts names Γ) :
    resolve code catalogue = some selected ↔ Chooses code catalogue selected := by
  classical
  unfold resolve
  constructor
  · intro found
    obtain ⟨first, chosen, accepted⟩ := Option.bind_eq_some_iff.mp found
    by_cases same : ∀ other ∈ catalogue, other.code = code → other.address = first.address
    · rw [ite_eq_left same] at accepted
      cases Option.some.inj accepted
      exact ⟨(firstMatching_exact code catalogue _).mp chosen, same⟩
    · rw [ite_eq_right same] at accepted
      cases accepted
  · rintro ⟨first, same⟩
    exact Option.bind_eq_some_iff.mpr ⟨selected, (firstMatching_exact code catalogue selected).mpr first, ite_eq_left same⟩

theorem resolve_available (code : Map Γ russellUniverse.{u}) (catalogue : Catalogue sorts names Γ) :
    (resolve code catalogue).isSome ↔ ∃ entry ∈ catalogue, (entry : Entry sorts names Γ).code = code ∧
      ∀ other ∈ catalogue, other.code = code → other.address = entry.address := by
  constructor
  · intro found
    obtain ⟨entry, selected⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨first, same⟩ := (resolve_exact code catalogue entry).mp selected
    exact ⟨entry, first.observed.1, first.observed.2, same⟩
  · rintro ⟨entry, present, codeEq, same⟩
    obtain ⟨first, chosen⟩ := firstMatch_exists code ⟨entry, present, codeEq⟩
    exact Option.isSome_of_eq_some ((resolve_exact code catalogue first).mpr ⟨chosen, fun other atCode read =>
      (same other atCode read).trans (same first chosen.observed.1 chosen.observed.2).symm⟩)

theorem resolve_rejects_conflict (code : Map Γ russellUniverse.{u}) {catalogue : Catalogue sorts names Γ}
    {left right : Entry sorts names Γ} (leftIn : left ∈ catalogue) (rightIn : right ∈ catalogue)
    (leftCode : left.code = code) (rightCode : right.code = code) (distinct : left.address ≠ right.address) :
    resolve code catalogue = none := by
  cases selected : resolve code catalogue with
  | none => rfl
  | some chosen =>
    have compatible := ((resolve_exact code catalogue chosen).mp selected).2
    exact (distinct ((compatible left leftIn leftCode).trans (compatible right rightIn rightCode).symm)).elim


section Source

variable {host : Host.{u}} {scope : Scope.{u}} (catalogue : Catalogue sorts names scope.total)

/-- Computed code expressions may be a base. A visible identity is
    always processed by its identity rule, preserving its written sides. -/
def Base : RawTerm → Prop
  | .memberIdentity _ _ _ => False
  | _ => True

def baseSource : RawTerm → RawTerm
  | .memberIdentity domain _ _ => baseSource domain
  | source => source

theorem baseSource_base {source : RawTerm} (atomic : Base source) : baseSource source = source := by
  cases source <;> try rfl
  exact False.elim atomic

def sourceShape (host : Host.{u}) (scope : Scope.{u}) (catalogue : Catalogue sorts names scope.total) :
    RawTerm → Option (CellType SortLabel VarLabel RawTerm)
  | .memberIdentity domain first next =>
    (sourceShape host scope catalogue domain).map fun base => .identity base first next
  | source =>
    (RawTerm.code host scope source).bind fun selected =>
      (resolve selected.name catalogue).map fun entry => .decode entry.reference

theorem sourceShape_base {source : RawTerm} (atomic : Base source) :
    sourceShape host scope catalogue source = (RawTerm.code host scope source).bind fun selected =>
      (resolve selected.name catalogue).map fun entry => .decode entry.reference := by
  cases source <;> first | rfl | exact atomic.elim

/-- Source recognition combines an independent native derivation with
    exact declared-code selection. Identity endpoints remain native
    members at their original written annotations. -/
inductive Result (host : Host.{u}) (scope : Scope.{u}) (catalogue : Catalogue sorts names scope.total) :
    RawTerm → Term scope.total russellUniverse.{u} → CellType SortLabel VarLabel RawTerm → Prop where
  | base {source : RawTerm} {value : Value scope.total} {code : Term scope.total russellUniverse.{u}}
      {entry : Entry sorts names scope.total} :
      Base source → Derives host scope source value → CodeView value code → Chooses code.name catalogue entry →
      Result host scope catalogue source code (.decode entry.reference)
  | identity {domain first next : RawTerm} {code : Term scope.total russellUniverse.{u}}
      {base : CellType SortLabel VarLabel RawTerm} :
      Result host scope catalogue domain code base →
      (lower : Endpoint host scope first code) → (upper : Endpoint host scope next code) →
      Result host scope catalogue (.memberIdentity domain first next)
        (Term.named (SignatureSurface.Binding.memberMeaning lower.member upper.member).code) (.identity base first next)

variable {catalogue}
  {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}

theorem Result.native (checked : Result host scope catalogue source code symbolic) :
    RawTerm.code host scope source = some code := by
  induction checked with
  | base _ typed view _ => exact code_iff.mpr ⟨_, typed, view⟩
  | identity _ lower upper domain =>
    apply code_iff.mpr
    refine ⟨_, elaborate_iff.mp ?_, .core _⟩
    exact (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨_, domain, lower.member, upper.member, lower.checked, upper.checked, rfl⟩

theorem Result.shape (checked : Result host scope catalogue source code symbolic) :
    sourceShape host scope catalogue source = some symbolic := by
  induction checked with
  | base atomic typed view classified =>
    rw [sourceShape_base catalogue atomic, code_iff.mpr ⟨_, typed, view⟩, Option.bind_some,
      (resolve_exact _ _ _).mpr classified]
    rfl
  | identity _ _ _ base =>
    rw [sourceShape, base]
    rfl

theorem Result.formation (checked : Result host scope catalogue source code symbolic) :
    TypeDerives host scope (.decode source) (.decoded code) := by
  obtain ⟨_, typed, view⟩ := code_iff.mp checked.native
  exact .decoded typed view

private theorem result_of_base (atomic : Base source)
    (typed : RawTerm.code host scope source = some code) (classified : sourceShape host scope catalogue source = some symbolic) :
    Result host scope catalogue source code symbolic := by
  rw [sourceShape_base catalogue atomic, typed, Option.bind_some] at classified
  obtain ⟨entry, chosen, rfl⟩ := Option.map_eq_some_iff.mp classified
  obtain ⟨_, derived, view⟩ := code_iff.mp typed
  exact .base atomic derived view ((resolve_exact _ _ _).mp chosen)

/-- Exact success and inversion on arbitrary computed bases and all
    visible identity layers of the written result. -/
theorem result_exact : Result host scope catalogue source code symbolic ↔
    RawTerm.code host scope source = some code ∧ sourceShape host scope catalogue source = some symbolic := by
  refine ⟨fun checked => ⟨checked.native, checked.shape⟩, ?_⟩
  induction source generalizing code symbolic with
  | memberIdentity domain first next ih _ _ =>
    rintro ⟨native, classified⟩
    obtain ⟨base, seen, rfl⟩ := Option.map_eq_some_iff.mp classified
    obtain ⟨actual, derived, view⟩ := code_iff.mp native
    obtain ⟨annotation, annotationAt, lower, upper, lowerAt, upperAt, rfl⟩ :=
      (RawTerm.member_identity_iff host scope domain first next actual).mp (elaborate_iff.mpr derived)
    have exactCode : Term.named (SignatureSurface.Binding.memberMeaning lower upper).code = code :=
      Option.some.inj (CodeView.exact.mp view)
    subst code
    obtain ⟨left, rfl⟩ := Endpoint.selected lowerAt
    obtain ⟨right, rfl⟩ := Endpoint.selected upperAt
    exact .identity (ih ⟨annotationAt, seen⟩) left right
  | _ =>
    rintro ⟨native, shape⟩
    exact result_of_base True.intro native shape

theorem Result.endpoint (checked : Result host scope catalogue source code symbolic)
    (layer : Fin symbolic.identityDepth) (side : Bool) :
    ∃ (annotation : RawTerm) (domain : Term scope.total russellUniverse.{u}),
      annotationAt source layer.val = some annotation ∧ RawTerm.code host scope annotation = some domain ∧
        Nonempty (Endpoint host scope (symbolic.endpointAt layer side) domain) := by
  induction checked with
  | base => exact (Nat.not_lt_zero _ layer.isLt).elim
  | identity root lower upper ih =>
    obtain ⟨index, inRange⟩ := layer
    cases index with
    | zero =>
      rw [CellType.endpointAt_outer]
      cases side
      · exact ⟨_, _, rfl, root.native, ⟨lower⟩⟩
      · exact ⟨_, _, rfl, root.native, ⟨upper⟩⟩
    | succ index => exact ih ⟨index, Nat.lt_of_succ_lt_succ inRange⟩

/-- The selected base observation has the exact interpreted name of the
    independently checked native code, including for compound expressions. -/
theorem Result.base_observation (checked : Result host scope catalogue source code symbolic) :
    ∃ (entry : Entry sorts names scope.total) (base : Term scope.total russellUniverse.{u}),
      RawTerm.code host scope (baseSource source) = some base ∧ Chooses base.name catalogue entry ∧
        symbolic.code = entry.reference ∧ base.expr.compile.code.execute = entry.code := by
  induction checked with
  | base atomic typed view classified =>
    refine ⟨_, _, ?_, classified, rfl, ?_⟩
    · rw [baseSource_base atomic]
      exact code_iff.mpr ⟨_, typed, view⟩
    · exact (SignatureIdentityCompiler.Compilation.exactName _).trans classified.1.observed.2.symm
  | identity _ _ _ base => exact base

/-- A new checked base expression with the same contextual code
    selects the same declared reference, regardless of its syntax. -/
theorem Result.same_declared_base {ref : CodeRef SortLabel VarLabel}
    (checked : Result host scope catalogue source code (.decode ref))
    {newSource : RawTerm} {newCode : Term scope.total russellUniverse.{u}} {newValue : Value scope.total}
    (atomic : Base newSource) (typed : Derives host scope newSource newValue) (view : CodeView newValue newCode)
    (same : newCode.name = code.name) :
    Result host scope catalogue newSource newCode (.decode ref) := by
  cases checked with
  | base _ _ _ found =>
    exact .base atomic typed view (same.symm ▸ found)

end Source

section Profiles

variable (prior : Prefix J Slots)

def addressProfile : (J.Obj ⊕ Slots) → J.Obj × Nat
  | .inl sort => (sort, 0)
  | .inr slot => (prior.arity.scope.sort (prior.position slot), prior.arity.scope.cube (prior.position slot))

/-- The base profile comes from the exact declared sort or the original
    retained slot. Code equality alone contributes no sort evidence. -/
theorem Entry.base_profile (entry : Entry sorts names Γ) :
    (CellType.decode entry.reference : CellType SortLabel VarLabel RawTerm).Reads sorts names prior
      (addressProfile prior entry.address) := by
  obtain ⟨reference, address, declared, code⟩ := entry
  cases declared with
  | sort named => exact .sort named
  | slot named => exact .argument named

variable {host : Host.{u}} {scope : Scope.{u}} {catalogue : Catalogue sorts names scope.total}
  {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {symbolic : CellType SortLabel VarLabel RawTerm}

/-- Every checked result or retained argument type generates its
    actual ordinary profile. Each visible identity adds one dimension
    to the original declared sort or retained slot. -/
theorem Result.profile (checked : Result host scope catalogue source code symbolic) :
    ∃ entry ∈ catalogue, let ordinary := addressProfile prior entry.address
      symbolic.code = entry.reference ∧
        symbolic.Reads sorts names prior (ordinary.1, ordinary.2 + symbolic.identityDepth) := by
  induction checked with
  | @base _ _ _ entry _ _ _ found =>
    refine ⟨entry, found.1.observed.1, rfl, ?_⟩
    have native := Entry.base_profile prior entry
    simpa only [CellType.identityDepth, Nat.add_zero] using native
  | identity _ _ _ previous =>
    obtain ⟨entry, member, origin, priorRead⟩ := previous
    refine ⟨entry, member, origin, ?_⟩
    simpa only [CellType.identityDepth, Nat.add_succ] using CellType.Reads.identity priorRead

section Header

open PrincipalMatching.DecodedConstructors.ProfileCompiler (Table)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles (ConstructorTable)

variable {Token Root RootLabel : Type m}

/-- At the selected checked constructor address, the same classified
    native code forms the result type, and the generated instance carries
    its actual symbolic arity, sort and dimension. -/
theorem Result.checked_profile
    (constructors : ConstructorTable SortLabel VarLabel Token Root RootLabel RawTerm)
    (header : Table.Checked sorts constructors.table) (operation : header.signature.Operation)
    (checked : Result host scope catalogue source code (constructors.resultAt (header.rawOperation operation))) :
    let cell := constructors.resultAt (header.rawOperation operation)
    let head := header.signature.head operation
    TypeDerives host scope (.decode source) (.decoded code) ∧
      ∃ (S : Type m) (names : Names VarLabel S) (site : Prefix J S),
        site.arity = head.inputs ∧ cell.Reads sorts names site (head.sort, head.cube) ∧
          ∃ depth, (CellType.decode cell.code : CellType SortLabel VarLabel RawTerm).Reads sorts names site
            (head.sort, depth) ∧ head.cube = depth + cell.identityDepth := by
  dsimp only
  obtain ⟨S, names, site, fits, read⟩ := constructors.checked_result header operation
  exact ⟨checked.formation, S, names, site, fits, read, CellType.identity_grade _ _ _ read⟩

end Header

end Profiles


end

end NatCubical.Glue.Sections.SignatureKaposiKovacsCodeCatalogue
