import CubicalLexicalAnchoredCombinedMerges
import CubicalLexicalDirectFiniteDescent

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FiniteRootEnumerator

variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- Enumerate the targets of every row in a dependent root catalogue. -/
def ofTable
    {Row : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s}, CutSource s ds → Type u}
    (rows : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s}
      (source : CutSource s ds), List (Row source))
    (target : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {source : CutSource s ds},
      Row source → CutSource s ds) :
    FiniteRootEnumerator ⟨fun source next => ∃ row ∈ rows source, target row = next⟩ where
  roots source := (rows source).attach.map fun row => ⟨target row.val, ⟨row.val, row.property, rfl⟩⟩
  complete move := by
    obtain ⟨row, listed, rfl⟩ := move
    exact ⟨_, List.mem_map.mpr ⟨⟨row, listed⟩, List.mem_attach _ _, rfl⟩, rfl⟩

/-- A deterministic root rule can be enumerated by its exact
selector. Selectors with several allowed results need more rows. -/
def ofUnique {rule : RootRelation} (selector : RootSelector rule)
    (unique : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {source first next : CutSource s ds},
      rule.moves source first → rule.moves source next → first = next) :
    FiniteRootEnumerator rule where
  roots source := (selector.next source).toList
  complete := by
    intro _ _ _ _ term target move
    cases selected : selector.next term with
    | none => exact (selector.exhausted term selected target move).elim
    | some found => exact ⟨found, Option.mem_toList.mpr rfl, unique found.property move⟩

def union {left right : RootRelation} (first : FiniteRootEnumerator left) (next : FiniteRootEnumerator right) :
    FiniteRootEnumerator ⟨fun source target => left.moves source target ∨ right.moves source target⟩ where
  roots source := ((first.roots source).map fun row => ⟨row.val, .inl row.property⟩) ++
    ((next.roots source).map fun row => ⟨row.val, .inr row.property⟩)
  complete move := by
    rcases move with earlier | later
    · obtain ⟨row, listed, same⟩ := first.complete earlier
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨row, listed, rfl⟩), same⟩
    · obtain ⟨row, listed, same⟩ := next.complete later
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨row, listed, rfl⟩), same⟩

def forward {first next : RootRelation} (enumerator : FiniteRootEnumerator first)
    (embed : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      first.moves a b ↔ next.moves a b) : FiniteRootEnumerator next where
  roots source := (enumerator.roots source).map fun move => ⟨move.val, embed.mp move.property⟩
  complete move := by
    obtain ⟨row, listed, exact⟩ := enumerator.complete (embed.mpr move)
    exact ⟨_, List.mem_map.mpr ⟨row, listed, rfl⟩, exact⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FiniteRootEnumerator

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open CutSource

variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host}

private def administrativeRows (tests : KanRootTests host) :
    (source : CutSource scope decls) → List {target // (ascriptionComputationRules host).moves source target}
  | .ascribeBuilt written body => (checkTypeIdentity tests written body).toList.map
    (fun row => ⟨row.val, .inl (.inl row.property)⟩)
  | .ascribeBuiltCode code body =>
    ((checkCodeIdentity tests code body).toList.map fun row => ⟨row.val, .inl (.inr row.property)⟩) ++
    ((checkCodeExposure tests code body).toList.map fun row => ⟨row.val, .inr row.property⟩)
  | _ => []

private theorem code_identity_unique {source first next : CutSource scope decls}
    (left : IdentityCodeAscriptionRoot host source first) (right : IdentityCodeAscriptionRoot host source next) :
    first = next := by
  cases left
  cases right
  rfl

private theorem code_exposure_unique {source first next : CutSource scope decls}
    (left : CodeAscriptionExposureRoot host source first) (right : CodeAscriptionExposureRoot host source next) :
    first = next := by
  cases left
  cases right
  rfl

private theorem administrative_complete (tests : KanRootTests host)
    {source target : CutSource scope decls} (step : (ascriptionComputationRules host).moves source target) :
    ∃ item ∈ administrativeRows tests source, item.val = target := by
  rcases step with (identity | code) | exposure
  · cases identity with
    | @erase goal written metadata body checked formed accepted identity =>
      have step := IdentityAscriptionRoot.erase formed accepted identity
      obtain ⟨candidate, found⟩ := Option.isSome_iff_exists.mp (checkTypeIdentity_present tests step)
      have target := IdentityAscriptionRoot.targets_equal candidate.property step
      exact ⟨_, List.mem_map.mpr ⟨candidate, Option.mem_toList.mpr found, rfl⟩, target⟩
  · cases code with
    | @erase written value body checked formed accepted identity =>
      have step := IdentityCodeAscriptionRoot.erase formed accepted identity
      obtain ⟨candidate, found⟩ := Option.isSome_iff_exists.mp (checkCodeIdentity_present tests step)
      have target := code_identity_unique candidate.property step
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨candidate, Option.mem_toList.mpr found, rfl⟩), target⟩
  · cases exposure with
    | @expose written value body read iso formed accepted old selected =>
      have step := CodeAscriptionExposureRoot.expose formed accepted old selected
      obtain ⟨candidate, found⟩ := Option.isSome_iff_exists.mp (checkCodeExposure_present tests step)
      have target := code_exposure_unique candidate.property step
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨candidate, Option.mem_toList.mpr found, rfl⟩), target⟩

/-- Unlike the scheduler, this exhausts both eligible branches at a
code ascription before continuing through contextual positions. -/
def CutSource.PrincipalSelectionProfile.ascriptionEnumerator (profile : PrincipalSelectionProfile host) :
    FiniteRootEnumerator profile.selectedAscriptionRules :=
  let principal := FiniteRootEnumerator.ofUnique profile.selectedSelector (fun left right =>
    Option.some.inj (left.symm.trans right))
  let ascription : FiniteRootEnumerator (ascriptionComputationRules host) :=
    ⟨administrativeRows profile.kan.tests, administrative_complete profile.kan.tests⟩
  (principal.union ascription).forward profile.selectedAscription_moves_iff.symm

def CutSource.LostEndpointCatalogue.enumerator (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile host) :
    FiniteRootEnumerator (catalogue.recoveredRules profile) where
  roots source := (catalogue source).attach.flatMap fun row =>
    ((row.val.check profile).attach.toList).map fun tested =>
      ⟨tested.val.val, ⟨row.val, row.property, tested.val, tested.property, rfl⟩⟩
  complete step := by
    obtain ⟨proposal, listed, result, computed, rfl⟩ := step
    exact ⟨_, List.mem_flatMap.mpr ⟨⟨proposal, listed⟩, List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨result, computed⟩, Option.mem_toList.mpr (Option.attach_eq_some _ _), rfl⟩⟩, rfl⟩

namespace AnchoredNames

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

def identityEnumerator : FiniteRootEnumerator (names.identityRules host profile offers tests) where
  roots source := (offers source).attach.flatMap fun row =>
    ((names.recoverIdentity host profile tests source row.val).attach.toList).map fun tested =>
      ⟨tested.val.val, ⟨row.val, row.property, tested.val, tested.property, rfl⟩⟩
  complete step := by
    obtain ⟨written, listed, result, computed, rfl⟩ := step
    exact ⟨_, List.mem_flatMap.mpr ⟨⟨written, listed⟩, List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨result, computed⟩, Option.mem_toList.mpr (Option.attach_eq_some _ _), rfl⟩⟩, rfl⟩

def repairedEnumerator : FiniteRootEnumerator (names.repairedRules host catalogue profile offers tests) :=
  let anchored := FiniteRootEnumerator.ofUnique (names.selector host tests) names.erase_root_target_unique
  let old := profile.ascriptionEnumerator.union (catalogue.enumerator profile)
  (anchored.union old).union (names.identityEnumerator host profile offers tests)

local notation "Rules" => (names.repairedRules host catalogue profile offers tests)

@[instance_reducible] private def repairedContextWellFounded :
    WellFoundedRelation (CutSource scope decls) :=
  ⟨fun after before => ContextStep Rules before after, names.repairedStrongNormalization host catalogue profile offers tests⟩

/-- Exhaust all finite base descendants without equality tests on
the semantic data carried by terms, binders or wall scopes. -/
def repairedDescendants (source : CutSource scope decls) :
    List {target : CutSource scope decls // ContextSteps Rules source target} :=
  letI := names.repairedContextWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests
  (names.repairedEnumerator host catalogue profile offers tests).descendants id (fun step => step) source

theorem repairedDescendants_exact (source target : CutSource scope decls) :
    (∃ row ∈ names.repairedDescendants host catalogue profile offers tests source, row.val = target) ↔
      ContextSteps Rules source target :=
  letI := names.repairedContextWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests
  (names.repairedEnumerator host catalogue profile offers tests).descendants_exact id (fun step => step) source target

end AnchoredNames

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
