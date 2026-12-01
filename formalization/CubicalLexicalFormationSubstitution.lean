import CubicalLexicalComputationSoundness
import CubicalLexicalSubstitutionGeometry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient endpointSite)
open LexicalSubstitution (Geometry)

/-- A replayed formation records both the lexical result and the
actual Cartesian comparison, including preservation of chosen Kan data. -/
structure RecheckedFormation (host : LexicalHost) {old new : Presheaf.{0}}
    (target : Telescope new m) (declarations : VariableDeclarations target)
    (written : LexicalType m target.dimensionCount) (original : Small old) (change : Map new old) where
  reading : TypeReading new
  formed : Forms host target declarations written reading
  comparison : Comparison reading.expected.type original change

theorem RecheckedFormation.accepts {host : LexicalHost} {old new : Presheaf.{0}}
    {target : Telescope new m} {declarations : VariableDeclarations target}
    {written : LexicalType m target.dimensionCount} {original : Small old} {change : Map new old}
    (checked : RecheckedFormation host target declarations written original change) :
    inferTypeWithDeclarations host target declarations written = some checked.reading :=
  (inferType_iff host target declarations written _).mpr checked.formed

/-- Stability of primitive type names at the actual scopes where
the formation rules ask for them. -/
def TypeNamesAlong (sourceHost targetHost : LexicalHost) : Prop :=
  ∀ {old new : Presheaf.{0}} {n m : Nat}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
    (geometry : Geometry source target sigma) {label : Nat} {first : ExpectedType old},
    sourceHost.typeName source label = some first →
    ∃ next, targetHost.typeName target label = some next ∧
      Nonempty (Comparison next.type first.type geometry.map)

/-- The term premises of Path formation are checked after substituting
the written syntax, in the two actual endpoint fibres. -/
def EndpointChecksAlong (sourceHost targetHost : LexicalHost) : Prop :=
  ∀ {old new : Presheaf.{0}} {n m : Nat}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
    (geometry : Geometry source target sigma)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {oldFamily : Ambient old} {newFamily : Ambient new}
    (oldForm : Derivation _ oldFamily) (newForm : Derivation _ newFamily)
    (comparison : Comparison newFamily oldFamily (MixedSubstitution.liftDimension geometry.map))
    (side : Bool) {term : LexicalTerm n source.dimensionCount}
    {first : SurfaceAt source (.pull oldForm (endpointSite old side))},
    Checks sourceHost source sourceDecls term ⟨⟨_, .pull oldForm (endpointSite old side)⟩, none⟩ first →
    ∃ next : SurfaceAt target (.pull newForm (endpointSite new side)),
      Checks targetHost target targetDecls (term.subst sigma) ⟨⟨_, .pull newForm (endpointSite new side)⟩, none⟩ next ∧
      Section.Compares (DependentPaths.endpointComparison geometry.map comparison side) first.member next.member

/-- Path formation is the only case of lexical type formation that
uses a term judgement as a premise. -/
def containsPath : LexicalType n d → Prop
  | .name _ => False
  | .pi head tail | .sigma head tail => containsPath head ∨ containsPath tail
  | .path _ _ _ => True

private theorem recheckFormationBelow (sourceHost targetHost : LexicalHost)
    (names : TypeNamesAlong sourceHost targetHost) (fuel : Nat) :
    ∀ {old new : Presheaf.{0}} {n m : Nat}
      {source : Telescope old n} {target : Telescope new m}
      {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
      (geometry : Geometry source target sigma)
      (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
      {written : LexicalType n source.dimensionCount} {original : TypeReading old},
      Forms sourceHost source sourceDecls written original → written.weight < fuel →
      (containsPath written → EndpointChecksAlong sourceHost targetHost) →
      Nonempty (RecheckedFormation targetHost target targetDecls (written.subst sigma) original.expected.type geometry.map) := by
  induction fuel with
  | zero =>
    intro old new n m source target sigma geometry sourceDecls targetDecls written original formed impossible _
    exact (Nat.not_lt_zero _ impossible).elim
  | succ fuel premise =>
    intro old new n m source target sigma geometry sourceDecls targetDecls written original formed bound endpointRules
    cases formed with
    | name declared =>
      obtain ⟨next, assigned, ⟨comparison⟩⟩ := names geometry declared
      exact ⟨⟨⟨next, none⟩, .name assigned, comparison⟩⟩
    | pi domainAt codomainAt =>
      rename_i head tail domain codomain
      obtain ⟨localHead⟩ := premise geometry sourceDecls targetDecls domainAt
        (by simp only [LexicalType.weight] at bound <;> omega)
        (fun needed => endpointRules (Or.inl needed))
      let extended := geometry.underTermComparison localHead.comparison
      obtain ⟨localTail⟩ := premise extended (sourceDecls.termExtension head.expected.form)
        (targetDecls.termExtension localHead.reading.expected.form) codomainAt
        (Nat.lt_of_le_of_lt (Nat.le_add_left codomain.weight domain.weight) (Nat.lt_of_succ_lt_succ bound))
        (fun needed => endpointRules (Or.inr needed))
      exact ⟨⟨_, .pi localHead.formed localTail.formed, localHead.comparison.pi localTail.comparison⟩⟩
    | sigma domainAt codomainAt =>
      rename_i head tail domain codomain
      obtain ⟨localHead⟩ := premise geometry sourceDecls targetDecls domainAt
        (by simp only [LexicalType.weight] at bound <;> omega)
        (fun needed => endpointRules (Or.inl needed))
      let extended := geometry.underTermComparison localHead.comparison
      obtain ⟨localTail⟩ := premise extended (sourceDecls.termExtension head.expected.form)
        (targetDecls.termExtension localHead.reading.expected.form) codomainAt
        (Nat.lt_of_le_of_lt (Nat.le_add_left codomain.weight domain.weight) (Nat.lt_of_succ_lt_succ bound))
        (fun needed => endpointRules (Or.inr needed))
      exact ⟨⟨_, .sigma localHead.formed localTail.formed, localHead.comparison.sigma localTail.comparison⟩⟩
    | path familyAt lowerAt upperAt =>
      rename_i ambient family lower upper low high
      have endpoints : EndpointChecksAlong sourceHost targetHost := endpointRules True.intro
      obtain ⟨localFamily⟩ := premise geometry.underDimension sourceDecls.dimensionExtension targetDecls.dimensionExtension
        familyAt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_right family.weight lower.weight)
            (Nat.le_add_right (family.weight + lower.weight) upper.weight))
          (Nat.lt_of_succ_lt_succ bound)) (fun _ => endpoints)
      let newForm := localFamily.reading.expected.form
      have along : Comparison localFamily.reading.expected.type ambient.expected.type
          (MixedSubstitution.liftDimension geometry.map) := localFamily.comparison
      obtain ⟨newLow, newLower, comparesLow⟩ :=
        endpoints geometry sourceDecls targetDecls ambient.expected.form newForm along false lowerAt
      obtain ⟨newHigh, newUpper, comparesHigh⟩ :=
        endpoints geometry sourceDecls targetDecls ambient.expected.form newForm along true upperAt
      let oldEnds := checkedEndpoints ambient.expected.form low high
      let newEnds := checkedEndpoints newForm newLow newHigh
      have sectionAt : ∀ side, Section.Compares (DependentPaths.endpointComparison geometry.map along side)
          (oldEnds side) (newEnds side)
        | false => comparesLow
        | true => comparesHigh
      let comparison := DependentPaths.declaredPathComparison geometry.map along oldEnds newEnds sectionAt
      exact ⟨⟨_, .path localFamily.formed newLower newUpper, comparison⟩⟩

/-- Rechecking a substituted lexical type follows its source
formation. At a binder the recursion uses the Cartesian map of the
domain actually returned at the target. At Path it uses the two
actual checked endpoint sections. -/
theorem recheckFormation {sourceHost targetHost : LexicalHost}
    (names : TypeNamesAlong sourceHost targetHost) (endpoints : EndpointChecksAlong sourceHost targetHost)
    {old new : Presheaf.{0}} {n m : Nat} {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {written : LexicalType n source.dimensionCount} {original : TypeReading old}
    (formed : Forms sourceHost source sourceDecls written original) :
    Nonempty (RecheckedFormation targetHost target targetDecls (written.subst sigma) original.expected.type geometry.map) :=
  recheckFormationBelow sourceHost targetHost names (written.weight + 1)
    geometry sourceDecls targetDecls formed (Nat.lt_succ_self _) (fun _ => endpoints)

/-- Ordinary lexical formation rechecks with just stable primitive
names. The actual domain comparisons determine all dependent binder
maps, with no hypothesis on term checking. -/
theorem recheckOrdinaryFormation {sourceHost targetHost : LexicalHost}
    (names : TypeNamesAlong sourceHost targetHost)
    {old new : Presheaf.{0}} {n m : Nat} {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {written : LexicalType n source.dimensionCount} {original : TypeReading old}
    (formed : Forms sourceHost source sourceDecls written original) (ordinary : ¬ containsPath written) :
    Nonempty (RecheckedFormation targetHost target targetDecls (written.subst sigma) original.expected.type geometry.map) :=
  recheckFormationBelow sourceHost targetHost names (written.weight + 1)
    geometry sourceDecls targetDecls formed (Nat.lt_succ_self _) (fun path => (ordinary path).elim)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
