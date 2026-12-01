import CubicalLexicalDescendantMergePlanner
import CubicalLexicalAnchoredEndpointPlanner

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- Equality against a written named goal needs only the syntax of
that goal. No equality of the source's semantic operands is queried. -/
@[instance_reducible] private def nameMatches (source : CutSource scope decls)
    (key : NamedGoal count scope.dimensionCount) : Decidable (source = key.term) :=
  match found : readNamedGoal source with
  | none => .isFalse (fun equal => by
      rw [equal, readNamedGoal_exact] at found
      cases found)
  | some row => decidable_of_iff (row.val = key) ⟨
      fun eq => row.property.symm.trans (congrArg NamedGoal.term eq),
      fun eq => by
        have extracted := congrArg (fun term => (readNamedGoal term).map Subtype.val) eq
        rw [found, readNamedGoal_exact] at extracted
        exact Option.some.inj extracted⟩

/-- Re-run the anchored selector at an actual listed source, then
pair it with every ordinary recovered-endpoint proposal there. -/
def endpointRecipesFrom
    (origin : CutSource scope decls) (current : NamedGoal count scope.dimensionCount) :
    List (names.EndpointMergeRecipe host catalogue (current.term (decls := decls))) :=
  match origin with
  | .ascribeBuilt written body =>
    if same : SyntaxKey.exprNumber written = SyntaxKey.exprNumber current.annotation then
      ((names.selector host tests).next (.ascribeBuilt written body)).toList.flatMap fun branch =>
        letI := nameMatches branch.val current
        if hit : branch.val = current.term then
          (catalogue body).attach.map fun row =>
            ⟨current.annotation, body, current.label, rfl, by
              have checked := branch.property
              change names.EraseRoot host (.ascribeBuilt written body) branch.val at checked
              rw [hit] at checked
              rw [SyntaxKey.exprNumber_inj same] at checked
              exact checked,
              row.val, row.property⟩
        else []
    else []
  | _ => []

theorem endpointRecipesFrom_covers {body : CutSource scope decls} (current : NamedGoal count scope.dimensionCount)
    (anchor : names.EraseRoot host (.ascribeBuilt current.annotation body) current.term)
    (proposal : LostEndpointProposal body) (listed : proposal ∈ catalogue body) :
    (⟨current.annotation, body, current.label, rfl, anchor, proposal, listed⟩ :
      names.EndpointMergeRecipe host catalogue current.term) ∈
        names.endpointRecipesFrom host catalogue tests (.ascribeBuilt current.annotation body) current := by
  cases choice : (names.selector host tests).next (.ascribeBuilt current.annotation body) with
  | none => exact ((names.selector host tests).exhausted _ choice _ anchor).elim
  | some found =>
    have target := names.erase_root_target_unique found.property anchor
    simp only [endpointRecipesFrom, choice, Option.toList_some, dite_eq_left True.intro,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, dite_eq_left target]
    exact List.mem_map.mpr ⟨⟨proposal, listed⟩, List.mem_attach _ _, rfl⟩

variable (seeds : MergeSeedCatalogue)

/-- The same actual source list suffices for both planners. -/
def generatedEndpointRecipes : names.EndpointMergeRecipeCatalogue host catalogue :=
  fun {_} {_} {_} {ds} source =>
    match readNamedGoal source with
    | none => []
    | some found => (seeds ds).flatMap fun origin =>
      (names.endpointRecipesFrom host catalogue tests origin found.val).map fun recipe =>
        found.property ▸ recipe

theorem generatedEndpointRecipes_covers {body : CutSource scope decls}
    (current : NamedGoal count scope.dimensionCount)
    (registered : CutSource.ascribeBuilt current.annotation body ∈ seeds decls)
    (anchor : names.EraseRoot host (.ascribeBuilt current.annotation body) current.term)
    (proposal : LostEndpointProposal body) (listed : proposal ∈ catalogue body) :
    (⟨current.annotation, body, current.label, rfl, anchor, proposal, listed⟩ :
      names.EndpointMergeRecipe host catalogue current.term) ∈
        names.generatedEndpointRecipes host catalogue tests seeds current.term := by
  simp only [generatedEndpointRecipes, readNamedGoal_exact]
  exact List.mem_flatMap.mpr ⟨_, registered, List.mem_map.mpr ⟨_,
    names.endpointRecipesFrom_covers host catalogue tests current anchor proposal listed, rfl⟩⟩

variable (goals : AscriptionGoalTests (names.install host))

def seededEndpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests)
    (names.install host) :=
  fun {_} {_} {_} {_} source =>
    EndpointMergeRecipeCatalogue.tickets names host catalogue profile offers tests
      (fun {_} {_} {_} {_} term => names.generatedEndpointRecipes host catalogue tests seeds term) goals source

theorem seededEndpointLookup_present {body : CutSource scope decls}
    (current : NamedGoal count scope.dimensionCount)
    (registered : CutSource.ascribeBuilt current.annotation body ∈ seeds decls)
    (anchor : names.EraseRoot host (.ascribeBuilt current.annotation body) current.term)
    (proposal : LostEndpointProposal body) (listed : proposal ∈ catalogue body)
    (built : (EndpointMergeRecipe.build names host catalogue profile offers tests
      (⟨current.annotation, body, current.label, rfl, anchor, proposal, listed⟩ :
        names.EndpointMergeRecipe host catalogue current.term) goals).isSome = true) :
    ((EndpointMergeCatalogue.selector (names.seededEndpoints host catalogue profile offers tests seeds goals)).next
      (current.term (decls := decls))).isSome = true :=
  EndpointMergeRecipeCatalogue.selector_present names host catalogue profile offers tests
    (fun {_} {_} {_} {_} source => names.generatedEndpointRecipes host catalogue tests seeds source) goals
    (names.generatedEndpointRecipes_covers host catalogue tests seeds current registered anchor proposal listed) built

def normalizeSeededMerges (source : CutSource scope decls) :
    FinishedReduction (names.rulesFromSeeds host catalogue profile offers tests seeds
      (names.seededEndpoints host catalogue profile offers tests seeds goals)) source :=
  names.normalizeFromSeeds host catalogue profile offers tests seeds
    (names.seededEndpoints host catalogue profile offers tests seeds goals) source

theorem seededMergeConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.rulesFromSeeds host catalogue profile offers tests seeds
      (names.seededEndpoints host catalogue profile offers tests seeds goals)) first next ↔
    SourceConversion (names.jointRules host catalogue profile) first next :=
  names.combinedConversion_iff host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.generatedSpineMerges host catalogue profile offers tests seeds) first next

theorem normalizeSeededMerges_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host)
      (names.normalizeSeededMerges host catalogue profile offers tests seeds goals source).normal =
      observe (names.install host) source :=
  names.normalizeFromSeeds_observe host catalogue profile offers tests seeds
    (names.seededEndpoints host catalogue profile offers tests seeds goals) stable source

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
