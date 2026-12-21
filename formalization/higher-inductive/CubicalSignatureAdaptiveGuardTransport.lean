import CubicalSignatureAdaptiveGuardReadings

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

open Signature LedgerIteration ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Small" => OperationReindex.indexed base lookup
set_option hygiene false in
local notation "Move" => OperationReindex.context base lookup

variable (original : Domains Small) (target : Domains base)
  (matchesDomains : ∀ op, target.context (OperationReindex.operation base lookup op) = Move (original.context op))

include matchesDomains in
/-- Transport the actual typed coordinates of a released code and its
    adaptive guards, with no new finite basis at its scope. -/
theorem licensed_reindex {arity : Arity J} (context : Context Small arity)
    {i d} (value : Code Small arity.scope i d)
    (licensed : value.Licensed original C (Writer context)) :
    (OperationReindex.code base lookup value).Licensed target C (Writer (Move context)) :=
  OperationReindex.licensed base lookup original target matchesDomains
    (fun query read => written_reindex base lookup context query read) licensed

include matchesDomains in
/-- All actual fields of a dependent prefix reindex together with
    their individually witnessed guard computations. -/
theorem prefixes_reindex {arity : Arity J} (context : Context Small arity)
    (licensed : PrefixReads (C := C) original context) :
    PrefixReads (C := C) target (Move context) := by
  induction context with
  | empty => exact True.intro
  | @extend prior I sort cube earlier fields ih =>
    refine ⟨ih licensed.1, ?_⟩
    intro label
    let oldLabel : {i // (fields i).isSome} := ⟨label.val, by simpa only [Option.isSome_map] using label.property⟩
    let oldIndex := (fields oldLabel.val).get oldLabel.property
    have same : ((fields label.val).map (OperationReindex.index base lookup)).get label.property =
        OperationReindex.index base lookup oldIndex := Option.get_map
    change (((fields label.val).map (OperationReindex.index base lookup)).get label.property).expected.Licensed
      target C (Writer (Move earlier))
    rw [same]
    exact licensed_reindex base lookup original target matchesDomains earlier oldIndex.expected (licensed.2 oldLabel)

include matchesDomains in
/-- An actual written observation retains the guard proof of its
    right-hand side in the reindexed subject's exact full context. -/
theorem equation_reindex {i d} (equation : Equation Small i d)
    (licensed : equation.result.Licensed original C (Writer (original.context equation.op))) :
    let moved := OperationReindex.equation base lookup equation
    moved.result.Licensed target C (Writer (target.context moved.op)) := by
  have proof := licensed_reindex base lookup original target matchesDomains
    (original.context equation.op) equation.result licensed
  dsimp only [OperationReindex.equation]
  rw [matchesDomains equation.op]
  exact proof

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards
