import CubicalSignatureGuardTransitivity
import CubicalFiniteHornSaturation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardCongruence

open BoundSides (CubeSub)
open ConstructorOperands
open DemandComparison (Packed pack)
open GuardTransitivity (Known edges Edge ends)
open FiniteHornSaturation (Rule Closure Derives)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

private theorem literal {basis : List (DemandTest R scope)} {test : DemandTest R scope} (read : test ∈ basis) :
    Known basis test := by
  cases test with
  | defined term => exact read
  | equal first next =>
    exact .edge (Or.inl (List.mem_filterMap.mpr ⟨_, read, rfl⟩))

private theorem reversePath {basis : List (DemandTest R scope)} {x y : Packed R scope}
    (path : FiniteGuardPaths.Path (Edge basis) x y) : FiniteGuardPaths.Path (Edge basis) y x := by
  induction path with
  | edge direct => exact .edge direct.symm
  | trans _ _ before after => exact .trans after before

private theorem forwardEdge {basis derived : List (DemandTest R scope)}
    (includes : ∀ test ∈ basis, Known derived test) {x y : Packed R scope} (read : (x,y) ∈ edges basis) :
    FiniteGuardPaths.Path (Edge derived) x y := by
  obtain ⟨test, premise, aligns⟩ := List.mem_filterMap.mp read
  cases test with
  | defined _ => cases aligns
  | equal first next =>
    have same := Option.some.inj aligns
    cases same
    exact includes _ premise

private theorem path_cut {basis derived : List (DemandTest R scope)} (includes : ∀ test ∈ basis, Known derived test)
    {x y : Packed R scope} (path : FiniteGuardPaths.Path (Edge basis) x y) : FiniteGuardPaths.Path (Edge derived) x y := by
  induction path with
  | edge one =>
    rcases one with direct | reversed
    · exact forwardEdge includes direct
    · exact reversePath (forwardEdge includes reversed)
  | trans _ _ before after => exact .trans before after

/-- The path solver supplies the reusable background between each two
    structural rule firings, even for equalities derived in prior rounds. -/
def closure (testEq : DecidableEq (DemandTest R scope)) : Closure (DemandTest R scope) where
  known := Known
  decide := fun basis => GuardTransitivity.decideKnown basis testEq
  literal := literal
  cut includes proof := by
    rename_i goal
    cases goal with
    | defined term => exact includes _ proof
    | equal first next => exact path_cut includes proof

variable (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)

/-- Each generated rule has a scope-polymorphic proof constructor from
    the user-visible, typed guard entailment system. -/
structure VerifiedRule where
  rule : Rule (DemandTest R scope)
  sound : ∀ {hypotheses : DemandTest R scope → Prop},
    (∀ test ∈ rule.premises, DemandTest.Entails templates hypotheses test) →
      DemandTest.Entails templates hypotheses rule.result

variable (slots : ∀ op : R.Operation, Layout (R.Slot op))

def children : ∀ {i d}, DemandTerm R scope i d → List (Packed R scope)
  | _, _, .var _ => []
  | _, _, .restrict _ term => pack term :: children term
  | _, _, .project _ term => pack term :: children term
  | _, _, .call op arguments => (List.ofFn fun i => pack (arguments ((slots op).slot i)) ::
      children (arguments ((slots op).slot i))).flatten

private def testTerms : DemandTest R scope → List (Packed R scope)
  | .defined term => pack term :: children slots term
  | .equal first next => (pack first :: children slots first) ++ (pack next :: children slots next)

def vocabulary (basis : List (DemandTest R scope)) (goal : DemandTest R scope) : List (Packed R scope) :=
  (goal :: basis).flatMap (testTerms slots)

private def reflexiveRule {i d} (term : DemandTerm R scope i d) : VerifiedRule (scope := scope) templates :=
  ⟨⟨[.defined term], .equal term term⟩,
    fun defined => .reflexive (defined _ (List.mem_cons_self ..))⟩

private def definedLeftRule {i d} (first next : DemandTerm R scope i d) : VerifiedRule (scope := scope) templates :=
  ⟨⟨[.equal first next], .defined first⟩,
    fun evidence => .leftDefined (evidence _ (List.mem_cons_self ..))⟩

private def definedRightRule {i d} (first next : DemandTerm R scope i d) : VerifiedRule (scope := scope) templates :=
  ⟨⟨[.equal first next], .defined next⟩,
    fun evidence => .rightDefined (evidence _ (List.mem_cons_self ..))⟩

private def restrictRule {i d e} (sub : CubeSub d e) (first next : DemandTerm R scope i d) : VerifiedRule (scope := scope) templates :=
  ⟨⟨[.equal first next], .equal (.restrict sub first) (.restrict sub next)⟩,
    fun evidence => .restrict sub (evidence _ (List.mem_cons_self ..))⟩

private def projectRule {i k d} (arrow : J.Hom i k) (first next : DemandTerm R scope i d) : VerifiedRule (scope := scope) templates :=
  ⟨⟨[.equal first next], .equal (.project arrow first) (.project arrow next)⟩,
    fun evidence => .project arrow (evidence _ (List.mem_cons_self ..))⟩

private def callRule (op : R.Operation)
    (first next : DemandSubstitution R (R.scopeOf op) scope) : VerifiedRule (scope := scope) templates where
  rule := ⟨.defined (.call op first) :: List.ofFn (fun i =>
    .equal (first ((slots op).slot i)) (next ((slots op).slot i))), .equal (.call op first) (.call op next)⟩
  sound evidence := by
    apply DemandTest.Entails.congruence op first next (evidence _ (List.mem_cons_self ..))
    intro slot
    apply evidence
    refine List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨(slots op).number slot, ?_⟩)
    rw [(slots op).slot_number slot]

private def checkCube (first next : CubeSub d e) : Decidable (first = next) :=
  match Finite.all d (fun i => first i = next i) (fun _ => inferInstance) with
  | .isTrue agrees => .isTrue (funext agrees)
  | .isFalse different => .isFalse fun agrees => different (congrFun agrees)

variable (sortEq : DecidableEq J.Obj) (arrowEq : ∀ i k, DecidableEq (J.Hom i k)) (opEq : DecidableEq R.Operation)

private def sides (before after : Packed R scope) : List (VerifiedRule (scope := scope) templates) := by
  rcases before with ⟨i, d, first⟩
  rcases after with ⟨j, e, next⟩
  letI := sortEq
  by_cases sorts : i = j
  · subst j
    by_cases cubes : d = e
    · subst e
      exact [definedLeftRule templates first next, definedRightRule templates first next]
    · exact []
  · exact []

private def congruence (before after : Packed R scope) : List (VerifiedRule (scope := scope) templates) := by
  rcases before with ⟨i, d, first⟩
  rcases after with ⟨j, e, next⟩
  letI := sortEq
  letI := opEq
  cases first <;> cases next
  case restrict.restrict before left probe source right change =>
    by_cases sorts : i = j
    · subst j
      by_cases final : d = e
      · subst e
        by_cases initial : before = source
        · subst source
          cases checkCube probe change with
          | isTrue equal => subst change; exact [restrictRule templates probe left right]
          | isFalse _ => exact []
        · exact []
      · exact []
    · exact []
  case project.project before proj left source project right =>
    by_cases result : i = j
    · subst j
      by_cases cubes : d = e
      · subst e
        by_cases sorts : before = source
        · subst source
          cases arrowEq _ _ proj project with
          | isTrue equal => subst project; exact [projectRule templates proj left right]
          | isFalse _ => exact []
        · exact []
      · exact []
    · exact []
  case call.call first left next right =>
    by_cases same : first = next
    · subst next
      exact [callRule templates slots first left right]
    · exact []
  all_goals exact []

variable (tests : ∀ op, List (templates.Index op))
  (allTests : ∀ op guard, guard ∈ tests op)

private def applicationDefined (op : R.Operation) (args : DemandSubstitution R (R.scopeOf op) scope) :
    VerifiedRule (scope := scope) templates where
  rule := ⟨(List.ofFn fun i => DemandTest.defined (args ((slots op).slot i))) ++
    (tests op).map (fun guard => (templates.test op guard).substitutePositive args), .defined (.call op args)⟩
  sound evidence := by
    apply DemandTest.Entails.application op args
    · intro slot
      apply evidence
      apply List.mem_append.mpr
      refine Or.inl (List.mem_ofFn.mpr ⟨(slots op).number slot, ?_⟩)
      rw [(slots op).slot_number slot]
    · intro guard
      exact evidence _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨guard, allTests op guard, rfl⟩)))

private def definedness : (term : Packed R scope) → VerifiedRule (scope := scope) templates
  | ⟨_, _, .var name⟩ => ⟨⟨[], .defined (.var name)⟩, fun _ => .lexical name⟩
  | ⟨_, _, .restrict sub term⟩ =>
    ⟨⟨[.defined term], .defined (.restrict sub term)⟩,
      fun evidence => .leftDefined (.restrict sub (.reflexive (evidence _ (List.mem_cons_self ..))))⟩
  | ⟨_, _, .project arrow term⟩ =>
    ⟨⟨[.defined term], .defined (.project arrow term)⟩,
      fun evidence => .leftDefined (.project arrow (.reflexive (evidence _ (List.mem_cons_self ..))))⟩
  | ⟨_, _, .call op args⟩ => applicationDefined templates slots tests allTests op args

/-- Generate rules on the finite vocabulary. An application-definedness
    rule may ask for a guard outside it, but that guard can enter the
    closure only by a written premise or the background equality rules. -/
def generate (terms : List (Packed R scope)) : List (VerifiedRule (scope := scope) templates) :=
  (terms.flatMap fun term => [definedness templates slots tests allTests term, reflexiveRule templates term.2.2]) ++
  (terms.flatMap fun first => terms.flatMap fun next =>
    sides templates sortEq first next ++ congruence templates slots sortEq arrowEq opEq first next)

/-- The generated calculus includes the definedness consequence for
    every typed equality between two listed subterms. -/
theorem right_rule_listed {i d} (first next : DemandTerm R scope i d) (terms : List (Packed R scope))
    (front : pack first ∈ terms) (back : pack next ∈ terms) :
    (⟨[.equal first next], .defined next⟩ : Rule (DemandTest R scope)) ∈
      (generate templates slots sortEq arrowEq opEq tests allTests terms).map VerifiedRule.rule := by
  apply List.mem_map.mpr
  refine ⟨definedRightRule templates first next, List.mem_append.mpr (Or.inr ?_), rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨pack first, front, List.mem_flatMap.mpr ⟨pack next, back, List.mem_append.mpr (Or.inl ?_)⟩⟩
  simp [sides]

/-- Every pair of listed calls of the same operation has its congruence
    rule, with exactly the generated operand order and definedness. -/
theorem call_rule_listed (op : R.Operation) (first next : DemandSubstitution R (R.scopeOf op) scope) (terms : List (Packed R scope))
    (front : pack (.call op first) ∈ terms) (back : pack (.call op next) ∈ terms) :
    (⟨.defined (.call op first) :: List.ofFn (fun i =>
      .equal (first ((slots op).slot i)) (next ((slots op).slot i))), .equal (.call op first) (.call op next)⟩ : Rule (DemandTest R scope)) ∈
      (generate templates slots sortEq arrowEq opEq tests allTests terms).map VerifiedRule.rule := by
  apply List.mem_map.mpr
  refine ⟨callRule templates slots op first next, List.mem_append.mpr (Or.inr ?_), rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨pack (.call op first), front, List.mem_flatMap.mpr ⟨pack (.call op next), back, List.mem_append.mpr (Or.inr ?_)⟩⟩
  simp [congruence]

section Complete

variable (testEq : DecidableEq (DemandTest R scope)) (basis : List (DemandTest R scope))
  (goal : DemandTest R scope)

abbrev Rules : List (Rule (DemandTest R scope)) :=
  (generate templates slots sortEq arrowEq opEq tests allTests (vocabulary slots basis goal)).map VerifiedRule.rule

def decide : Decidable (Derives (closure testEq) basis (Rules templates slots sortEq arrowEq opEq tests allTests basis goal) goal) :=
  let outcome := FiniteHornSaturation.saturate (closure testEq) basis (Rules templates slots sortEq arrowEq opEq tests allTests basis goal)
  match GuardTransitivity.decideKnown outcome.facts testEq goal with
  | .isTrue given => .isTrue ((outcome.exact (closure testEq)).mp given)
  | .isFalse missing => .isFalse fun derivation => missing ((outcome.exact (closure testEq)).mpr derivation)

include templates in
theorem entails {hypotheses : DemandTest R scope → Prop} {conclusion : DemandTest R scope}
    (listed : ∀ test ∈ basis, hypotheses test)
    (derivation : Derives (closure testEq) basis (Rules templates slots sortEq arrowEq opEq tests allTests basis goal) conclusion) :
    DemandTest.Entails templates hypotheses conclusion := by
  induction derivation with
  | original fact => exact .hyp (listed _ fact)
  | forward rule available _ evaluated =>
    obtain ⟨checked, _, same⟩ := List.mem_map.mp available
    cases same
    exact checked.sound evaluated
  | background usingFacts _ read actual =>
    have result := GuardTransitivity.entails_of (templates := templates) usingFacts
      (available := fun test => DemandTest.Entails templates hypotheses test) (fun premise recorded => actual premise recorded) read
    clear read
    induction result with
    | hyp done => exact done
    | lexical order => exact .lexical order
    | leftDefined _ earlier => exact .leftDefined earlier
    | rightDefined _ earlier => exact .rightDefined earlier
    | reflexive _ earlier => exact .reflexive earlier
    | symmetric _ earlier => exact .symmetric earlier
    | transitive _ _ before after => exact .transitive before after
    | restrict sub _ earlier => exact .restrict sub earlier
    | project arrow _ earlier => exact .project arrow earlier
    | application op args _ _ defined valid => exact .application op args defined valid
    | congruence op first next _ _ defined same => exact .congruence op first next defined same

end Complete

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardCongruence
