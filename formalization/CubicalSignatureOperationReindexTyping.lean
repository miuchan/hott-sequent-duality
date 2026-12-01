import CubicalSignatureOperationReindex

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

open Signature LedgerIteration ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Source" => indexed base lookup
set_option hygiene false in
local notation "Term" => term base lookup C
set_option hygiene false in
local notation "Test" => test base lookup C

section Substitution

variable {scope target : DemandScope.{m,m,m} J}

theorem term_substitute (inputs : DemandSubstitution ((Source).profile C) scope target)
    {i d} (value : DemandTerm ((Source).profile C) scope i d) :
    Term (value.substitutePositive inputs) = (Term value).substitutePositive (fun place => Term (inputs place)) := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih => exact congrArg (DemandTerm.call (R := base.profile C) (operation base lookup op)) (funext ih)

theorem test_substitute (inputs : DemandSubstitution ((Source).profile C) scope target)
    (value : DemandTest ((Source).profile C) scope) :
    Test (value.substitutePositive inputs) = (Test value).substitutePositive (fun place => Term (inputs place)) := by
  cases value with
  | defined body => exact congrArg DemandTest.defined (term_substitute base lookup inputs body)
  | equal left right =>
    exact (congrArg (fun lhs => DemandTest.equal lhs (Term (right.substitutePositive inputs)))
      (term_substitute base lookup inputs left)).trans
      (congrArg (DemandTest.equal ((Term left).substitutePositive (fun place => Term (inputs place))))
        (term_substitute base lookup inputs right))

end Substitution

def oldGuard : ∀ {arity} (ctx : Context Source arity), (context base lookup ctx).Guard → ctx.Guard
  | _, .empty, impossible => impossible.elim
  | _, .extend before fields, guard =>
    match (show Sum (context base lookup before).Guard {place // ((fields place).map (index base lookup)).isSome}
      from guard) with
    | .inl earlier => .inl (oldGuard before earlier)
    | .inr place => .inr ⟨place.val, by simpa only [Option.isSome_map] using place.property⟩

theorem oldGuard_onto {arity} (ctx : Context Source arity) :
    ∀ old : ctx.Guard, ∃ next : (context base lookup ctx).Guard, oldGuard base lookup ctx next = old := by
  induction ctx with
  | empty => intro impossible; exact impossible.elim
  | extend before fields ih =>
    intro old
    rcases old with earlier | ⟨slot, present⟩
    · obtain ⟨next, same⟩ := ih earlier
      exact ⟨.inl next, congrArg Sum.inl same⟩
    · exact ⟨.inr ⟨slot, by simpa only [Option.isSome_map] using present⟩, rfl⟩

/-- Guard transport keeps the actual dependent field and its comparison. -/
theorem context_test {arity} (ctx : Context Source arity) (tag : (context base lookup ctx).Guard) :
    (context base lookup ctx).test C tag = Test (ctx.test C (oldGuard base lookup ctx tag)) := by
  induction ctx with
  | empty => exact tag.elim
  | @extend prior I sort cube earlier fields ih =>
    let weaken : DemandSubstitution ((Source).profile C) prior.scope (Arity.extend prior I sort cube).scope :=
      fun place => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl place)
    rcases tag with before | written
    · simp only [context, Context.test, oldGuard]
      rw [ih before]
      exact (test_substitute base lookup weaken (earlier.test C (oldGuard base lookup earlier before))).symm
    · let present : (fields written.val).isSome := by simpa only [Option.isSome_map] using written.property
      let first := (fields written.val).get present
      have exactField : ((fields written.val).map (index base lookup)).get written.property =
          index base lookup first := Option.get_map
      let weakenNew : DemandSubstitution (base.profile C) prior.scope (Arity.extend prior I sort cube).scope :=
        fun place => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl place)
      let request (fibre : IndexAt base prior.scope (sort written.val) (cube written.val)) :
          DemandTest (base.profile C) (Arity.extend prior I sort cube).scope :=
        .equal (.project fibre.project (.restrict fibre.restrict (DemandTerm.var
          (scope := (Arity.extend prior I sort cube).scope) (.inr written.val))))
          ((fibre.expected.lower C).substitutePositive weakenNew)
      change request (((fields written.val).map (index base lookup)).get written.property) = _
      rw [exactField]
      simp only [Context.test, oldGuard, test, term]
      apply congrArg (DemandTest.equal
        (.project first.project (.restrict first.restrict (DemandTerm.var
          (scope := (Arity.extend prior I sort cube).scope) (.inr written.val)))))
      exact (congrArg (fun value => value.substitutePositive weakenNew)
        (lower_code base lookup first.expected)).trans
        (term_substitute base lookup weaken (first.expected.lower C)).symm

theorem guard_substitute {arity} (ctx : Context Source arity)
    {scope : DemandScope.{m,m,m} J} (inputs : DemandSubstitution ((Source).profile C) arity.scope scope)
    (tag : (context base lookup ctx).Guard) :
    ((context base lookup ctx).test C tag).substitutePositive (fun place => Term (inputs place)) =
      Test ((ctx.test C (oldGuard base lookup ctx tag)).substitutePositive inputs) := by
  rw [context_test]
  exact (test_substitute base lookup inputs _).symm

theorem assumption {arity} (ctx : Context Source arity)
    {query : DemandTest ((Source).profile C) arity.scope}
    (declared : DeclarativeRaw.PrefixAssumptions C ctx query) :
    DeclarativeRaw.PrefixAssumptions C (context base lookup ctx) (Test query) := by
  obtain ⟨old, rfl⟩ := declared
  obtain ⟨tag, eq⟩ := oldGuard_onto base lookup ctx old
  exact ⟨tag, (context_test base lookup ctx tag).trans (congrArg (fun slot => Test (ctx.test C slot)) eq)⟩

variable (original : Domains Source) (target : Domains base)
  (domains : ∀ op, target.context (operation base lookup op) = context base lookup (original.context op))

include domains in
/-- Preserve the full dependent guard calculus at every constructor
    application whose actual argument context is transported exactly. -/
theorem entails {scope : DemandScope.{m,m,m} J}
    {old : DemandTest ((Source).profile C) scope → Prop} {new : DemandTest (base.profile C) scope → Prop}
    (hypotheses : ∀ query, old query → new (Test query))
    {query : DemandTest ((Source).profile C) scope} (derivation : DemandTest.Entails (original.templates C) old query) :
    DemandTest.Entails (target.templates C) new (Test query) := by
  induction derivation with
  | hyp guard => exact .hyp (hypotheses _ guard)
  | lexical name => exact .lexical name
  | leftDefined _ ih => exact .leftDefined ih
  | rightDefined _ ih => exact .rightDefined ih
  | reflexive _ ih => exact .reflexive ih
  | symmetric _ ih => exact .symmetric ih
  | transitive _ _ before after => exact .transitive before after
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | application op args _ _ entries guards =>
    refine DemandTest.Entails.application (templates := target.templates C) (assumptions := new)
      (operation base lookup op) (fun place => Term (args place)) entries ?_
    have supplied : ∀ tag : (context base lookup (original.context op)).Guard,
        DemandTest.Entails (target.templates C) new
          (((context base lookup (original.context op)).test C tag).substitutePositive (fun place => Term (args place))) := by
      intro tag
      have selected := guard_substitute base lookup (original.context op) args tag
      exact Eq.mpr (congrArg (DemandTest.Entails (target.templates C) new) selected)
        (guards (oldGuard base lookup (original.context op) tag))
    exact Eq.mpr (congrArg (fun ctx : Context base (base.head (operation base lookup op)).inputs =>
      ∀ tag : ctx.Guard, DemandTest.Entails (target.templates C) new
        ((ctx.test C tag).substitutePositive (fun place => Term (args place)))) (domains op)) supplied
  | congruence op before after _ _ defined same =>
    exact DemandTest.Entails.congruence (templates := target.templates C) (assumptions := new)
      (operation base lookup op) (fun place => Term (before place)) (fun place => Term (after place)) defined same

include domains in
theorem licensed {scope : DemandScope.{m,m,m} J}
    {old : DemandTest ((Source).profile C) scope → Prop} {new : DemandTest (base.profile C) scope → Prop}
    (hypotheses : ∀ query, old query → new (Test query))
    {i d} {value : Code Source scope i d} (checked : value.Licensed original C old) :
    (code base lookup value).Licensed target C new := by
  induction checked with
  | var name => exact .var name
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | apply op args _ required ih =>
    refine Code.Licensed.apply (operation base lookup op) (fun place => code base lookup (args place)) ih ?_
    let ctx := original.context op
    let oldInputs : DemandSubstitution ((Source).profile C) (((Source).profile C).scopeOf op) scope :=
      fun place => (args place).lower C
    have sameInputs : (fun place => (code base lookup (args place)).lower C) = (fun place => Term (oldInputs place)) :=
      funext (fun place => lower_code base lookup (args place))
    have supplied : ∀ tag : (context base lookup ctx).Guard,
        new (((context base lookup ctx).test C tag).substitutePositive (fun place => (code base lookup (args place)).lower C)) := by
      intro tag
      have matched := (congrArg (((context base lookup ctx).test C tag).substitutePositive) sameInputs).trans
        (guard_substitute base lookup ctx oldInputs tag)
      exact Eq.mpr (congrArg new matched) (hypotheses _ (required (oldGuard base lookup ctx tag)))
    change ∀ tag : (target.context (operation base lookup op)).Guard, _
    rw [domains op]
    exact supplied

include domains in
theorem licensed_in_context {arity} (ctx : Context Source arity)
    {i d} {value : Code Source arity.scope i d}
    (checked : value.Licensed original C
      (DemandTest.Entails (original.templates C) (DeclarativeRaw.PrefixAssumptions C ctx))) :
    (code base lookup value).Licensed target C
      (DemandTest.Entails (target.templates C) (DeclarativeRaw.PrefixAssumptions C (context base lookup ctx))) :=
  licensed base lookup original target domains
    (fun _ => entails base lookup original target domains (fun _ => assumption base lookup ctx)) checked

include domains in
theorem licensed_equation {i d} (written : Equation Source i d)
    (checked : written.result.Licensed original C
      (DemandTest.Entails (original.templates C) (DeclarativeRaw.PrefixAssumptions C (original.context written.op)))) :
    let expanded := equation base lookup written
    expanded.result.Licensed target C
      (DemandTest.Entails (target.templates C) (DeclarativeRaw.PrefixAssumptions C (target.context expanded.op))) := by
  have transported := licensed_in_context base lookup original target domains (original.context written.op) checked
  dsimp [equation]
  rw [domains written.op]
  exact transported

theorem code_id {scope : DemandScope.{m,m,m} J} {i d} (value : Code base scope i d) :
    code base id value = value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply op) (funext ih)

theorem context_id {arity} (ctx : Context base arity) : context base id ctx = ctx := by
  induction ctx with
  | empty => rfl
  | extend earlier fields ih =>
    simp only [context, ih]
    apply congrArg (Context.extend earlier)
    funext place
    cases fields place with
    | none => rfl
    | some index =>
      exact congrArg some (congrArg (IndexAt.mk index.parent index.indexCube index.project index.restrict)
        (code_id base index.expected))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex
