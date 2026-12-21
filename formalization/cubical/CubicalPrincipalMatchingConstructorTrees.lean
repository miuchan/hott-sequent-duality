import CubicalPrincipalMatchingCaseCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace PositiveExpr.Eval

variable {Y : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {Γ : DemandScope.{m,m,m} J} {env : Γ.Env Y}

private def CallWitness : ∀ {i d}, PositiveExpr R Γ i d → (Y.carrier i).At d → Prop
  | _, _, .call op arguments, value =>
    ∃ row : records.Row op, (∀ slot, Eval records env (arguments slot) (records.input row slot)) ∧
      records.output row = value
  | _, _, _, _ => True

private theorem callWitness {i d} {expr : PositiveExpr R Γ i d} {value : (Y.carrier i).At d}
    (evaluated : Eval records env expr value) : CallWitness (records := records) (env := env) expr value := by
  cases evaluated
  case call _ row _ inputs => exact ⟨row, inputs, rfl⟩
  all_goals exact True.intro

theorem inspectCall {op} {arguments : ∀ slot, PositiveExpr R Γ (R.inputSort op slot) (R.inputCube op slot)}
    {value : (Y.carrier (R.outputSort op)).At (R.outputCube op)}
    (evaluated : Eval records env (.call op arguments) value) :
    ∃ row : records.Row op, (∀ slot, Eval records env (arguments slot) (records.input row slot)) ∧
      records.output row = value :=
  callWitness evaluated

theorem inspectLet {i d k e} {bound : PositiveExpr R Γ i d} {body : PositiveExpr R (Γ.bindValue i d) k e}
    {result : (Y.carrier k).At e} (evaluated : Eval records env (.letValue bound body) result) :
    ∃ value, Eval records env bound value ∧ Eval records (env.bindValue value) body result := by
  cases evaluated with
  | letValue evaluatedBound evaluatedBody => exact ⟨_, evaluatedBound, evaluatedBody⟩

end PositiveExpr.Eval

/-- Well-founded recursive constructor trees. A later branch can inspect the
actual result of a recursive input under lexical binding, then run a different
constructor profile with its own recursive children. -/
inductive ConstructorTree (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) :
    DemandScope.{m,m,m} J → J.Obj → Nat → Type (m + 1) where
  | atom {Γ i d} : PositiveExpr R Γ i d → ConstructorTree R Γ i d
  | apply {Γ} (op : R.Operation)
      (children : ∀ slot : R.Slot op, ConstructorTree R Γ (R.inputSort op slot) (R.inputCube op slot)) :
      ConstructorTree R Γ (R.outputSort op) (R.outputCube op)
  | bind {Γ i d k e} (bound : ConstructorTree R Γ i d) (body : ConstructorTree R (Γ.bindValue i d) k e) :
      ConstructorTree R Γ k e
  | select {Γ i d k e} (selector : ConstructorTree R Γ i d) (Branch : Type m)
      (label : Branch → PositiveExpr R Γ i d) (body : Branch → ConstructorTree R Γ k e) :
      ConstructorTree R Γ k e

namespace ConstructorTree

/-- Marks retain a choice in each recursive subterm, including all children
of an infinitary application. The marks themselves stay in the small universe. -/
def Mark : ∀ {Γ i d}, ConstructorTree R Γ i d → Type m
  | _, _, _, .atom _ => PUnit
  | _, _, _, .apply op children => ∀ slot : R.Slot op, (children slot).Mark
  | _, _, _, .bind bound body => bound.Mark × body.Mark
  | _, _, _, .select selector Branch _ body => (branch : Branch) × (selector.Mark × (body branch).Mark)

def core : ∀ {Γ i d} (tree : ConstructorTree R Γ i d), tree.Mark → PositiveExpr R Γ i d
  | _, _, _, .atom expr, _ => expr
  | _, _, _, .apply op children, mark => .call op fun slot => (children slot).core (mark slot)
  | _, _, _, .bind bound body, mark => .letValue (bound.core mark.1) (body.core mark.2)
  | _, _, _, .select _ _ _ body, mark => (body mark.1).core mark.2.2

def Checks : ∀ {Γ i d} (tree : ConstructorTree R Γ i d), tree.Mark → Type m
  | _, _, _, .atom _, _ => PEmpty
  | _, _, _, .apply op children, mark => (slot : R.Slot op) × (children slot).Checks (mark slot)
  | _, _, _, .bind bound body, mark => Sum (bound.Checks mark.1) (body.Checks mark.2)
  | _, _, _, .select selector _ label body, mark =>
    let selected := PositiveTest.equal (selector.core mark.2.1) (label mark.1)
    Sum selected.Checks (Sum (selector.Checks mark.2.1) ((body mark.1).Checks mark.2.2))

def check : ∀ {Γ i d} (tree : ConstructorTree R Γ i d) (mark : tree.Mark),
    tree.Checks mark → DemandTest R Γ
  | _, _, _, .atom _, _, site => PEmpty.elim site
  | _, _, _, .apply _ children, mark, site => (children site.1).check (mark site.1) site.2
  | _, _, _, .bind bound body, mark, site =>
    match (show Sum (bound.Checks mark.1) (body.Checks mark.2) from site) with
    | .inl part => bound.check mark.1 part
    | .inr part => (body.check mark.2 part).substitutePositive
        (DemandSubstitution.bindValue (bound.core mark.1).compile)
  | _, _, _, .select selector _ label body, mark, site =>
    let selected := PositiveTest.equal (selector.core mark.2.1) (label mark.1)
    match (show Sum selected.Checks (Sum (selector.Checks mark.2.1) ((body mark.1).Checks mark.2.2))
      from site) with
    | .inl part => selected.check part
    | .inr (.inl part) => selector.check mark.2.1 part
    | .inr (.inr part) => (body mark.1).check mark.2.2 part

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

/-- Direct strict evaluation, independent of the lowering. In particular a
branch label and selector must evaluate to a single actual common value. -/
def Evaluates : ∀ {Γ i d} (tree : ConstructorTree R Γ i d), tree.Mark → Γ.Env Y → (Y.carrier i).At d → Prop
  | _, _, _, .atom expr, _, env, value => expr.Eval records env value
  | _, _, _, .apply op children, mark, env, value =>
    ∃ row : records.Row op, (∀ slot, Evaluates (children slot) (mark slot) env (records.input row slot)) ∧
      records.output row = value
  | _, _, _, .bind bound body, mark, env, value =>
    ∃ intermediate, Evaluates bound mark.1 env intermediate ∧
      Evaluates body mark.2 (env.bindValue intermediate) value
  | _, _, _, .select selector _ label body, mark, env, value =>
    (∃ index, Evaluates selector mark.2.1 env index ∧ (label mark.1).Eval records env index) ∧
      Evaluates (body mark.1) mark.2.2 env value

/-- The compiled expression and all its checks capture the given marked
recursive evaluation at the same member, including under lexical binding. -/
theorem evaluates_iff (functional : LedgerIteration.TargetEvaluation.Functional records)
    {Γ : DemandScope.{m,m,m} J} {i d} (tree : ConstructorTree R Γ i d) :
    ∀ (mark : tree.Mark) (env : Γ.Env Y) (value : (Y.carrier i).At d),
      tree.Evaluates records mark env value ↔
      (tree.core mark).Eval records env value ∧ ∀ site, (tree.check mark site).Holds records env := by
  induction tree with
  | atom expr =>
    intro mark env value
    exact ⟨fun evaluation => ⟨evaluation, fun site => PEmpty.elim site⟩, And.left⟩
  | apply op children ih =>
    intro mark env value
    constructor
    · rintro ⟨row, childrenEval, same⟩
      have evaluated := fun slot => (ih slot (mark slot) env (records.input row slot)).mp (childrenEval slot)
      exact ⟨same ▸ PositiveExpr.Eval.call _ row (fun slot => (evaluated slot).1),
        fun site => (evaluated site.1).2 site.2⟩
    · rintro ⟨evaluation, checks⟩
      obtain ⟨row, evaluated, same⟩ := evaluation.inspectCall
      exact ⟨row, fun slot => (ih slot (mark slot) env (records.input row slot)).mpr
        ⟨evaluated slot, fun part => checks ⟨slot, part⟩⟩, same⟩
  | bind bound body fromBound fromBody =>
    intro mark env value
    constructor
    · rintro ⟨actual, boundEval, bodyEval⟩
      have boundCompiled := (fromBound mark.1 env actual).mp boundEval
      have bodyCompiled := (fromBody mark.2 (env.bindValue actual) value).mp bodyEval
      refine ⟨.letValue boundCompiled.1 bodyCompiled.1, ?_⟩
      rintro (part | part)
      · exact boundCompiled.2 part
      · exact (DemandTest.holds_substitutePositive_iff _
          (DemandSubstitution.bindValue_eval boundCompiled.1.compile) functional (body.check mark.2 part)).mpr
          (bodyCompiled.2 part)
    · rintro ⟨evaluation, checks⟩
      obtain ⟨actual, boundCompiled, bodyCompiled⟩ := evaluation.inspectLet
      refine ⟨actual, (fromBound mark.1 env actual).mpr ⟨boundCompiled, fun part => checks (Sum.inl part)⟩,
        (fromBody mark.2 (env.bindValue actual) value).mpr ⟨bodyCompiled, fun part => ?_⟩⟩
      exact (DemandTest.holds_substitutePositive_iff _
        (DemandSubstitution.bindValue_eval boundCompiled.compile) functional (body.check mark.2 part)).mp
        (checks (Sum.inr part))
  | select selector Branch label body fromSelector fromBody =>
    intro mark env value
    let selected := PositiveTest.equal (selector.core mark.2.1) (label mark.1)
    constructor
    · rintro ⟨⟨index, selectorEval, labelEval⟩, bodyEval⟩
      have selectorCompiled := (fromSelector mark.2.1 env index).mp selectorEval
      have bodyCompiled := (fromBody mark.1 mark.2.2 env value).mp bodyEval
      have matched := (PositiveTest.holds_iff_checks records env functional selected).mp
        ⟨index, selectorCompiled.1, labelEval⟩
      refine ⟨bodyCompiled.1, ?_⟩
      rintro (part | (part | part))
      · exact matched part
      · exact selectorCompiled.2 part
      · exact bodyCompiled.2 part
    · rintro ⟨bodyCompiled, checks⟩
      have matched := (PositiveTest.holds_iff_checks records env functional selected).mpr
        (fun part => checks (Sum.inl part))
      obtain ⟨index, selectorCompiled, labelEval⟩ := matched
      exact ⟨⟨index, (fromSelector mark.2.1 env index).mpr
        ⟨selectorCompiled, fun part => checks (Sum.inr (Sum.inl part))⟩, labelEval⟩,
        (fromBody mark.1 mark.2.2 env value).mpr
          ⟨bodyCompiled, fun part => checks (Sum.inr (Sum.inr part))⟩⟩

/-- Collect both the selection checks and the strict lexical checks of the
remaining positive core. -/
def CompilerChecks {Γ : DemandScope.{m,m,m} J} {i d}
    (tree : ConstructorTree R Γ i d) (mark : tree.Mark) :=
  Sum (tree.Checks mark) (tree.core mark).Checks

def compilerCheck {Γ : DemandScope.{m,m,m} J} {i d} (tree : ConstructorTree R Γ i d) (mark : tree.Mark) :
    tree.CompilerChecks mark → DemandTest R Γ
  | .inl site => tree.check mark site
  | .inr site => (tree.core mark).check site

theorem evaluates_iff_compiled (functional : LedgerIteration.TargetEvaluation.Functional records)
    {Γ : DemandScope.{m,m,m} J} {i d} (tree : ConstructorTree R Γ i d)
    (mark : tree.Mark) (env : Γ.Env Y) (value : (Y.carrier i).At d) :
    tree.Evaluates records mark env value ↔ DemandTerm.Eval records env (tree.core mark).compile value ∧
      ∀ site, (tree.compilerCheck mark site).Holds records env := by
  constructor
  · intro evaluated
    obtain ⟨core, selections⟩ := (tree.evaluates_iff records functional mark env value).mp evaluated
    refine ⟨core.compile, ?_⟩
    rintro (site | site)
    · exact selections site
    · exact core.holds_checks functional site
  · rintro ⟨compiled, checks⟩
    exact (tree.evaluates_iff records functional mark env value).mpr
      ⟨(tree.core mark).eval_of_checks functional env value compiled (fun site => checks (Sum.inr site)),
        fun site => checks (Sum.inl site)⟩

end ConstructorTree

end NatCubical.Glue.Sections.PrincipalMatching
