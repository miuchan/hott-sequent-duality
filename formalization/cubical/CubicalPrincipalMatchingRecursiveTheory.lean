import CubicalPrincipalMatchingConstructorTrees

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- Recursive equations are formed on a selected fibre context. Their
sides can perform additional nested selection as recursive inputs compute. -/
structure RecursiveDeclaration (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (i : J.Obj) (d : Nat) where
  family : IndexedInputCases R
  branch : family.Case
  Premise : Type m
  test : Premise → PositiveTest R (family.scope branch)
  left : ConstructorTree R (family.scope branch) i d
  right : ConstructorTree R (family.scope branch) i d

namespace RecursiveDeclaration

variable {i d} (decl : RecursiveDeclaration R i d)

def Mark := decl.left.Mark × decl.right.Mark

def compile (mark : decl.Mark) : IndexedDeclaration R i d where
  family := decl.family
  branch := decl.branch
  Premise := Sum decl.Premise (Sum (decl.left.CompilerChecks mark.1) (decl.right.CompilerChecks mark.2))
  test
    | .inl part => decl.test part
    | .inr (.inl site) => .ofDemand (decl.left.compilerCheck mark.1 site)
    | .inr (.inr site) => .ofDemand (decl.right.compilerCheck mark.2 site)
  left := decl.left.core mark.1
  right := decl.right.core mark.2

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def Context (mark : decl.Mark) (env : (decl.family.scope decl.branch).Env Y) : Prop :=
  (decl.family.inputs decl.branch).Valid records env ∧
    decl.family.Active records decl.branch env ∧
    (∀ part, (decl.test part).Holds records env) ∧
    (∀ site, (decl.left.compilerCheck mark.1 site).Holds records env) ∧
    ∀ site, (decl.right.compilerCheck mark.2 site).Holds records env

/-- The compiled premises express the selected dependent input context,
the written premises, and both traces' exact computation checks. -/
theorem premises_iff (functional : LedgerIteration.TargetEvaluation.Functional records)
    (mark : decl.Mark) (env : (decl.family.scope decl.branch).Env Y) :
    (∀ part, ((decl.compile mark).compile.compile.test part).Holds records env) ↔
      decl.Context records mark env := by
  refine (((decl.compile mark).compile).premises_iff records functional env).trans ?_
  have active := decl.family.branchGuards_iff records functional decl.branch env
  constructor
  · rintro ⟨valid, premises⟩
    exact ⟨valid, active.mp fun site => premises (Sum.inl site),
      fun part => premises (Sum.inr (Sum.inl part)),
      fun site => (PositiveTest.ofDemand_holds_iff records env _).mp
        (premises (Sum.inr (Sum.inr (Sum.inl site)))),
      fun site => (PositiveTest.ofDemand_holds_iff records env _).mp
        (premises (Sum.inr (Sum.inr (Sum.inr site))))⟩
  · rintro ⟨valid, selected, written, first, next⟩
    refine ⟨valid, ?_⟩
    rintro (branch | (part | (site | site)))
    · exact active.mpr selected branch
    · exact written part
    · exact (PositiveTest.ofDemand_holds_iff records env _).mpr (first site)
    · exact (PositiveTest.ofDemand_holds_iff records env _).mpr (next site)

end RecursiveDeclaration

structure RecursiveTheory (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Rule : J.Obj → Nat → Type m
  declare : ∀ {i d}, Rule i d → RecursiveDeclaration R i d

namespace RecursiveTheory

variable (theory : RecursiveTheory R)

def compileIndexed : IndexedTheory R where
  Rule i d := (rule : theory.Rule i d) × (theory.declare rule).Mark
  declare rule := (theory.declare rule.1).compile rule.2

abbrev compile : Theory R := theory.compileIndexed.compile.compile

/-- Under the written hypotheses in the selected dependent fibre,
every recursively evaluated instance agrees at its actual result. -/
def Models {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d),
    let decl := theory.declare rule
    ∀ env : decl.family.AcceptedInput records decl.branch,
      (∀ part, (decl.test part).Holds records env.val.val) →
      ∀ (mark : decl.Mark) {first next},
        decl.left.Evaluates records mark.1 env.val.val first →
        decl.right.Evaluates records mark.2 env.val.val next → first = next

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

theorem whereDefined_iff (functional : LedgerIteration.TargetEvaluation.Functional records) :
    theory.compile.WhereDefined records ↔ theory.Models records := by
  constructor
  · intro model i d rule decl env written mark first next evidenceLeft evidenceRight
    obtain ⟨evalLeft, checkLeft⟩ :=
      (decl.left.evaluates_iff_compiled records functional mark.1 env.val.val first).mp evidenceLeft
    obtain ⟨evalRight, checkRight⟩ :=
      (decl.right.evaluates_iff_compiled records functional mark.2 env.val.val next).mp evidenceRight
    exact model ⟨rule, mark⟩ env.val.val
      ((decl.premises_iff records functional mark env.val.val).mpr
        ⟨env.val.property, env.property, written, checkLeft, checkRight⟩)
      evalLeft evalRight
  · intro model i d rule env premises first next evalLeft evalRight
    let decl := theory.declare rule.1
    obtain ⟨valid, active, written, checkLeft, checkRight⟩ :=
      (decl.premises_iff records functional rule.2 env).mp premises
    exact model rule.1 ⟨⟨env, valid⟩, active⟩ written rule.2
      ((decl.left.evaluates_iff_compiled records functional rule.2.1 env first).mpr ⟨evalLeft, checkLeft⟩)
      ((decl.right.evaluates_iff_compiled records functional rule.2.2 env next).mpr ⟨evalRight, checkRight⟩)

theorem guarded_models_iff (functional : LedgerIteration.TargetEvaluation.Functional records) :
    theory.compile.withDefinedPremises.Models records ↔ theory.Models records := by
  refine Iff.trans ?_ (theory.whereDefined_iff records functional)
  constructor
  · intro model i d rule env premises first next evalLeft evalRight
    have guarded : ∀ part, ((theory.compile.withDefinedPremises.declare rule).test part).Holds records env := by
      rintro (written | side)
      · exact premises written
      · cases side
        · exact ⟨first, evalLeft⟩
        · exact ⟨next, evalRight⟩
    obtain ⟨common, commonLeft, commonRight⟩ := model rule env guarded
    exact (LedgerIteration.TargetEvaluation.unique records env functional
      (theory.compile.declare rule).left evalLeft commonLeft).trans
      (LedgerIteration.TargetEvaluation.unique records env functional
        (theory.compile.declare rule).right commonRight evalRight)
  · intro model
    apply theory.compile.withDefinedPremises.models_of_defined (theory.compile.withDefinedPremises_defined records)
    intro i d rule env premises first next evalLeft evalRight
    exact model rule env (fun part => premises (Sum.inl part)) evalLeft evalRight

/-- The actual scheduled canonical source satisfies the recursively
evaluated equations in the selected fibres. -/
theorem canonical_models (seed : LedgerIteration.State R) :
    theory.Models (theory.compile.canonicalRecords seed) :=
  (theory.whereDefined_iff _ (theory.compile.canonical_full seed).functional).mp
    (theory.compile.canonical_where_defined seed)

/-- Strict relative initiality is inherited by models stated directly in
the recursive grammar, on exactly the same canonical underlying diagram. -/
theorem canonical_relative_property (seed : LedgerIteration.State R)
    (full : LedgerIteration.FullTarget records seed.live.templates)
    (initial : LedgerIteration.SoundStage seed records) (model : theory.Models records) :
    theory.compile.RelativeProperty seed records full initial :=
  theory.compile.canonical_guarded_relative_property seed records full initial
    ((theory.guarded_models_iff records full.functional).mpr model)

end RecursiveTheory

end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
