import CubicalPrincipalMatchingIndexedBoundaries

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace ConstructorTree

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
  (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)

/-- Local coverage is relative to a set of admissible environments. The call
    condition checks the actual argument table. The lexical condition checks
    only reachable extensions, and the case condition only computed indices. -/
def Covers : ∀ {Γ i d}, ConstructorTree R Γ i d → (Γ.Env Y → Prop) → Prop
  | _, _, _, .atom expr, admissible =>
    ∀ env, admissible env → ∃ value, expr.Eval records env value
  | _, _, _, .apply op children, admissible =>
    (∀ slot, Covers (children slot) admissible) ∧
      ∀ env, admissible env → ∀ inputs : (R.scopeOf op).Env Y,
        (∀ slot, ∃ mark, (children slot).Evaluates records mark env (inputs slot)) →
        ∀ check, (templates.test op check).Holds records inputs
  | _, _, _, .bind bound body, admissible =>
    Covers bound admissible ∧ Covers body (fun extended => admissible extended.previousValue ∧
      ∃ mark, bound.Evaluates records mark extended.previousValue (extended (Sum.inl PUnit.unit)))
  | _, _, _, .select selector Branch labels bodies, admissible =>
    Covers selector admissible ∧
      (∀ env, admissible env → ∀ mark value, selector.Evaluates records mark env value →
        ∃ branch : Branch, (labels branch).Eval records env value) ∧
      ∀ branch, Covers (bodies branch) (fun env => admissible env ∧
        ∃ mark value, selector.Evaluates records mark env value ∧ (labels branch).Eval records env value)

theorem covers_licensed_atom {Γ : DemandScope.{m,m,m} J} {i d}
    {expr : PositiveExpr R Γ i d} {assumed : DemandTest R Γ → Prop} {admissible : Γ.Env Y → Prop}
    (full : LedgerIteration.FullTarget records templates)
    (licensed : expr.Licensed templates assumed)
    (premises : ∀ env, admissible env → ∀ test, assumed test → test.Holds records env) :
    (ConstructorTree.atom expr).Covers records templates admissible :=
  fun env active => licensed.evaluate full env (premises env active)

/-- A coverage certificate produces an actual evaluated trace. In a call all
    recursively selected inputs belong to a single row, and in a case the
    chosen label matches the actual result of its selector. -/
theorem evaluates_of_covers (full : LedgerIteration.FullTarget records templates)
    {Γ : DemandScope.{m,m,m} J} {i d} (tree : ConstructorTree R Γ i d) :
    ∀ {admissible : Γ.Env Y → Prop}, tree.Covers records templates admissible →
      ∀ env, admissible env → ∃ mark value, tree.Evaluates records mark env value := by
  induction tree with
  | atom expr =>
    intro _ cover env active
    obtain ⟨value, evaluated⟩ := cover env active
    exact ⟨PUnit.unit, value, evaluated⟩
  | apply op children ih =>
    intro _ cover env active
    have evaluated := fun slot => ih slot (cover.1 slot) env active
    let marks := fun slot => Classical.choose (evaluated slot)
    let inputs : (R.scopeOf op).Env Y := fun slot => Classical.choose (Classical.choose_spec (evaluated slot))
    have reads : ∀ slot, (children slot).Evaluates records (marks slot) env (inputs slot) :=
      fun slot => Classical.choose_spec (Classical.choose_spec (evaluated slot))
    obtain ⟨row, same⟩ := full.eligible inputs (cover.2 env active inputs (fun slot => ⟨marks slot, reads slot⟩))
    exact ⟨marks, records.output row, row, fun slot => (same slot).symm ▸ reads slot, rfl⟩
  | bind bound body fromBound fromBody =>
    intro _ cover env active
    obtain ⟨boundMark, value, boundEval⟩ := fromBound cover.1 env active
    obtain ⟨bodyMark, result, bodyEval⟩ :=
      fromBody cover.2 (env.bindValue value) ⟨active, boundMark, boundEval⟩
    exact ⟨(boundMark, bodyMark), result, value, boundEval, bodyEval⟩
  | select selector Branch labels bodies fromSelector fromBody =>
    intro _ cover env active
    obtain ⟨selectorMark, value, selectorEval⟩ := fromSelector cover.1 env active
    obtain ⟨branch, labelEval⟩ := cover.2.1 env active selectorMark value selectorEval
    obtain ⟨bodyMark, result, bodyEval⟩ :=
      fromBody branch (cover.2.2 branch) env ⟨active, selectorMark, value, selectorEval, labelEval⟩
    exact ⟨⟨branch, (selectorMark, bodyMark)⟩, result, ⟨value, selectorEval, labelEval⟩, bodyEval⟩

end ConstructorTree

namespace IndexedFamily.RecursiveBoundary

open ConstructorCharts

variable {family : IndexedFamily J} (shell : RecursiveBoundary C family)
  (index : family.IndexProjection) (base : Diagram.{m,m,m} J)

def Covered {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (family.profile C) Y) : Prop :=
  ∀ {address e} (chart : shell.Chart address e),
    (shell.boundary chart).Covers records (family.templates C) (shell.Active records chart)

/-- Written guards and local coverage suffice to execute a boundary with
    the exact value prescribed by the restricted constructor. -/
theorem application_boundary_total (covered : shell.Covered (shell.model index base))
    {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env) :
    ∃ mark, (shell.boundary chart).Evaluates (shell.model index base) mark env
      (((shell.modelDiagram index base).carrier family.root).restrict
        (shell.application index base address env) (shell.face chart)) := by
  obtain ⟨mark, value, evaluated⟩ := (shell.boundary chart).evaluates_of_covers
    (shell.model index base) (family.templates C)
    ((shell.compile index).canonical_full (family.seed C base)) (covered chart) env active
  exact ⟨mark, (shell.application_boundary index base chart env active mark evaluated).symm ▸ evaluated⟩

/-- The same execution is total in the displayed fibre over the actual
    restricted constructor, with no separate trace supplied by the caller. -/
theorem section_boundary_total (covered : shell.Covered (shell.model index base))
    (display : CanonicalDisplayed.Algebra (shell.compile index) (family.seed C base))
    {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env) :
    let restricted := ((shell.modelDiagram index base).carrier family.root).restrict
      (shell.application index base address env) (shell.face chart)
    ∃ mark, (shell.boundary chart).Evaluates display.methods.totalRows mark (env.map display.sectionMap)
      ⟨restricted, display.liftValue restricted⟩ := by
  obtain ⟨mark, evaluated⟩ := shell.application_boundary_total index base covered chart env active
  exact ⟨mark, (display.section_evaluates_tree_iff (shell.boundary chart) mark env _).mp evaluated⟩

end IndexedFamily.RecursiveBoundary
end NatCubical.Glue.Sections.PrincipalMatching
