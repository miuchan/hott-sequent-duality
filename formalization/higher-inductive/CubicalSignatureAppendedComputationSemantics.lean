import CubicalSignatureAppendedComputationGuards
import CubicalSignatureAppendedMethodAlignment

namespace NatCubical.Glue.Sections.SignatureAppendedComputationSemantics

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureComputedBatches (Batch)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (step : AdaptiveSequential.Step earlier)
  {X Y : Diagram.{m,m,m} J} (old : earlier.Rows X)
  (batch : Batch step.next.compiled X)

/-- Adjoin the computed values to the actual inherited seed of this
append, with both kinds of row witnesses available to the free model. -/
noncomputable def seed : step.next.Rows X := batch.adjoin (step.seedRows old)

noncomputable def priorOnSeed :
    DemandInterpretation.Map old (step.reduct (seed step old batch)) (RowImage.identity X) :=
  Eq.mp (congrArg (fun source => DemandInterpretation.Map source (step.reduct (seed step old batch))
    (RowImage.identity X)) (step.reduct_seedRows old)) (step.restrictMap (batch.original (step.seedRows old)))

noncomputable def priorOnFree :
    DemandInterpretation.Map old (step.reduct (step.next.compiled.freeRows (seed step old batch)))
      (step.next.compiled.unit (seed step old batch)) :=
  composeRows (priorOnSeed step old batch) (step.restrictMap (step.next.compiled.unitRows (seed step old batch)))

/-- A genuinely fresh batch adds rows only at right-tagged operations. -/
def FreshOnly : Prop :=
  ∀ site, ∃ root : step.request.Root, (batch.operation site).1 = Sum.inr root

/-- The reduction of the enlarged seed retains precisely the old row
witnesses when all generated assignments occur on the fresh side. -/
theorem prior_seed_bijective (fresh : FreshOnly step batch) (op : earlier.signature.Operation) :
    Function.Injective ((priorOnSeed step old batch).row (op := op)) ∧
      Function.Surjective ((priorOnSeed step old batch).row (op := op)) := by
  constructor
  · intro first next same
    change Sum.inl first = Sum.inl next at same
    exact Sum.inl.inj same
  · intro row
    change ((seed step old batch).Row (Table.oldTyped _ _ sorts _ _ op)) at row
    cases row with
    | inl source => exact ⟨source, rfl⟩
    | inr extra =>
      obtain ⟨site, point, same⟩ := extra
      obtain ⟨root, right⟩ := fresh site
      have conflict : Sum.inl op.1 = (Sum.inr root : earlier.Root ⊕ step.request.Root) :=
        (congrArg Sigma.fst same).trans right
      exact nomatch conflict

/-- The strict relative free construction evaluates an earlier term
on the transported old witnesses, in the literal inherited reduct. -/
theorem prior_term_preserved {scope : DemandScope.{m,m,m} J} {i d}
    (env : scope.Env X) (code : Signature.Code earlier.signature scope i d)
    (value : (X.carrier i).At d) (checked : DemandTerm.Eval old env (code.lower C) value) :
    DemandTerm.Eval (step.reduct (step.next.compiled.freeRows (seed step old batch)))
      (env.map (step.next.compiled.unit (seed step old batch))) (code.lower C)
      (((step.next.compiled.unit (seed step old batch)).component i).apply value) :=
  checked.map (priorOnFree step old batch)

/-- In the widened model this is the evaluation of the actually
retagged old term, with the same old operation and all its operands. -/
theorem tagged_term_preserved {scope : DemandScope.{m,m,m} J} {i d}
    (env : scope.Env X) (code : Signature.Code earlier.signature scope i d)
    (value : (X.carrier i).At d) (checked : DemandTerm.Eval old env (code.lower C) value) :
    DemandTerm.Eval (step.next.compiled.freeRows (seed step old batch))
      (env.map (step.next.compiled.unit (seed step old batch)))
      ((OperationReindex.code step.next.signature Sum.inl code).lower C)
      (((step.next.compiled.unit (seed step old batch)).component i).apply value) :=
  (OperationReindex.code_eval_iff step.next.signature Sum.inl (step.next.compiled.freeRows (seed step old batch))
    (env := env.map (step.next.compiled.unit (seed step old batch))) code _).mp
    (prior_term_preserved step old batch env code value checked)

variable (target : step.next.Rows Y) (map : DiagramMap X Y)

private theorem inherited_seed_iff :
    Nonempty (DemandInterpretation.Map (step.seedRows old) target map) ↔
      Nonempty (DemandInterpretation.Map old (step.reduct target) map) := by
  constructor
  · rintro ⟨rows⟩
    exact ⟨(step.reduct_seedRows old) ▸ (step.restrictMap rows)⟩
  · rintro ⟨rows⟩
    exact ⟨step.extendSeedMap rows⟩

/-- Factoring through the free appended model requires exactly a
reading of the original rows and the complete new computation cubes. -/
theorem factor_iff (full : step.next.Full target) (separated : RowImage.Separated target) :
    (∃ extension : RowImage.Strict (step.next.compiled.freeRows (seed step old batch)) target,
      composeMap (step.next.compiled.unit (seed step old batch)) extension.1 = map) ↔
      Nonempty (DemandInterpretation.Map old (step.reduct target) map) ∧
        ∀ site point, ∃ row, batch.Realizes target map site point row :=
  (batch.free_factor_iff (step.seedRows old) target map full separated).trans
    (and_congr (inherited_seed_iff step old target map) Iff.rfl)

section Installation

open SignatureGeneratedComputations
open SignatureIdentityCompiler (Context)

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Z : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Z}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value}
  {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (runtime : Runtime sites environment external full supplier adapter X)
  (additions : Additions (J := J) earlier.table (Allocated.table sites))

/-- The actual append checker runs first. The computation runtime
installs its readings at those same fresh names of the accepted stage. -/
noncomputable def compile :
    Option ((evidence : (Allocated.request sites earlier additions).Evidence) ×
      Batch ((Allocated.request sites earlier additions).next evidence).compiled X) := do
  let evidence ← (Allocated.request sites earlier additions).admit
  let batch ← runtime.installAppend earlier additions evidence
  return ⟨evidence, batch⟩

theorem compile_iff :
    (compile runtime additions).isSome ↔
      (Allocated.request sites earlier additions).admit.isSome ∧ runtime.check.isSome := by
  unfold compile
  cases fresh : (Allocated.request sites earlier additions).admit with
  | none => simp
  | some evidence =>
    have install : (runtime.installAppend earlier additions evidence).isSome = runtime.check.isSome :=
      Option.isSome_map
    change (Option.bind (runtime.installAppend earlier additions evidence)
      (fun batch => some (⟨evidence, batch⟩ :
        (accepted : (Allocated.request sites earlier additions).Evidence) ×
          Batch ((Allocated.request sites earlier additions).next accepted).compiled X))).isSome ↔ _
    rw [← install]
    cases runtime.installAppend earlier additions evidence <;> simp

variable (evidence : (Allocated.request sites earlier additions).Evidence)

/-- Every operation selected by the actual append installer is fresh. -/
theorem installed_fresh {batch : Batch ((Allocated.request sites earlier additions).next evidence).compiled X}
    (found : runtime.installAppend earlier additions evidence = some batch) :
    FreshOnly (⟨Allocated.request sites earlier additions, evidence⟩ : AdaptiveSequential.Step earlier) batch := by
  let accepted := ((Allocated.request sites earlier additions).next evidence).compiled
  let placement := Placement.appended sites earlier.compiled.headers accepted.headers
    (Allocated.admitted_header sites earlier additions evidence)
  have installed : runtime.install accepted placement = some batch := found
  obtain ⟨_, _, rfl⟩ := runtime.installed_readings accepted placement installed
  intro position
  exact ⟨position, rfl⟩

theorem compile_fresh {batch : Batch ((Allocated.request sites earlier additions).next evidence).compiled X}
    (found : compile runtime additions = some ⟨evidence, batch⟩) :
    FreshOnly (⟨Allocated.request sites earlier additions, evidence⟩ : AdaptiveSequential.Step earlier) batch := by
  unfold compile at found
  obtain ⟨actual, admitted, installed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨values, read, agree⟩ := Option.bind_eq_some_iff.mp installed
  obtain ⟨rfl, same⟩ := Sigma.mk.inj (Option.some.inj agree)
  obtain rfl := eq_of_heq same
  exact installed_fresh runtime additions actual read

end Installation

end NatCubical.Glue.Sections.SignatureAppendedComputationSemantics
