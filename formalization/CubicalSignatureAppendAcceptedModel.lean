import CubicalSignatureAppendSharedPolicy
import CubicalSignatureAcceptedAppendRelative

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget
open Signature

universe m

namespace AcceptedModel

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {raw : Body (J := J) old}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
  {firstPolicy : ∀ header : Table.Checked sorts old,
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (original : Compiled raw sortEq solver firstPolicy)
  (after : Table.Checked sorts new) (additions : Additions (J := J) old new)
  (complete : solver.Complete)
  (newPolicy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked old new sorts original.headers after).signature) C)
  (overlays : SharedPolicy.SharedSupport original.headers after solver complete (firstPolicy original.headers))
  (coverage : SharedPolicy.Coverage)

set_option hygiene false in
local notation "Before" => original.headers
set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts Before after
set_option hygiene false in
local notation "Appended" => Body.append old new raw additions
set_option hygiene false in
local notation "Policy" => SharedPolicy.compilerPolicy Before after solver complete
  (firstPolicy Before) newPolicy overlays coverage

/-- The indexed scope and guard evidence of an accepted shared-policy append. -/
structure Checked where
  scope : ScopedPackage Before after additions sortEq solver raw
  guards : (scope.scope.plan (Policy (Joined))).Conditions

/-- Read the exact compiler output at the canonical appended header. Header
    replay identifies that header without asking for another compilation. -/
def decode (actual : Compiled (Appended) sortEq solver Policy) :
    Checked original after additions complete newPolicy overlays coverage := by
  obtain ⟨header, named, lowered, accepted⟩ := actual
  have exactHeader : header = Joined :=
    Option.some.inj ((Table.check_replay sorts (Table.append old new) solver complete header).symm.trans
      (Table.check_replay sorts (Table.append old new) solver complete Joined))
  cases exactHeader
  exact ⟨⟨named, lowered, accepted.named⟩, accepted.guards⟩

/-- A successful checker run alone supplies the scope and the guard certificate. -/
noncomputable def ofCheck (success : (Independent.check (Appended) sortEq solver Policy).isSome) :
    Checked original after additions complete newPolicy overlays coverage :=
  decode original after additions complete newPolicy overlays coverage
    ((Independent.check (Appended) sortEq solver Policy).get success)

/-- In an independently assembled scope, the certificate can also be
    constructed by checking just the newly introduced obligations. -/
def ofAdded (scope : ScopedPackage Before after additions sortEq solver raw)
    (added : AddedGuards scope Policy) : Checked original after additions complete newPolicy overlays coverage :=
  ⟨scope, (guards_iff scope Policy).mpr
    ⟨inherited_from_checked Before after sortEq solver raw additions Policy complete original.bodyRead
      (firstPolicy Before) original.result scope
      (SharedPolicy.compiler_morphism Before after solver complete (firstPolicy Before) newPolicy overlays coverage
        original.result.named.domains), added⟩⟩

variable {original after additions complete newPolicy overlays coverage}
  (accepted : Checked original after additions complete newPolicy overlays coverage)

def compiled : Compiled (Appended) sortEq solver Policy :=
  accepted.scope.accept Policy accepted.guards

theorem check_replay :
    Independent.check (Appended) sortEq solver Policy = some (compiled accepted) :=
  accepted.scope.accept_replay Policy complete accepted.guards

theorem decode_exact (actual : Compiled (Appended) sortEq solver Policy) :
    compiled (decode original after additions complete newPolicy overlays coverage actual) = actual :=
  Option.some.inj ((check_replay (decode original after additions complete newPolicy overlays coverage actual)).symm.trans
    (Independent.check_replay (Appended) sortEq solver Policy complete actual))

theorem ofCheck_exact (success : (Independent.check (Appended) sortEq solver Policy).isSome) :
    compiled (ofCheck original after additions complete newPolicy overlays coverage success) =
      (Independent.check (Appended) sortEq solver Policy).get success :=
  decode_exact _

abbrev written := (compiled accepted).result.certificate.lower

section Semantics

variable {X Y Z : Diagram.{m,m,m} J}
  (oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) X)

abbrev JoinedRows (V : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) V

set_option hygiene false in
local notation "Model" => JoinedRows (original := original) (after := after)

noncomputable abbrev Free : Diagram.{m,m,m} J := by
  exact Relative.Free (C := C) (Before) after oldRows accepted.scope (Policy) accepted.guards
noncomputable abbrev rows : Model (Free accepted oldRows) :=
  Relative.rows (C := C) Before after oldRows accepted.scope Policy accepted.guards

noncomputable abbrev unit : DiagramMap X (Free accepted oldRows) :=
  Relative.unit (C := C) Before after oldRows accepted.scope Policy accepted.guards
noncomputable abbrev unitRows :
    DemandInterpretation.Map oldRows (Relative.reduct Before after (rows accepted oldRows)) (unit accepted oldRows) :=
  Relative.unitRows (C := C) Before after oldRows accepted.scope Policy accepted.guards

theorem full : FullTarget (rows accepted oldRows) ((written accepted).domains.templates C) :=
  Relative.full Before after oldRows accepted.scope Policy accepted.guards

theorem computes : (written accepted).RowsCompute (rows accepted oldRows) :=
  Relative.computes Before after oldRows accepted.scope Policy accepted.guards

/-- Restrict a strict widened interpretation to the original operation rows. -/
def restrictRows {A B : Diagram.{m,m,m} J} {base : Model A} {target : Model B}
    {map : DiagramMap A B} (carry : DemandInterpretation.Map base target map) :
    DemandInterpretation.Map (Relative.reduct Before after base) (Relative.reduct Before after target) map where
  row row := carry.row row
  input row slot := carry.input row slot
  output row := carry.output row

variable (target : Model Y) (targetFull : FullTarget target ((written accepted).domains.templates C))
  (targetLaws : (written accepted).RowsCompute target)
  (base : DiagramMap X Y) (oldMap : DemandInterpretation.Map oldRows (Relative.reduct Before after target) base)

/-- An actual strict factorization, with the diagram equation on the old carrier. -/
structure Factor where
  map : DiagramMap (Free accepted oldRows) Y
  preserve : DemandInterpretation.Map (rows accepted oldRows) target map
  agrees : composeMap (unit accepted oldRows) map = base

include targetFull targetLaws oldMap in
private theorem factor_exists : Nonempty (Factor accepted oldRows target base) := by
  obtain ⟨map, ⟨preserve⟩, agrees, _⟩ := Relative.initial (whole := accepted.scope) (policy := Policy) (guards := accepted.guards)
    target targetFull targetLaws base oldMap
  exact ⟨⟨map, preserve, agrees⟩⟩

/-- Choose the canonical underlying factor together with a strict interpretation. -/
noncomputable def factor : Factor accepted oldRows target base :=
  Classical.choice (factor_exists accepted oldRows target targetFull targetLaws base oldMap)

/-- The diagram map is independent of the choice of strict row witness. -/
theorem factor_unique (other : Factor accepted oldRows target base) :
    other.map = (factor accepted oldRows target targetFull targetLaws base oldMap).map := by
  obtain ⟨candidate, _, _, unique⟩ := Relative.initial (whole := accepted.scope) (policy := Policy) (guards := accepted.guards)
    target targetFull targetLaws base oldMap
  let chosen := factor accepted oldRows target targetFull targetLaws base oldMap
  exact (unique _ other.preserve other.agrees).trans (unique _ chosen.preserve chosen.agrees).symm

/-- A strict downstream interpretation composes with the selected factor. -/
noncomputable def Factor.then {target : Model Y} {base : DiagramMap X Y}
    (first : Factor accepted oldRows target base)
    {dest : Model Z} {next : DiagramMap Y Z} (carry : DemandInterpretation.Map target dest next) :
    Factor accepted oldRows dest (composeMap base next) where
  map := composeMap first.map next
  preserve := composeRows first.preserve carry
  agrees := DiagramMap.ext_components fun i d value =>
    congrArg (next.component i).apply
      (congrArg (fun f : DiagramMap X Y => (f.component i).apply (d := d) value) first.agrees)

/-- The chosen factor to a further full model is the composite factor,
    when the old interpretation is transported along that same map. -/
theorem factor_compose {dest : Model Z}
    (destFull : FullTarget dest ((written accepted).domains.templates C))
    (destLaws : (written accepted).RowsCompute dest)
    {next : DiagramMap Y Z} (carry : DemandInterpretation.Map target dest next) :
    (factor accepted oldRows dest destFull destLaws (composeMap base next)
      (composeRows oldMap (restrictRows carry))).map =
      composeMap (factor accepted oldRows target targetFull targetLaws base oldMap).map next :=
  (factor_unique accepted oldRows dest destFull destLaws _
    (composeRows oldMap (restrictRows carry))
    (Factor.then accepted oldRows (factor accepted oldRows target targetFull targetLaws base oldMap) carry)).symm

open AppendCommutation (code)

set_option hygiene false in
local notation "OriginalLaws" => original.result.certificate.lower

private theorem widened_term_evaluation_iff {rows : Model Y} {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
    {i d} (expression : DemandTerm ((Before).signature.profile C) scope i d) (value : (Y.carrier i).At d) :
    DemandTerm.Eval rows env (widenedTerm Before after C expression) value ↔
      DemandTerm.Eval (Relative.reduct Before after rows) env expression value := by
  constructor
  · induction expression with
    | var name =>
      intro evaluated
      exact (TargetEvaluation.inspect rows env evaluated) ▸ DemandTerm.Eval.var name
    | restrict face _ ih =>
      intro evaluated
      obtain ⟨point, observed, rfl⟩ := TargetEvaluation.inspect rows env evaluated
      exact .restrict face (ih point observed)
    | project arrow _ ih =>
      intro evaluated
      obtain ⟨point, observed, rfl⟩ := TargetEvaluation.inspect rows env evaluated
      exact .project arrow (ih point observed)
    | call op args ih =>
      intro evaluated
      obtain ⟨row, actual, rfl⟩ := TargetEvaluation.inspect rows env evaluated
      exact DemandTerm.Eval.call (records := Relative.reduct Before after rows) (env := env) args row
        (fun slot => ih slot _ (actual slot))
  · intro evaluated
    induction evaluated with
    | var name => exact .var name
    | restrict face _ ih => exact .restrict face ih
    | project arrow _ ih => exact .project arrow ih
    | @call op args row _ ih =>
      exact DemandTerm.Eval.call (records := rows) (env := env) (op := Table.oldTyped old new sorts Before after op)
        (fun slot => widenedTerm Before after C (args slot)) row ih

/-- Reading a widened term talks about exactly the same rows as its
    original reading in the reduct of the widened interpretation. -/
theorem widened_evaluation_iff {rows : Model Y} {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
    {i d} (term : Code (Before).signature scope i d) (value : (Y.carrier i).At d) :
    DemandTerm.Eval rows env ((code Before after term).lower C) value ↔
      DemandTerm.Eval (Relative.reduct Before after rows) env (term.lower C) value := by
  rw [widened_code_lower Before after term]
  exact widened_term_evaluation_iff (original := original) (after := after) _ _

theorem widened_guard_iff {rows : Model Y} {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
    (query : DemandTest ((Before).signature.profile C) scope) :
    (widenedTest Before after C query).Holds rows env ↔ query.Holds (Relative.reduct Before after rows) env := by
  cases query with
  | defined term =>
    exact exists_congr (widened_term_evaluation_iff (original := original) (after := after) term)
  | equal left right =>
    exact exists_congr fun value => and_congr
      (widened_term_evaluation_iff (original := original) (after := after) left value)
      (widened_term_evaluation_iff (original := original) (after := after) right value)

open AppendCommutation (typedContext original_domains)

private theorem originalGuard_surjective {arity : Arity J} (context : Context (Before).signature arity) :
    ∀ oldGuard : context.Guard, ∃ newGuard : (typedContext Before after context).Guard,
      originalGuard Before after context newGuard = oldGuard := by
  induction context with
  | empty => intro impossible; exact impossible.elim
  | extend earlier fields ih =>
    intro oldGuard
    rcases oldGuard with earlierGuard | ⟨slot, present⟩
    · obtain ⟨guard, same⟩ := ih earlierGuard
      exact ⟨.inl guard, congrArg Sum.inl same⟩
    · exact ⟨.inr ⟨slot, by simpa only [Option.isSome_map] using present⟩, rfl⟩

/-- The old context in the actual compiled append has exactly the
    same valid input tuples as its original context in the reduct. -/
theorem original_domain_iff (targetFunctional : TargetEvaluation.Functional target)
    (op : (Before).signature.Operation) (arguments : ((Before).signature.head op).inputs.scope.Env Y) :
    let widened := Table.oldTyped old new sorts Before after op
    ((written accepted).domains.context widened).Valid target arguments ↔
      ((OriginalLaws).domains.context op).Valid (Relative.reduct Before after target) arguments := by
  dsimp only
  let context := (OriginalLaws).domains.context op
  have exactDomain : (written accepted).domains.context (Table.oldTyped old new sorts Before after op) =
      typedContext Before after context :=
    original_domains Before after sortEq solver complete raw additions original.bodyRead accepted.scope.lowered
      original.result.named accepted.scope.scope op
  rw [exactDomain]
  have reductFunctional : TargetEvaluation.Functional (Relative.reduct Before after target) :=
    fun left right => targetFunctional left right
  refine ((typedContext Before after context).valid_iff_checks target targetFunctional arguments).trans ?_
  refine Iff.trans ?_ (context.valid_iff_checks (Relative.reduct Before after target) reductFunctional arguments).symm
  constructor
  · intro checks guard
    obtain ⟨lifted, read⟩ := originalGuard_surjective (original := original) (after := after) context guard
    have holds := checks lifted
    rw [context_test Before after context lifted, read] at holds
    exact (widened_guard_iff (original := original) (after := after) _).mp holds
  · intro checks guard
    rw [context_test Before after context guard]
    exact (widened_guard_iff (original := original) (after := after) _).mpr
      (checks (originalGuard Before after context guard))

/-- Every full model of the actual checked append restricts to the
    exact old domains, both eligibility and every assigned row's tests. -/
theorem reduct_full (targetFull : FullTarget target ((written accepted).domains.templates C)) :
    FullTarget (Relative.reduct Before after target) ((OriginalLaws).domains.templates C) := by
  let restricted := Relative.reduct Before after target
  let functional : TargetEvaluation.Functional restricted := fun left right => targetFull.functional left right
  refine ⟨functional, ?_, ?_⟩
  · intro op env tests
    let widened := Table.oldTyped old new sorts Before after op
    have originalValid := (((OriginalLaws).domains.context op).valid_iff_checks restricted functional env).mpr tests
    have enlargedValid := (original_domain_iff accepted target targetFull.functional op env).mpr originalValid
    exact targetFull.eligible (op := widened) env
      ((((written accepted).domains.context widened).valid_iff_checks target targetFull.functional env).mp enlargedValid)
  · intro op row guard
    let widened := Table.oldTyped old new sorts Before after op
    let env := fun slot => restricted.input row slot
    have enlargedValid := (((written accepted).domains.context widened).valid_iff_checks target targetFull.functional env).mpr
      (targetFull.reverse (op := widened) row)
    have originalValid := (original_domain_iff accepted target targetFull.functional op env).mp enlargedValid
    exact (((OriginalLaws).domains.context op).valid_iff_checks restricted functional env).mp originalValid guard

section OriginalComputations

variable (oldFunctional : TargetEvaluation.Functional oldRows)
  (oldLaws : (OriginalLaws).RowsCompute oldRows)
  {i d} (law : (OriginalLaws).Law i d)
  (row : oldRows.Row ((OriginalLaws).equation law).op)
  {scope : DemandScope.{m,m,m} J} (env : scope.Env X)
  (entries : Code.Substitution (Before).signature
    ((Before).signature.head ((OriginalLaws).equation law).op).inputs.scope scope)
  (evaluates : ∀ slot, DemandTerm.Eval oldRows env ((entries slot).lower C) (oldRows.input row slot))

set_option hygiene false in
local notation "Eqn" => ((OriginalLaws).equation law)
set_option hygiene false in
local notation "Observation" => ((Eqn).lower C).observe
set_option hygiene false in
local notation "Substituted" => (code Before after ((Eqn).result.substitute entries)).lower C

include oldFunctional oldLaws evaluates in
/-- The original substituted computation is evaluated at the observation
    of the literal row supplied by a strict interpretation. -/
theorem map_original_computation :
    DemandTerm.Eval target (env.map base) Substituted
      (Observation ((Relative.reduct Before after target).output (oldMap.row row))) := by
  have read := (Code.substitution_evaluates_iff oldRows oldFunctional entries (Eqn).result evaluates
    (Observation (oldRows.output row))).mpr (oldLaws law row)
  have observe : Observation ((Relative.reduct Before after target).output (oldMap.row row)) =
      (base.component i).apply (Observation (oldRows.output row)) :=
    (congrArg Observation (oldMap.output row)).trans (((Eqn).lower C).observe_map _ (oldRows.output row))
  exact (widened_evaluation_iff (original := original) (after := after) _ _).mpr (observe.symm ▸ read.map oldMap)

include oldFunctional oldLaws evaluates in
/-- The free model computes on the image of the original assigned row
    and the environment obtained from the accepted model's unit. -/
theorem unit_original_computation :
    DemandTerm.Eval (rows accepted oldRows) (env.map (unit accepted oldRows)) Substituted
      (Observation ((Relative.reduct Before after (rows accepted oldRows)).output ((unitRows accepted oldRows).row row))) :=
  map_original_computation oldRows (rows accepted oldRows) (unit accepted oldRows) (unitRows accepted oldRows)
    oldFunctional oldLaws law row env entries evaluates

/-- The factor sends the actual unit row to the same observed output as
    the prescribed old interpretation on that row. -/
theorem Factor.original_output (via : Factor accepted oldRows target base) :
    target.output (via.preserve.row (op := Table.oldTyped old new sorts Before after (Eqn).op)
      ((unitRows accepted oldRows).row row)) = (Relative.reduct Before after target).output (oldMap.row row) :=
  (via.preserve.output ((unitRows accepted oldRows).row row)).trans
    ((congrArg ((via.map.component _).apply) ((unitRows accepted oldRows).output row)).trans
      ((congrArg (fun f : DiagramMap X Y => (f.component _).apply (oldRows.output row)) via.agrees).trans
        (oldMap.output row).symm))

include oldFunctional oldLaws evaluates in
/-- The strict factor realizes the old computation on the image of the
    actual old row, with the original replacement environment. -/
theorem Factor.original_computation (via : Factor accepted oldRows target base) :
    DemandTerm.Eval target (env.map base) Substituted
      (Observation (target.output (via.preserve.row (op := Table.oldTyped old new sorts Before after (Eqn).op)
        ((unitRows accepted oldRows).row row)))) := by
  have carried := map_original_computation oldRows target _
    (composeRows (unitRows accepted oldRows) (restrictRows via.preserve))
    oldFunctional oldLaws law row env entries evaluates
  exact (congrArg (fun f : DiagramMap X Y => env.map f) via.agrees) ▸ carried

end OriginalComputations

end Semantics

end AcceptedModel

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
