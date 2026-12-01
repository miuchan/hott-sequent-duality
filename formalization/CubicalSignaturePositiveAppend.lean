import CubicalSignatureIndependentSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {old : Signature J} (extra : Signature J)

def combined (old : Signature J) : Signature J where
  Constructor := old.Constructor ⊕ extra.Constructor
  declare := Sum.elim old.declare extra.declare

def original (op : old.Operation) : (combined extra old).Operation := ⟨.inl op.1, op.2⟩

def added (op : extra.Operation) : (combined extra old).Operation := ⟨.inr op.1, op.2⟩

theorem original_profile (op : old.Operation) :
    (combined extra old).head (original extra op) = old.head op := rfl

section Expressions

variable {scope : DemandScope.{m,m,m} J}

def code : ∀ {i d}, Code old scope i d → Code (combined extra old) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub body => .restrict sub (code body)
  | _, _, .project arrow body => .project arrow (code body)
  | _, _, .apply op children => .apply (original extra op) fun slot => code (children slot)

theorem code_substitution {target : DemandScope.{m,m,m} J} {i d}
    (written : Code old scope i d) (entries : Code.Substitution old scope target) :
    code extra (written.substitute entries) =
      (code extra written).substitute (fun position => code extra (entries position)) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply (original extra op)) (funext ih)

def term (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i d}, DemandTerm (old.profile C) scope i d → DemandTerm ((combined extra old).profile C) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub body => .restrict sub (term C body)
  | _, _, .project arrow body => .project arrow (term C body)
  | _, _, .call op children =>
    DemandTerm.call (R := (combined extra old).profile C) (original extra op)
      (fun (slot : (old.profile C).Slot op) => term C (children slot))

theorem code_lower {i d} (value : Code old scope i d) :
    (code extra value).lower C = term extra C (value.lower C) := by
  induction value with
  | var _ => rfl
  | restrict sub _ proof => exact congrArg (DemandTerm.restrict sub) proof
  | project arrow _ proof => exact congrArg (DemandTerm.project arrow) proof
  | apply op _ proof => exact congrArg (DemandTerm.call (R := (combined extra old).profile C) (original extra op)) (funext proof)

def test (C : DiagramChain.{m,m,m,m} S J) (written : DemandTest (old.profile C) scope) :
    DemandTest ((combined extra old).profile C) scope :=
  match written with
  | .defined expression => .defined (term extra C expression)
  | .equal first second => .equal (term extra C first) (term extra C second)

end Expressions

section Reduct

variable {X Y : Diagram.{m,m,m} J}
  (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X)

/-- Old rows are literally the rows at the injected operations. -/
def reduct : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (old.profile C) X where
  Row op := model.Row (original extra op)
  input row slot := model.input row slot
  output row := model.output row

def restrictRows
    {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) Y}
    {map : DiagramMap X Y} (carry : DemandInterpretation.Map model target map) :
    DemandInterpretation.Map (reduct extra model) (reduct extra target) map where
  row row := carry.row row
  input row slot := carry.input row slot
  output row := carry.output row

variable {scope : DemandScope.{m,m,m} J} {env : scope.Env X}

theorem eval_iff {i d} (written : DemandTerm (old.profile C) scope i d)
    (value : (X.carrier i).At d) :
    DemandTerm.Eval (reduct extra model) env written value ↔
      DemandTerm.Eval model env (term extra C written) value := by
  constructor
  · intro evaluated
    induction evaluated with
    | var name => exact .var name
    | restrict sub _ fromChild => exact .restrict sub fromChild
    | project arrow _ fromChild => exact .project arrow fromChild
    | @call op args row _ fromChildren =>
      exact DemandTerm.Eval.call (records := model) (env := env) (op := original extra op)
        (fun slot => term extra C (args slot)) row fromChildren
  · induction written with
    | var name =>
      intro evaluated
      exact (TargetEvaluation.inspect model env evaluated) ▸ DemandTerm.Eval.var name
    | restrict sub child ih =>
      intro evaluated
      obtain ⟨point, observed, rfl⟩ := TargetEvaluation.inspect model env evaluated
      exact .restrict sub (ih point observed)
    | project arrow child ih =>
      intro evaluated
      obtain ⟨point, observed, rfl⟩ := TargetEvaluation.inspect model env evaluated
      exact .project arrow (ih point observed)
    | call op args ih =>
      intro evaluated
      obtain ⟨row, actual, rfl⟩ := TargetEvaluation.inspect model env evaluated
      exact DemandTerm.Eval.call (records := reduct extra model) (env := env) args row
        (fun slot => ih slot _ (actual slot))

theorem test_iff (written : DemandTest (old.profile C) scope) :
    written.Holds (reduct extra model) env ↔ (test extra C written).Holds model env := by
  cases written with
  | defined expression =>
    exact exists_congr fun value => eval_iff extra model expression value
  | equal first second =>
    exact exists_congr fun value => and_congr (eval_iff extra model first value) (eval_iff extra model second value)

end Reduct

def index {prior : Arity J} {i d} (written : IndexAt old prior.scope i d) :
    IndexAt (combined extra old) prior.scope i d :=
  ⟨written.parent, written.indexCube, written.project, written.restrict, code extra written.expected⟩

def context : ∀ {arity : Arity J}, Context old arity → Context (combined extra old) arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (context earlier) fun slot => (fields slot).map (index extra)

private theorem field_valid {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (fields : ∀ slot, Option (IndexAt old prior.scope (sort slot) (cube slot)))
    {X : Diagram.{m,m,m} J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X)
    (env : (Arity.extend prior I sort cube).scope.Env X) :
    (∀ tag : {tag // (fields tag).isSome},
      let fibre := (fields tag.val).get tag.property
      DemandTerm.Eval (reduct extra model) (fun name => env (.inl name)) (fibre.expected.lower C)
        ((X.arrow fibre.project).apply ((X.carrier (sort tag.val)).restrict (env (.inr tag.val)) fibre.restrict))) ↔
    (∀ tag : {tag // ((fields tag).map (index extra)).isSome},
      let fibre := ((fields tag.val).map (index extra)).get tag.property
      DemandTerm.Eval model (fun name => env (.inl name)) (fibre.expected.lower C)
        ((X.arrow fibre.project).apply ((X.carrier (sort tag.val)).restrict (env (.inr tag.val)) fibre.restrict))) := by
  constructor
  · intro actual tag
    let before : {tag // (fields tag).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    have read := actual before
    generalize fEq : (fields before.val).get before.property = field at read
    have equal : ((fields tag.val).map (index extra)).get tag.property = index extra field :=
      Option.get_map.trans (congrArg (index extra) fEq)
    dsimp only
    rw [equal]
    simpa only [index, code_lower] using (eval_iff extra model _ _).mp read
  · intro actual tag
    let after : {tag // ((fields tag).map (index extra)).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    have read := actual after
    have equal : ((fields after.val).map (index extra)).get after.property =
        index extra ((fields tag.val).get tag.property) := Option.get_map
    dsimp only at read ⊢
    rw [equal] at read
    exact (eval_iff extra model _ _).mpr (by simpa only [index, code_lower] using read)

theorem context_iff {arity : Arity J} (written : Context old arity)
    {X : Diagram.{m,m,m} J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X)
    (env : arity.scope.Env X) :
    written.Valid (reduct extra model) env ↔ (context extra written).Valid model env := by
  induction written with
  | empty => exact Iff.rfl
  | extend earlier fields ih =>
    exact and_congr (ih (fun name => env (.inl name))) (field_valid extra fields model env)

/-- New declarations are checked in the widened signature, so they can
    mention both original and added operations. -/
structure Additions (old : Signature J) where
  domains : ∀ op : extra.Operation, Context (combined extra old) (extra.head op).inputs
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation (combined extra old) i d
  Identity : Type m
  cell : Identity → (combined extra old).Operation
  dimension : Identity → Nat
  face : ∀ name, IdentityConstructor (combined extra old) (cell name) (dimension name)

namespace Additions

variable {extra} (new : Additions extra old) (written : Presentation old)

def domainsOf : Domains (combined extra old) where
  context
    | ⟨.inl operation, tag⟩ => context extra (written.domains.context ⟨operation, tag⟩)
    | ⟨.inr operation, tag⟩ => new.domains ⟨operation, tag⟩

def originalEquation {i d} (equation : Equation old i d) : Equation (combined extra old) i d :=
  ⟨original extra equation.op, equation.face, equation.project, code extra equation.result⟩

def presentation : Presentation (combined extra old) where
  domains := new.domainsOf written
  IndexLaw i d := written.IndexLaw i d ⊕ new.IndexLaw i d
  indexEquation {_ _} := Sum.elim (originalEquation (extra := extra) ∘ written.indexEquation) new.index
  Identity := written.Identity ⊕ new.Identity
  cell := Sum.elim (original extra ∘ written.cell) new.cell
  dimension := Sum.elim written.dimension new.dimension
  identity
    | .inl name => ⟨(written.identity name).dimension, fun side => code extra ((written.identity name).endpoint side)⟩
    | .inr name => new.face name

def originalLaw {i d} (law : written.Law i d) : (new.presentation written).Law i d :=
  match law with
  | .index name => .index (written := new.presentation written) (Sum.inl name)
  | .endpoint name side => .endpoint (written := new.presentation written) (Sum.inl name) side

theorem original_law_exact {i d} (law : written.Law i d) :
    (new.presentation written).equation (new.originalLaw written law) =
      originalEquation (extra := extra) (written.equation law) := by
  cases law <;> rfl

variable {X : Diagram.{m,m,m} J}
  (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X)

theorem reduct_full (whole : FullTarget model ((new.domainsOf written).templates C)) :
    FullTarget (reduct extra model) (written.domains.templates C) := by
  let functional : TargetEvaluation.Functional (reduct extra model) := fun {op} left right => whole.functional left right
  refine ⟨functional, ?_, ?_⟩
  · intro op env exact
    have established := ((written.domains.context op).valid_iff_checks (reduct extra model) functional env).mpr exact
    have enlarged := (context_iff extra (written.domains.context op) model env).mp established
    exact whole.eligible (op := original extra op) env
      (((context extra (written.domains.context op)).valid_iff_checks model whole.functional env).mp enlarged)
  · intro op row guard
    let env := fun slot => (reduct extra model).input row slot
    have enlarged := ((context extra (written.domains.context op)).valid_iff_checks model whole.functional env).mpr
      (whole.reverse (op := original extra op) row)
    have established := (context_iff extra (written.domains.context op) model env).mpr enlarged
    exact ((written.domains.context op).valid_iff_checks (reduct extra model) functional env).mp established guard

theorem reduct_laws (whole : (new.presentation written).RowsCompute model) :
    written.RowsCompute (reduct extra model) := by
  intro i d law
  dsimp only
  intro row
  let equation := written.equation law
  have fromWhole := whole (new.originalLaw written law)
  rw [new.original_law_exact written law] at fromWhole
  have evaluated : DemandTerm.Eval model (fun slot => (reduct extra model).input row slot)
      ((code extra equation.result).lower C) ((equation.lower C).observe ((reduct extra model).output row)) :=
    fromWhole row
  exact (eval_iff extra model _ _).mpr ((code_lower extra equation.result) ▸ evaluated)

end Additions

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append
