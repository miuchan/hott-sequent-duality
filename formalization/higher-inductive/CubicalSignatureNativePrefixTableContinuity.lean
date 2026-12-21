import CubicalSignatureNativePrefixArityContinuity

namespace NatCubical.Glue.Sections.SignatureNativePrefixTableContinuity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeArityMotionTables (Tables)
open SignatureNativePrefixArityContinuity (StageCocone Continuous common_representatives common_equalizer)
open PrincipalMatching (SortCategory DirectedStages)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y z

noncomputable section

variable {K Q : Context.{u}} (q : Map Q K)

section Requests

variable {d : Nat} (parameter : K.At d)

/-- One generalized probe of the actual fixed fibre over the named
    external parameter. Degrees, substitutions and slots are retained. -/
structure Probe where
  degree : Nat
  sub : CubeSub d degree
  slot : Q.At degree
  over : q.apply slot = K.restrict parameter sub

namespace Probe

variable {q parameter}

def restrict (probe : Probe q parameter) {e : Nat} (step : CubeSub probe.degree e) : Probe q parameter where
  degree := e
  sub := probe.sub.thenDo step
  slot := Q.restrict probe.slot step
  over := (q.natural probe.slot step).symm.trans
    ((congrArg (fun base => K.restrict base step) probe.over).trans (K.compose parameter probe.sub step))

def congruent (probe : Probe q parameter) (next : CubeSub d probe.degree)
    (same : CubeEquivalent probe.sub next) : Probe q parameter :=
  ⟨probe.degree, next, probe.slot, probe.over.trans (K.congruent parameter same)⟩

end Probe

/-- The exact equations needed to make the lifted values a native table. -/
inductive Relation where
  | restrict (probe : Probe q parameter) {e : Nat} (step : CubeSub probe.degree e)
  | congruent (probe : Probe q parameter) (next : CubeSub d probe.degree) (same : CubeEquivalent probe.sub next)

namespace Relation

variable {q parameter}

def target : Relation q parameter → Probe q parameter
  | .restrict probe step => probe.restrict step
  | .congruent probe next same => probe.congruent next same

abbrev degree (equation : Relation q parameter) := equation.target.degree

def first {A : Presheaf.{u+1}} (values : ∀ probe : Probe q parameter, A.At probe.degree) :
    (equation : Relation q parameter) → A.At equation.degree
  | .restrict probe step => A.restrict (values probe) step
  | .congruent probe _ _ => values probe

abbrev next {A : Presheaf.{u+1}} (values : ∀ probe : Probe q parameter, A.At probe.degree)
    (equation : Relation q parameter) : A.At equation.degree := values equation.target

theorem first_map {A T : Presheaf.{u+1}} (move : Map A T)
    (values : ∀ probe : Probe q parameter, A.At probe.degree) (equation : Relation q parameter) :
    move.apply (equation.first values) = equation.first (fun probe => move.apply (values probe)) := by
  cases equation with
  | restrict probe step => exact (move.natural (values probe) step).symm
  | congruent _ _ _ => rfl

end Relation

end Requests

/-- Depend only on bounds for the probes and equations of each actual
    fixed external fibre, allowing a directed set of suitable size. -/
structure FibreBounds (stages : DirectedStages.{z}) : Prop where
  probes : ∀ {d : Nat} (parameter : K.At d), stages.HasCommonBound (Probe q parameter)
  relations : ∀ {d : Nat} (parameter : K.At d), stages.HasCommonBound (Relation q parameter)

section Continuous

variable {B : Context.{u}} {C : SortCategory.{x,y}} {D : DirectedStages.{z}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {stages : StageCocone D C} {S : Shape P} (coordinate : Morphism S (external P Q))
  (support : FibreBounds q D) (continuous : Continuous stages S)

private abbrev Value (a : C.Obj) {d : Nat} (k : K.At d) :=
  ∀ point : Probe q k, (S.space a).At point.degree

private abbrev Table (X : C.Obj) := Tables q (coordinate.map X)

private abbrev reads {X : C.Obj} {d : Nat} (table : (Table q coordinate X).At d)
    (probe : Probe q table.1) :=
  table.2.apply probe.sub probe.slot probe.over

private theorem reads_equal {X : C.Obj} {d e : Nat} {first next : (Table q coordinate X).At d}
    (same : first = next) (sub : CubeSub d e) (slot : Q.At e)
    (before : q.apply slot = K.restrict first.1 sub) (after : q.apply slot = K.restrict next.1 sub) :
    first.2.apply sub slot before = next.2.apply sub slot after := by
  subst next
  rfl

private theorem read_equation {d : Nat} (table : (Table q coordinate stages.tip).At d)
    (relation : Relation q table.1) :
    relation.first (reads q coordinate table) = relation.next (reads q coordinate table) := by
  cases relation with
  | restrict probe next => exact table.2.natural probe.sub probe.slot probe.over next _
  | congruent probe next same => exact table.2.congruent same probe.slot probe.over _

private theorem stays_in_slot {d : Nat} (table : (Table q coordinate stages.tip).At d) (a : D.Stage)
    (values : Value q (stages.model a) table.1)
    (exact : ∀ probe, (stages.read S a).apply (values probe) = reads q coordinate table probe)
    (probe : Probe q table.1) :
    (coordinate.map (stages.model a)).apply (values probe) = probe.slot :=
  (congrArg (fun map => map.apply (values probe)) (coordinate.natural (stages.leg a))).trans
    ((congrArg (coordinate.map stages.tip).apply (exact probe)).trans
      (table.2.atArgument probe.sub probe.slot probe.over))

private theorem equality_at_tip {d : Nat} (table : (Table q coordinate stages.tip).At d) (a : D.Stage)
    (values : Value q (stages.model a) table.1)
    (exact : ∀ probe, (stages.read S a).apply (values probe) = reads q coordinate table probe)
    (relation : Relation q table.1) :
    (stages.read S a).apply (relation.first values) = (stages.read S a).apply (relation.next values) := by
  have RHS : (stages.read S a).apply (relation.next values) = relation.next (reads q coordinate table) := exact relation.target
  have eqs : (fun probe => (stages.read S a).apply (values probe)) = reads q coordinate table :=
    funext exact
  exact ((relation.first_map (stages.read S a) values).trans
    (congrArg (fun atProbe => relation.first atProbe) eqs)).trans
      ((read_equation q coordinate table relation).trans RHS.symm)

private def nameTable {d : Nat} (k : K.At d) (a : D.Stage) (values : Value q (stages.model a) k)
    (inSlot : ∀ probe, (coordinate.map (stages.model a)).apply (values probe) = probe.slot)
    (equations : ∀ relation : Relation q k, relation.first values = relation.next values) :
    (Table q coordinate (stages.model a)).At d :=
  ⟨k, {
    apply sub slot over := values ⟨_, sub, slot, over⟩
    atArgument sub slot over := inSlot ⟨_, sub, slot, over⟩
    natural sub slot over next _ := equations (.restrict ⟨_, sub, slot, over⟩ next)
    congruent same slot over _ := equations (.congruent ⟨_, _, slot, over⟩ _ same) }⟩

include continuous in
theorem table_represented {d : Nat} (table : (Table q coordinate stages.tip).At d)
    (probes : D.HasCommonBound (Probe q table.1)) (relations : D.HasCommonBound (Relation q table.1)) :
    ∃ a, ∃ original : (Table q coordinate (stages.model a)).At d,
      (stages.read (tabulate q coordinate) a).apply original = table := by
  obtain ⟨a, values, correct⟩ := common_representatives (fun _ : Probe q table.1 => S) Probe.degree
    probes (fun _ => continuous) (reads q coordinate table)
  obtain ⟨b, advance, _advanceAgain, equations⟩ := common_equalizer (fun _ : Relation q table.1 => S)
    Relation.degree relations (fun _ => continuous)
    (fun relation => relation.first values) (fun relation => relation.next values)
    (equality_at_tip q coordinate table a values correct)
  let repaired : Value q (stages.model b) table.1 := fun probe => (stages.move S advance).apply (values probe)
  have repairedReads (probe : Probe q table.1) :
      (stages.read S b).apply (repaired probe) = reads q coordinate table probe :=
    (stages.read_move S advance (values probe)).trans (correct probe)
  have repairedEquations (relation : Relation q table.1) :
      relation.first repaired = relation.next repaired :=
    (relation.first_map (stages.move S advance) values).symm.trans (equations relation)
  refine ⟨b, nameTable q coordinate table.1 b repaired
    (stays_in_slot q coordinate table b repaired repairedReads) repairedEquations, ?_⟩
  exact Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun sub slot proof =>
    repairedReads ⟨_, sub, slot, proof⟩))

include continuous in
theorem table_equalized {a b : D.Stage} {d : Nat}
    (old : (Table q coordinate (stages.model a)).At d) (new : (Table q coordinate (stages.model b)).At d)
    (probes : D.HasCommonBound (Probe q old.1))
    (same : (stages.read (tabulate q coordinate) a).apply old = (stages.read (tabulate q coordinate) b).apply new) :
    ∃ common, ∃ first : D.reaches a common, ∃ next : D.reaches b common,
      (stages.move (tabulate q coordinate) first).apply old = (stages.move (tabulate q coordinate) next).apply new := by
  rcases old with ⟨oldParameter, oldValues⟩
  rcases new with ⟨newParameter, newValues⟩
  have parameterSame : oldParameter = newParameter := congrArg Sigma.fst same
  subst newParameter
  have coordinateSame (probe : Probe q oldParameter) :
      (stages.read S a).apply (oldValues.apply probe.sub probe.slot probe.over) =
        (stages.read S b).apply (newValues.apply probe.sub probe.slot probe.over) :=
    reads_equal q coordinate same probe.sub probe.slot probe.over probe.over
  obtain ⟨common, first, next, pairEqual⟩ := common_equalizer (fun _ : Probe q oldParameter => S)
    Probe.degree probes (fun _ => continuous)
    (fun probe => oldValues.apply probe.sub probe.slot probe.over)
    (fun probe => newValues.apply probe.sub probe.slot probe.over) coordinateSame
  exact ⟨common, first, next, Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun sub slot fits =>
    pairEqual ⟨_, sub, slot, fits⟩))⟩

include support continuous in
/-- Actual dependent tabulation preserves this directed pointwise
    colimit when its fixed external fibres have bounded probe and
    relation supports. Its canonical comparison is a cubical isomorphism. -/
theorem continuous_tabulate : Continuous stages (tabulate q coordinate) where
  represented table := table_represented q coordinate continuous table (support.probes table.1) (support.relations table.1)
  equalized old new same := table_equalized q coordinate continuous old new (support.probes old.1) same

end Continuous
section Syntax

open SignatureNativePrefixExpressions (indices totals)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixArityContinuity
  (continuous_fixed continuous_path continuous_product continuous_pullback continuous_guard)

variable {B : Context.{u}} {C : SortCategory.{x,y}} {D : DirectedStages.{z}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {stages : StageCocone D C}

variable (direction : DirectedStages.{z})

/-- The same actual generated syntax can contain external tables if
    their original generalized fibres have suitable stage bounds. -/
def Supported : {A : Shape P} → Generated P A → Prop
  | _, .index | _, .total | _, .fixed _ => True
  | _, .paths body => Supported body
  | _, .products (J := J) _ parts => direction.HasCommonBound J ∧ ∀ j, Supported (parts j)
  | _, .compatible _ _ left right common => Supported left ∧ Supported right ∧ Supported common
  | _, .table query _ body => FibreBounds query direction ∧ Supported body
  | _, .guard _ _ body => Supported body

/-- Pointwise continuity of the active carriers extends to all shown
    operations with their actual position and fibre size bounds. -/
theorem generated_continuity {A : Shape P} (tree : Generated P A)
    (baseIndex : Continuous stages (indices P)) (baseTotal : Continuous stages (totals P))
    (support : Supported D tree) : Continuous stages A := by
  induction tree with
  | index => exact baseIndex
  | total => exact baseTotal
  | fixed K => exact continuous_fixed K
  | paths _ ih => exact continuous_path (ih support)
  | products part _ ih => exact continuous_product part support.1 (fun j => ih j (support.2 j))
  | compatible l r _ _ _ ihL ihR ihC => exact continuous_pullback l r (ihL support.1) (ihR support.2.1) (ihC support.2.2)
  | table q coordinate _ ih => exact continuous_tabulate q coordinate support.1 (ih support.2)
  | guard parameter face _ ih => exact continuous_guard parameter face (ih support)

end Syntax
end
end NatCubical.Glue.Sections.SignatureNativePrefixTableContinuity
