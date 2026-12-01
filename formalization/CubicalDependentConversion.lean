import CubicalDependentVectors
import CubicalSimpleChartChange
import CubicalLiteralTermEquality

namespace NatCubical.DependentVectors

open SimpleFunctions (ChartImage Environment Renaming SimpleEq Ty Var checkOpenNativeEqn checkOpenNativeEqn_iff_simpleEq)
open BoundSides (Covers CubeSub Profile)

/-- Chart-local structural conversion for the dependent fragment. Vector
    lengths are compared by source equality in the actual ordinary context. -/
inductive FamilyEq {d : Nat} (chart : Profile d) : {Γ : List Ty} → Family Γ d → Family Γ d → Prop
  | base (type : Ty) : FamilyEq chart (.base type : Family Γ d) (.base type)
  | vec {a b : NatIndex Γ d} : SimpleEq chart a b → FamilyEq chart (.vec a) (.vec b)
  | piNat {a b : Family (.nat :: Γ) d} : FamilyEq chart a b → FamilyEq chart (.piNat a) (.piNat b)

theorem FamilyEq.refl (chart : Profile d) (family : Family Γ d) : FamilyEq chart family family := by
  induction family with
  | base type => exact .base type
  | vec index => exact .vec (.refl index)
  | piNat body ih => exact .piNat (ih chart)

theorem FamilyEq.symm {chart : Profile d} {left right : Family Γ d} (same : FamilyEq chart left right) :
    FamilyEq chart right left := by
  induction same with
  | base type => exact .base type
  | vec eq => exact .vec eq.symm
  | piNat _ ih => exact .piNat ih

theorem FamilyEq.trans {chart : Profile d} {left middle right : Family Γ d}
    (first : FamilyEq chart left middle) (second : FamilyEq chart middle right) : FamilyEq chart left right := by
  induction first with
  | base type => cases second; exact .base type
  | vec eq => cases second with | vec next => exact .vec (eq.trans next)
  | piNat _ ih => cases second with | piNat next => exact .piNat (ih next)

theorem FamilyEq.restrict {chart next : Profile d} {left right : Family Γ d}
    (same : FamilyEq chart left right) (covered : Covers next chart) : FamilyEq next left right := by
  induction same with
  | base type => exact .base type
  | vec eq => exact .vec (.restrict covered eq)
  | piNat _ ih => exact .piNat ih

/-- Both the motive and the ordinary values supplied to it may change by
    conversion. The new bound variable is related to itself. -/
theorem FamilyEq.subst {chart : Profile d} {left right : Family Γ d}
    (same : FamilyEq chart left right) (first next : Environment Γ Δ d)
    (related : ∀ {A} (name : Var Γ A), SimpleEq chart (first name) (next name)) :
    FamilyEq chart (left.subst first) (right.subst next) := by
  induction same generalizing Δ with
  | base type => exact .base type
  | vec eq => exact .vec (eq.subst_related first next related)
  | piNat _ ih =>
    apply FamilyEq.piNat (ih first.lift next.lift ?_)
    intro type name
    cases name with
    | here => exact .refl _
    | there old => exact (related old).rename Var.there

theorem FamilyEq.instantiate {chart : Profile d} {left right : Family (.nat :: Γ) d} {a b : NatIndex Γ d}
    (same : FamilyEq chart left right) (indices : SimpleEq chart a b) :
    FamilyEq chart (left.instantiate a) (right.instantiate b) := by
  apply same.subst
  intro type name
  cases name with
  | here => exact indices
  | there old => exact .refl _

theorem FamilyEq.reindex {chart : Profile d} {left right : Family Γ d} (same : FamilyEq chart left right)
    (sub : CubeSub d e) {next : Profile e} (forced : ChartImage sub chart next) :
    FamilyEq next (left.reindex sub) (right.reindex sub) := by
  induction same with
  | base type => exact .base type
  | vec eq => exact .vec (eq.reindex sub forced)
  | piNat _ ih => exact .piNat ih

inductive NatContext : List Ty → Type
  | empty : NatContext []
  | extend : NatContext Γ → NatContext (.nat :: Γ)

def NatContext.arity : NatContext Γ → Nat
  | .empty => 0
  | .extend before => before.arity + 1

theorem NatContext.shape (context : NatContext Γ) : Γ = List.replicate context.arity .nat := by
  induction context with
  | empty => rfl
  | extend before ih => exact congrArg (List.cons Ty.nat) ih

private def checkIndexWith (shape : Γ = List.replicate v .nat) (chart : Profile d) (a b : NatIndex Γ d) : Bool :=
  checkOpenNativeEqn chart (shape ▸ a) (shape ▸ b)

private theorem checkIndexWith_iff (shape : Γ = List.replicate v .nat) (chart : Profile d) (a b : NatIndex Γ d) :
    checkIndexWith shape chart a b = true ↔ SimpleEq chart a b := by
  subst Γ
  exact checkOpenNativeEqn_iff_simpleEq chart a b

def checkFamily : {Γ : List Ty} → NatContext Γ → Profile d → Family Γ d → Family Γ d → Bool
  | _, _, _, .base a, .base b => decide (a = b)
  | _, context, chart, .vec a, .vec b => checkIndexWith context.shape chart a b
  | _, context, chart, .piNat left, .piNat right => checkFamily (.extend context) chart left right
  | _, _, _, _, _ => false

theorem checkFamily_iff (context : NatContext Γ) (chart : Profile d) (left right : Family Γ d) :
    checkFamily context chart left right = true ↔ FamilyEq chart left right := by
  induction left with
  | base type =>
    cases right with
    | base other =>
      simp only [checkFamily, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact .base _
      · intro same
        cases same
        rfl
    | vec index => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
    | piNat body => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
  | vec index =>
    cases right with
    | base type => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
    | vec other =>
      rw [checkFamily, checkIndexWith_iff]
      exact ⟨fun eq => .vec eq, fun | .vec eq => eq⟩
    | piNat body => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
  | piNat body ih =>
    cases right with
    | base type => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
    | vec index => exact ⟨by simp [checkFamily], fun same => nomatch same⟩
    | piNat other =>
      rw [checkFamily, ih (.extend context) chart other]
      exact ⟨fun eq => .piNat eq, fun | .piNat eq => eq⟩

/-- Keep the inferred family and a chart-local conversion to the requested
    family. The already checked intrinsic term remains in its own fibre. -/
structure ConvertedTerm {d : Nat} (chart : Profile d) (expected : Family Γ d) where
  inferred : Family Γ d
  term : Term Γ d inferred
  conversion : FamilyEq chart inferred expected

def checkTermAt (context : NatContext Γ) (chart : Profile d) {inferred : Family Γ d}
    (term : Term Γ d inferred) (expected : Family Γ d) : Option (ConvertedTerm chart expected) :=
  if checked : checkFamily context chart inferred expected = true then
    some ⟨inferred, term, (checkFamily_iff context chart inferred expected).mp checked⟩
  else none

theorem checkTermAt_isSome_iff (context : NatContext Γ) (chart : Profile d) {inferred : Family Γ d}
    (term : Term Γ d inferred) (expected : Family Γ d) :
    (checkTermAt context chart term expected).isSome = true ↔ FamilyEq chart inferred expected := by
  unfold checkTermAt
  split
  · rename_i accepted
    exact ⟨fun _ => (checkFamily_iff context chart inferred expected).mp accepted, fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro converts
      exact (rejected ((checkFamily_iff context chart inferred expected).mpr converts)).elim

def ConvertedTerm.reindex {chart : Profile d} {expected : Family Γ d} (checked : ConvertedTerm chart expected)
    (sub : CubeSub d e) {next : Profile e} (forced : ChartImage sub chart next) :
    ConvertedTerm next (expected.reindex sub) :=
  ⟨checked.inferred.reindex sub, checked.term.reindex sub, checked.conversion.reindex sub forced⟩

def ConvertedTerm.subst {chart : Profile d} {expected : Family Γ d} (checked : ConvertedTerm chart expected)
    (actual requested : Environment Γ Δ d)
    (equal : ∀ {A} (name : Var Γ A), SimpleEq chart (actual name) (requested name)) :
    ConvertedTerm chart (expected.subst requested) :=
  ⟨checked.inferred.subst actual, checked.term.subst actual, checked.conversion.subst actual requested equal⟩

/-- Check a dependent application using both the inferred motive and the
    requested motive. The output conversion also accounts for an equation
    between the supplied index and the index written in the target type. -/
def ConvertedTerm.app {chart : Profile d} {requested : Family (.nat :: Γ) d}
    (checked : ConvertedTerm chart (.piNat requested)) {actual written : NatIndex Γ d}
    (indices : SimpleEq chart actual written) : ConvertedTerm chart (requested.instantiate written) := by
  obtain ⟨inferred, term, converts⟩ := checked
  cases inferred with
  | base type => exact False.elim (by cases converts)
  | vec index => exact False.elim (by cases converts)
  | piNat inferred =>
    have motives : FamilyEq chart inferred requested := by
      cases converts with
      | piNat same => exact same
    exact ⟨inferred.instantiate actual, term.app actual, motives.instantiate indices⟩

section ChartExample

private def sampleContext : NatContext [.nat] := .extend .empty
private def sampleIndex : NatIndex [.nat] 1 := .var .here
private def boxIndexCode : BoundSides.Expr 1 1 := .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem boxIndexTyped : BoundSides.Typed boxIndexCode :=
  BoundSides.Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def boxedIndex : NatIndex [.nat] 1 := .natOp boxIndexCode boxIndexTyped (fun _ => sampleIndex)

private theorem boxedIndex_on_face : SimpleEq [(0, true)] boxedIndex sampleIndex := by
  have native : BoundSides.Eqn [(0, true)] boxIndexCode (.var 0) :=
    .full (branch := ([(0, true)], .var 0)) boxIndexTyped List.mem_cons_self (fun _ member => member)
  exact (SimpleEq.payload native (fun _ => sampleIndex)).trans (SimpleEq.input 0 (fun _ => sampleIndex))

private def repeatArgument : Term [.nat] 1 (.piNat (.vec (.var .here))) :=
  .lam (.replicate (.var .here) (.base (.var .here)))

private def checkedRepeat : ConvertedTerm (d := 1) [(0, true)] (.piNat (.vec (.var .here)) : Family [.nat] 1) :=
  ⟨_, repeatArgument, FamilyEq.refl _ _⟩

private def checkedApplication : ConvertedTerm (d := 1) [(0, true)] (.vec sampleIndex) :=
  checkedRepeat.app boxedIndex_on_face

example : checkedApplication.inferred = .vec boxedIndex := rfl

#guard checkFamily sampleContext [(0, true)] (.vec boxedIndex) (.vec sampleIndex)
#guard !(checkFamily sampleContext [] (.vec boxedIndex) (.vec sampleIndex))
#guard (checkTermAt sampleContext [(0, true)] (repeatArgument.app boxedIndex) (.vec sampleIndex)).isSome

private def upperEndpoint : CubeSub 1 0 := CubeSub.fromBasic (fun _ => .endpoint true)

private theorem upperEndpoint_forces : ChartImage upperEndpoint [(0, true)] [] := by
  refine ⟨[], ?_, BoundSides.covers_empty []⟩
  rw [upperEndpoint, BoundSides.pullCube_basic]
  exact List.mem_cons_self

example : FamilyEq ([] : Profile 0) ((Family.vec boxedIndex).reindex upperEndpoint)
    ((Family.vec sampleIndex).reindex upperEndpoint) :=
  (FamilyEq.vec boxedIndex_on_face).reindex upperEndpoint upperEndpoint_forces

end ChartExample

end NatCubical.DependentVectors
