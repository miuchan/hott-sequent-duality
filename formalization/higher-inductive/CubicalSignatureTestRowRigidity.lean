import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.TestRowRigidity

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows)
open BoundSides (CubeSub Dimension)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {X Y : Diagram.{m,m,m} J} {sig : Signature J}
  {source : Rows (C := C) sig X} {target : Rows (C := C) sig Y}

private def parameterBit (d k : Nat) (bit : Bool) : (representable d).At k :=
  Quot.mk _ (fun _ => if bit then .top else .bottom : CubeSub d k)

private def bitOfOne {k : Nat} : (representable 1).At k → Bool :=
  Quot.lift (fun (map : CubeSub 1 k) => (map 0).erase.eval (fun _ => false))
    (fun _ _ same => same 0 (fun _ => false))

private theorem parameterBits_ne (k : Nat) :
    parameterBit 1 k false ≠ parameterBit 1 k true := by
  intro equal
  have compare := congrArg bitOfOne equal
  exact Bool.noConfusion compare

/-- The test rows with independent parameter coordinates cannot
    themselves form a full model, even in a single test dimension
    as soon as one actual constructor row exists. -/
theorem tests_not_functional {op : sig.Operation} (original : source.Row op) :
    ¬ TargetEvaluation.Functional (Tests.records source 1) := by
  intro functional
  let lower : Tests.Entry source op 1 :=
    ⟨original,fun _ => parameterBit 1 _ false,parameterBit 1 _ false⟩
  let upper : Tests.Entry source op 1 :=
    ⟨original,fun _ => parameterBit 1 _ false,parameterBit 1 _ true⟩
  have outputs := functional lower upper (fun _ => rfl)
  exact parameterBits_ne _ (congrArg Prod.snd outputs)

/-- A cube is rigid under the arbitrary representable parameters of
    the strict test on the source rows. -/
def RigidAt {d : Nat} (cell : Cell source target d) (sort : J.Obj) {k : Nat}
    (value : (X.carrier sort).At k) : Prop :=
  ∀ first next : (representable d).At k,
    (cell.value.component sort).apply (value,first) =
      (cell.value.component sort).apply (value,next)

/-- In every test dimension, functionality of the target forces
    literal independence of every actual constructor output from
    its entire representable parameter coordinate. -/
theorem output_rigid {d : Nat} (functional : TargetEvaluation.Functional target)
    (cell : Cell source target d) {op : sig.Operation} (row : source.Row op) :
    RigidAt cell (sig.head op).sort (source.output row) := by
  intro first next
  let left : Tests.Entry source op d := ⟨row,fun _ => parameterBit d _ false,first⟩
  let right : Tests.Entry source op d := ⟨row,fun _ => parameterBit d _ false,next⟩
  have sameInputs : ∀ slot, target.input (cell.rows.row left) slot = target.input (cell.rows.row right) slot :=
    fun slot => (cell.rows.input left slot).trans (cell.rows.input right slot).symm
  exact (cell.rows.output left).symm.trans
    ((functional (cell.rows.row left) (cell.rows.row right) sameInputs).trans (cell.rows.output right))

private def constant (Value : Type m) : Presheaf.{m} where
  At _ := Value
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

/-- The output observation is a signed natural map to a literal
    constant presheaf. It therefore descends through the existing
    cubical path components of the actual strict mapping tests. -/
def observeOutput (functional : TargetEvaluation.Functional target)
    {op : sig.Operation} (row : source.Row op) :
    Map (global source target)
      (constant ((Y.carrier (sig.head op).sort).At (sig.head op).cube)) where
  apply {d} cell :=
    (cell.value.component (sig.head op).sort).apply (source.output row,parameterBit d _ false)
  natural cell _sub := output_rigid functional cell row _ _

theorem observe_connected (functional : TargetEvaluation.Functional target)
    {op : sig.Operation} (row : source.Row op) {d : Nat} {first next : (global source target).At d}
    (connected : Components.Connected (global source target) d first next) :
    (observeOutput functional row).apply first = (observeOutput functional row).apply next := by
  induction connected with
  | refl => rfl
  | edge line =>
    exact ((observeOutput functional row).natural line (CubeSub.close false)).symm.trans
      ((observeOutput functional row).natural line (CubeSub.close true))
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def observeComponent (functional : TargetEvaluation.Functional target)
    {op : sig.Operation} (row : source.Row op) {d : Nat} :
    (Components.presheaf (global source target)).At d → (Y.carrier (sig.head op).sort).At (sig.head op).cube :=
  Quot.lift (fun cell => (observeOutput functional row).apply cell)
    (fun _ _ connected => observe_connected functional row connected)

theorem observe_strict (functional : TargetEvaluation.Functional target)
    {op : sig.Operation} (row : source.Row op) (strict : Cell.Ordinary source target) :
    (observeOutput functional row).apply (Cell.fromStrict strict) =
      (strict.1.component (sig.head op).sort).apply (source.output row) :=
  rfl

theorem strict_different_component (functional : TargetEvaluation.Functional target)
    {op : sig.Operation} (row : source.Row op) (first next : Cell.Ordinary source target)
    (different : (first.1.component (sig.head op).sort).apply (source.output row) ≠
      (next.1.component (sig.head op).sort).apply (source.output row)) :
    (Quot.mk (Components.Connected (global source target) 0) (Cell.fromStrict first) :
      (Components.presheaf (global source target)).At 0) ≠ Quot.mk _ (Cell.fromStrict next) := by
  intro agrees
  exact different (congrArg (observeComponent functional row) agrees)

/-- Every signed restriction and sort projection of an actual
    constructor output is still detected by the mapping test. -/
inductive ObservedOutput (source : Rows (C := C) sig X) :
    {sort : J.Obj} → {cube : Nat} → (X.carrier sort).At cube → Prop
  | row {op : sig.Operation} (value : source.Row op) : ObservedOutput source (source.output value)
  | restrict {sort : J.Obj} {d e : Nat} {value : (X.carrier sort).At d}
      (sub : CubeSub d e) : ObservedOutput source value → ObservedOutput source ((X.carrier sort).restrict value sub)
  | project {fromSort toSort : J.Obj} {d : Nat} {value : (X.carrier fromSort).At d}
      (arrow : J.Hom fromSort toSort) :
      ObservedOutput source value → ObservedOutput source ((X.arrow arrow).apply value)

theorem same_on_observed_outputs (functional : TargetEvaluation.Functional target)
    {first next : Cell.Ordinary source target}
    (same : (Quot.mk (Components.Connected (global source target) 0) (Cell.fromStrict first) :
      (Components.presheaf (global source target)).At 0) = Quot.mk _ (Cell.fromStrict next))
    {sort : J.Obj} {d : Nat} {value : (X.carrier sort).At d} (observed : ObservedOutput source value) :
    (first.1.component sort).apply value = (next.1.component sort).apply value := by
  induction observed with
  | row row => exact congrArg (observeComponent functional row) same
  | restrict sub _ ih =>
    exact ((first.1.component _).natural _ sub).symm.trans
      ((congrArg (fun cube => (Y.carrier _).restrict cube sub) ih).trans
        ((next.1.component _).natural _ sub))
  | project arrow _ ih =>
    exact (first.1.commutes arrow _).symm.trans
      ((congrArg (Y.arrow arrow).apply ih).trans (next.1.commutes arrow _))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.TestRowRigidity
