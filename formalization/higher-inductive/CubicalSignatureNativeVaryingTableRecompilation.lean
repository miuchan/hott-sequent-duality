import CubicalSignatureNativeVaryingTableRuleBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTableRecompilation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (model)
open SignatureNativeVaryingTableRule (input externalParameter result operandAt operand_index)
open SignatureNativeVaryingTableRuleBaseChange (tableInput tableParameter tableResult tableOperand tableOperand_index)
open SignatureNativeArityMotionTablesBaseChange (slots slotBase oldSlot liftSlot)
open SignatureNativeArityMotions (Morphism)
open DependentProduct (Section)

universe u

noncomputable section

variable {B K Q K' : Context.{u}} (q : Map Q K) {X Y : Model B}

private abbrev At (q : Map Q K) (X : Model B) (d : Nat) := ((input q B).space X).At d
private abbrev param (point : At q X d) := ((externalParameter q).map X).apply point
private abbrev index (point : At q X d) := ((result q).map X).apply point
private abbrev slotAt (k : K.At d) (sub : CubeSub d e) (slot : Q.At e) :=
  q.apply slot = K.restrict k sub

private theorem operand_natural (point : At q X d) (sub : CubeSub d e) (slot : Q.At e)
    (named : slotAt q (param q point) sub slot) (next : CubeSub e f)
    (after : slotAt q (param q point) (sub.thenDo next) (Q.restrict slot next)) :
    X.total.family.total.restrict (operandAt q point sub slot named) next =
      operandAt q point (sub.thenDo next) (Q.restrict slot next) after :=
  congrArg (fun value => value ⟨false⟩) (point.val.1.2.natural sub slot named next after)

private theorem operand_congruent (point : At q X d) {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (slot : Q.At e) (named : slotAt q (param q point) sub slot) (after : slotAt q (param q point) next slot) :
    operandAt q point sub slot named = operandAt q point next slot after :=
  congrArg (fun value => value ⟨false⟩) (point.val.1.2.congruent same slot named after)

private theorem operand_slot (point : At q X d) (sub : CubeSub d e)
    {first next : Q.At e} (same : first = next) (before : slotAt q (param q point) sub first)
    (after : slotAt q (param q point) sub next) :
    operandAt q point sub first before = operandAt q point sub next after := by
  subst next
  rfl

private theorem pair_parameter (point : At q X d) : point.val.2 ⟨true⟩ = param q point :=
  congrArg Sigma.fst point.property

private theorem entry_ext {first next : At q X d}
    (params : param q first = param q next) (indices : index q first = index q next)
    (values : ∀ {e} (sub : CubeSub d e) (slot : Q.At e) (before : slotAt q (param q first) sub slot)
      (after : slotAt q (param q next) sub slot), operandAt q first sub slot before = operandAt q next sub slot after) :
    first = next := by
  apply Subtype.ext
  apply Prod.ext
  · refine Sigma.ext params (Section.dependent_ext params ?_)
    intro e sub slot before after
    refine funext fun ⟨side⟩ => ?_
    cases side
    · exact values sub slot before after
    · exact (first.val.1.2.atArgument sub slot before).trans (next.val.1.2.atArgument sub slot after).symm
  · refine funext fun ⟨side⟩ => ?_
    cases side
    · exact indices
    · exact (pair_parameter q first).trans (params.trans (pair_parameter q next).symm)

private abbrev Cells (k : K.At d) (X : Model B) :=
  ∀ {e} (sub : CubeSub d e) (slot : Q.At e), slotAt q k sub slot → X.total.family.total.At e

/-- Name in the original compiled input, using the actual section and the computed index. -/
private def nameAt (X : Model B) (k : K.At d) (a : X.index.family.total.At d) (cells : Cells q k X)
    (atIndex : ∀ {e} (sub : CubeSub d e) (slot : Q.At e) (named : slotAt q k sub slot),
      X.projection.value.apply (cells sub slot named) = X.index.family.total.restrict a sub)
    (natural : ∀ {e f} (sub : CubeSub d e) (slot : Q.At e) (named : slotAt q k sub slot) (next : CubeSub e f)
      (after : slotAt q k (sub.thenDo next) (Q.restrict slot next)),
      X.total.family.total.restrict (cells sub slot named) next = cells (sub.thenDo next) (Q.restrict slot next) after)
    (congruent : ∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
      ∀ (slot : Q.At e) (before : slotAt q k sub slot) (after : slotAt q k next slot),
      cells sub slot before = cells next slot after) : At q X d := by
  refine ⟨(⟨k, ?_⟩, fun ⟨side⟩ => match side with | false => a | true => k), ?_⟩
  · exact {
      apply := fun sub slot named ⟨side⟩ => match side with
        | false => cells sub slot named
        | true => slot
      atArgument := fun _ _ _ => rfl
      natural := fun sub slot named next after => funext fun ⟨side⟩ => match side with
        | false => natural sub slot named next after
        | true => rfl
      congruent := fun same slot before after => funext fun ⟨side⟩ => match side with
        | false => congruent same slot before after
        | true => rfl }
  · refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub slot named
    exact funext fun ⟨side⟩ => match side with
      | false => (atIndex sub slot named).symm
      | true => rfl

section Recompile

variable (change : Map K' K)

private abbrev q' := slotBase q change
private abbrev Fresh (X : Model B) (d : Nat) := At (q' q change) X d
private abbrev Pulled (X : Model B) (d : Nat) := ((tableInput q change B).space X).At d

private theorem lifted_natural (k : K'.At d) (probe : CubeSub d e) (slot : Q.At e)
    (named : slotAt q (change.apply k) probe slot) (next : CubeSub e f)
    (after : slotAt q (change.apply k) (probe.thenDo next) (Q.restrict slot next)) :
    (slots q change).restrict (liftSlot q change k probe slot named) next =
      liftSlot q change k (probe.thenDo next) (Q.restrict slot next) after :=
  Subtype.ext (Prod.ext (K'.compose k probe next) rfl)

private theorem lifted_congruent (k : K'.At d) {probe next : CubeSub d e}
    (same : CubeEquivalent probe next) (slot : Q.At e)
    (named : slotAt q (change.apply k) probe slot) (after : slotAt q (change.apply k) next slot) :
    liftSlot q change k probe slot named = liftSlot q change k next slot after :=
  Subtype.ext (Prod.ext (K'.congruent k same) rfl)

private def forwardAt (point : Fresh q change X d) : Pulled q change X d :=
  let k := param (q' q change) point
  let a := index (q' q change) point
  let cells : Cells q (change.apply k) X := fun sub slot named =>
    operandAt (q' q change) point sub (liftSlot q change k sub slot named) rfl
  let old := nameAt q X (change.apply k) a cells
    (fun sub slot named => operand_index (q' q change) point sub (liftSlot q change k sub slot named) rfl)
    (fun sub slot named next after =>
      let lift := liftSlot q change k sub slot named
      let fits := K'.compose k sub next
      (operand_natural (q' q change) point sub lift rfl next fits).trans
        (operand_slot (q' q change) point (sub.thenDo next)
          (lifted_natural q change k sub slot named next after) fits rfl))
    (fun same slot named after =>
      let fits := K'.congruent k same
      (operand_congruent (q' q change) point same (liftSlot q change k _ slot named) rfl fits).trans
        (operand_slot (q' q change) point _
          (lifted_congruent q change k same slot named after) fits rfl))
  ⟨(k, old), rfl⟩

private theorem priorSlot (point : Pulled q change X d) (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : slotAt (q' q change) point.val.1 probe slot) :
    slotAt q (param q point.val.2) probe ((oldSlot q change).apply slot) :=
  slot.property.trans ((congrArg change.apply named).trans ((change.natural point.val.1 probe).symm.trans
    (congrArg (fun base => K.restrict base probe) point.property.symm)))

private def backwardAt (point : Pulled q change X d) : Fresh q change X d :=
  let old := point.val.2
  let cells : Cells (q' q change) point.val.1 X := fun sub slot named =>
    operandAt q old sub ((oldSlot q change).apply slot) (priorSlot q change point sub slot named)
  nameAt (q' q change) X point.val.1 (index q old) cells
    (fun sub slot named => operand_index q old sub _ (priorSlot q change point sub slot named))
    (fun sub slot named next after => operand_natural q old sub _ (priorSlot q change point sub slot named) next
      (priorSlot q change point (sub.thenDo next) ((slots q change).restrict slot next) after))
    (fun same slot named after => operand_congruent q old same _ (priorSlot q change point _ slot named)
      (priorSlot q change point _ slot after))

private theorem backward_forward (point : Fresh q change X d) :
    backwardAt q change (forwardAt q change point) = point := by
  apply entry_ext (q' q change)
  · rfl
  · rfl
  · intro e sub slot before after
    let lifted := liftSlot q change (param (q' q change) point) sub slot.val.2
      (priorSlot q change (forwardAt q change point) sub slot before)
    have same : lifted = slot := Subtype.ext (Prod.ext after.symm rfl)
    exact operand_slot (q' q change) point sub same rfl after

private theorem forward_backward (point : Pulled q change X d) :
    forwardAt q change (backwardAt q change point) = point := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply entry_ext q
    · exact point.property.symm
    · rfl
    · intro e sub slot before after
      rfl

/-- A literal reindexed input names the same generalized table in the
    freshly compiled rule. The name commutes with the entire arity motion. -/
def backward : Morphism (tableInput q change B) (input (q' q change) B) where
  map X :=
    { apply := backwardAt q change
      natural entry sub := by
        apply entry_ext (q' q change)
        · rfl
        · rfl
        · intros
          rfl }
  natural f := Map.equal_of_apply_eq fun entry => by
    apply entry_ext (q' q change)
    · rfl
    · rfl
    · intros
      rfl
  preserves f := Map.equal_of_apply_eq fun entry => by
    apply entry_ext (q' q change)
    · rfl
    · rfl
    · intros
      rfl

private theorem backward_injective {first next : Pulled q change X d}
    (same : backwardAt q change first = backwardAt q change next) : first = next :=
  (forward_backward q change first).symm.trans
    ((congrArg (forwardAt q change) same).trans (forward_backward q change next))

/-- Fresh recompilation gives the actual Cartesian arity restriction,
    through a morphism preserving every complete native motion. -/
def forward : Morphism (input (q' q change) B) (tableInput q change B) where
  map X :=
    { apply := forwardAt q change
      natural entry sub := by
        apply backward_injective q change
        let old := forwardAt q change entry
        let next := ((input (q' q change) B).space X).restrict entry sub
        exact (((backward q change).map X).natural old sub).symm.trans
          ((congrArg (fun point => ((input (q' q change) B).space X).restrict point sub)
            (backward_forward q change entry)).trans
              (backward_forward q change next).symm) }
  natural f := Map.equal_of_apply_eq fun entry => by
    apply backward_injective q change
    let old := forwardAt q change entry
    let next := ((input (q' q change) B).change f).apply entry
    exact (congrArg (fun move => move.apply old) ((backward q change).natural f)).symm.trans
      ((congrArg ((input (q' q change) B).change f).apply (backward_forward q change entry)).trans
        (backward_forward q change next).symm)
  preserves f := Map.equal_of_apply_eq fun entry => by
    apply backward_injective q change
    let old := forwardAt q change entry
    let next := ((input (q' q change) B).motion f).apply entry
    exact (congrArg (fun move => move.apply old) ((backward q change).preserves f)).symm.trans
      ((congrArg ((input (q' q change) B).motion f).apply (backward_forward q change entry)).trans
        (backward_forward q change next).symm)

theorem forward_backward_id :
    (forward (B := B) q change).thenMap (backward q change) = Morphism.id (input (q' q change) B) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq (backward_forward q change))

theorem backward_forward_id :
    (backward (B := B) q change).thenMap (forward q change) = Morphism.id (tableInput q change B) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq (forward_backward q change))

theorem forward_parameter :
    (forward (B := B) q change).thenMap (tableParameter q change) = externalParameter (q' q change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem forward_result :
    (forward (B := B) q change).thenMap (tableResult q change) = result (q' q change) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

/-- The actual freshly compiled operand is the very same native member
    in the reindexed arity, at every generalized external slot. -/
theorem operand_read (point : Pulled q change X d) (sub : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict (((tableParameter q change).map X).apply point) sub) :
    operandAt (q' q change) (((backward q change).map X).apply point) sub slot named =
      tableOperand q change point sub slot named := rfl

section Guard

open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeVaryingTableRuleBaseChange (reindexedFace reindexSelector tableRule tableBoundary_reads)

variable (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selects : select.thenMap q = inclusion face)

private theorem selector_over :
    (reindexSelector q change face select selects).thenMap (q' q change) =
      inclusion (reindexedFace change face) :=
  Map.equal_of_apply_eq fun _ => rfl

def freshRule : SignatureNativeGuardedCellModels.Rule (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  SignatureNativeVaryingTableRule.rule (q' q change) (reindexedFace change face) (reindexSelector q change face select selects)
    (selector_over q change face select selects)

/-- The boundary of the fresh compiler reads exactly the reindexed
    boundary, with the same selected external slot. -/
theorem freshBoundary_reads {d : Nat}
    (point : (faceContext ((tableRule q change face select selects).arity.face X)).At d) :
    ((freshRule (B := B) q change face select selects).boundary X).apply
      ⟨((backward q change).map X).apply point.val, point.property⟩ =
    ((tableRule q change face select selects).boundary X).apply point :=
  (tableBoundary_reads q change face select selects point).symm

end Guard

end Recompile

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTableRecompilation
