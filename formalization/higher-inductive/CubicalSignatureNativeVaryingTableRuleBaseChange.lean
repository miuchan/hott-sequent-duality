import CubicalSignatureNativeArityMotionTablesBaseChange
import CubicalSignatureNativeVaryingTableRule

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTableRuleBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeArityMotions (Shape Morphism constant indices totals)
open SignatureNativeArityMotionTablesBaseChange (external)
open SignatureNativeArityMotionPullbacks (pullback left right square)
open SignatureNativeGuardedRuleCompilation (arity guardShape guardInclusion compile)
open SignatureNativeGuardedCellFilling (pullFace inclusion)

universe u

noncomputable section

section Guarded

variable {B K K' : Context.{u}} {input : Shape B}
  (parameter : Morphism input (constant B K)) (change : Map K' K)
  (face : CofibrantParameterFace Cofibrations.original K)

def reindexedInput : Shape B := pullback (external change) parameter

def reindexedParameter : Morphism (reindexedInput parameter change) (constant B K') :=
  left (external change) parameter

def inputProjection : Morphism (reindexedInput parameter change) input :=
  right (external change) parameter

def reindexedFace : CofibrantParameterFace Cofibrations.original K' := pullFace face change

private abbrev newGuard :=
  guardShape (reindexedInput parameter change) (reindexedParameter parameter change) (reindexedFace change face)

private abbrev oldGuard := guardShape input parameter face

private theorem parameter_agrees (X : SignatureNativeDependentSorts.Model B) :
    ((inputProjection parameter change).map X).thenMap (parameter.map X) =
      ((reindexedParameter parameter change).map X).thenMap change :=
  (square (external change) parameter X).symm

/-- The pulled guard projects to the original specified face and preserves
    the entire corresponding path. -/
def guardProjection : Morphism (newGuard parameter change face) (oldGuard parameter face) where
  map X :=
    { apply point := ⟨((inputProjection parameter change).map X).apply point.val,
        by
          change face.Holds ((parameter.map X).apply (((inputProjection parameter change).map X).apply point.val))
          have agrees := congrArg (fun move => move.apply point.val) (parameter_agrees parameter change X)
          exact (congrArg face.Holds agrees).mpr point.property⟩
      natural point sub := Subtype.ext (((inputProjection parameter change).map X).natural point.val sub) }
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move => move.apply point.val) ((inputProjection parameter change).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move => move.apply point.val) ((inputProjection parameter change).preserves f))

theorem guardProjection_inclusion (X : SignatureNativeDependentSorts.Model B) :
    ((guardProjection parameter change face).map X).thenMap ((guardInclusion input parameter face).map X) =
      ((guardInclusion (reindexedInput parameter change) (reindexedParameter parameter change)
        (reindexedFace change face)).map X).thenMap ((inputProjection parameter change).map X) :=
  Map.equal_of_apply_eq fun _ => rfl

variable (result : Morphism input (indices B))
  (boundary : Morphism (oldGuard parameter face) (totals B))

def reindexedResult : Morphism (reindexedInput parameter change) (indices B) :=
  (inputProjection parameter change).thenMap result

def reindexedBoundary : Morphism (newGuard parameter change face) (totals B) :=
  (guardProjection parameter change face).thenMap boundary

variable (over : ∀ X, (boundary.map X).thenMap X.projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (result.map X))

include over in
theorem reindexed_over (X : SignatureNativeDependentSorts.Model B) :
    ((reindexedBoundary parameter change face boundary).map X).thenMap X.projection.value =
      (inclusion ((arity (reindexedInput parameter change) (reindexedParameter parameter change)
        (reindexedFace change face)).face X)).thenMap ((reindexedResult parameter change result).map X) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun move => move.apply (((guardProjection parameter change face).map X).apply point)) (over X)

/-- The reindexed rule reads the original result and original boundary on
    the projected arity, with the reindexed external guard. -/
def reindexedRule : SignatureNativeGuardedCellModels.Rule
    (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  compile (reindexedInput parameter change) (reindexedParameter parameter change) (reindexedFace change face)
    (reindexedResult parameter change result) (reindexedBoundary parameter change face boundary)
    (reindexed_over parameter change face result boundary over)

def pathEvaluation {X Y : SignatureNativeDependentSorts.Model B} (f : SignatureNativeDependentSorts.Arrow X Y) :
    SignatureNativeGuardedMappingPaths.PathEvaluation (reindexedRule parameter change face result boundary over) f :=
  SignatureNativeGuardedRuleCompilation.pathEvaluation _ _ _ f _ _
    (reindexed_over parameter change face result boundary over)

private abbrev oldRule := compile input parameter face result boundary over

/-- Reindex an actual guarded value and preserve its index and exact
    prescribed boundary at the new external parameter. -/
def reindexModel (chosen : SignatureNativeGuardedCellModels.Model (oldRule parameter face result boundary over)) :
    SignatureNativeGuardedCellModels.Model (reindexedRule parameter change face result boundary over) where
  old := chosen.old
  value := ((inputProjection parameter change).map chosen.old).thenMap chosen.value
  over := congrArg ((inputProjection parameter change).map chosen.old).thenMap chosen.over
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (fun move => move.apply (((guardProjection parameter change face).map chosen.old).apply point))
      chosen.onBoundary

/-- The original prefix arrow and its strict constructor square survive
    external reindexing. -/
def reindexArrow
    {first next : SignatureNativeGuardedCellModels.Model (oldRule parameter face result boundary over)}
    (arrow : SignatureNativeGuardedCellModels.Arrow first next) :
    SignatureNativeGuardedCellModels.Arrow
      (reindexModel parameter change face result boundary over first)
      (reindexModel parameter change face result boundary over next) where
  old := arrow.old
  preserves :=
    (congrArg ((inputProjection parameter change).map first.old).thenMap arrow.preserves).trans
      (congrArg (fun move => move.thenMap next.value) ((inputProjection parameter change).natural arrow.old))

end Guarded


section VaryingTable

open BoundSides (CubeSub)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeVaryingTableRule (externalParameter operandAt operand_index)
open SignatureNativeArityMotionTablesBaseChange (slots slotBase oldSlot)
open SignatureNativeGuardedCellFilling (faceContext pullInclusion)

variable {B K Q K' : Context.{u}} (q : Map Q K) (change : Map K' K)

abbrev tableInput (B : Context.{u}) : Shape B :=
  reindexedInput (externalParameter (B := B) q) change

abbrev tableParameter : Morphism (tableInput q change B) (constant B K') :=
  reindexedParameter (externalParameter (B := B) q) change

abbrev tableResult : Morphism (tableInput q change B) (indices B) :=
  reindexedResult (externalParameter (B := B) q) change (SignatureNativeVaryingTableRule.result q)

private abbrev originalTable :=
  inputProjection (externalParameter (B := B) q) change

private theorem original_named {X : Model B} {d e : Nat} (point : ((tableInput q change B).space X).At d)
    (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict ((tableParameter q change).map X |>.apply point) probe) :
    q.apply ((oldSlot q change).apply slot) =
      K.restrict (((externalParameter q).map X).apply (((originalTable q change).map X).apply point)) probe :=
  let parameterAt := ((tableParameter q change).map X).apply point
  let pairs := congrArg (fun move => move.apply point) (parameter_agrees (externalParameter q) change X)
  slot.property.trans ((congrArg change.apply named).trans ((change.natural parameterAt probe).symm.trans
    (congrArg (fun value => K.restrict value probe) pairs.symm)))

/-- Read the actual native operand at any generalized slot over the new
    parameter, via its original table and unchanged generalized probe. -/
def tableOperand {X : Model B} {d e : Nat} (point : ((tableInput q change B).space X).At d)
    (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict ((tableParameter q change).map X |>.apply point) probe) :
    X.total.family.total.At e :=
  operandAt q (((originalTable q change).map X).apply point) probe ((oldSlot q change).apply slot)
    (original_named q change point probe slot named)

theorem tableOperand_index {X : Model B} {d e : Nat} (point : ((tableInput q change B).space X).At d)
    (probe : CubeSub d e) (slot : (slots q change).At e)
    (named : (slotBase q change).apply slot = K'.restrict ((tableParameter q change).map X |>.apply point) probe) :
    X.projection.value.apply (tableOperand q change point probe slot named) =
      X.index.family.total.restrict (((tableResult q change).map X).apply point) probe :=
  operand_index q (((originalTable q change).map X).apply point) probe ((oldSlot q change).apply slot)
    (original_named q change point probe slot named)

variable (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selects : select.thenMap q = inclusion face)

/-- The pulled guard retains the corresponding chosen slot in the actual
    pullback of the external shape. -/
def reindexSelector : Map (faceContext (reindexedFace change face)) (slots q change) where
  apply point := ⟨(point.val, select.apply ((pullInclusion face change).apply point)),
    congrArg (fun move => move.apply ((pullInclusion face change).apply point)) selects⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    ((select.natural _ sub).trans (congrArg select.apply ((pullInclusion face change).natural point sub))))

def tableRule : SignatureNativeGuardedCellModels.Rule (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  reindexedRule (externalParameter q) change face (SignatureNativeVaryingTableRule.result q)
    (SignatureNativeVaryingTableRule.boundary q face select selects)
    (SignatureNativeVaryingTableRule.boundary_over q face select selects)

def tablePathEvaluation {X Y : Model B} (f : Arrow X Y) :
    SignatureNativeGuardedMappingPaths.PathEvaluation (tableRule q change face select selects) f :=
  pathEvaluation (externalParameter q) change face (SignatureNativeVaryingTableRule.result q)
    (SignatureNativeVaryingTableRule.boundary q face select selects)
    (SignatureNativeVaryingTableRule.boundary_over q face select selects) f

private theorem operand_slot_congruent {X : Model B} {d e : Nat}
    (point : ((SignatureNativeVaryingTableRule.input q B).space X).At d) (probe : CubeSub d e)
    {first next : Q.At e} (same : first = next)
    (before : q.apply first = K.restrict (((externalParameter q).map X).apply point) probe)
    (after : q.apply next = K.restrict (((externalParameter q).map X).apply point) probe) :
    operandAt q point probe first before = operandAt q point probe next after := by
  subst next
  rfl

/-- The new boundary reads the actual chosen operand at the pulled slot. -/
theorem tableBoundary_reads {X : Model B} {d : Nat}
    (point : (faceContext ((tableRule q change face select selects).arity.face X)).At d) :
    ((tableRule q change face select selects).boundary X).apply point =
      tableOperand q change point.val CubeSub.identity
        ((reindexSelector q change face select selects).apply
          ⟨((tableParameter q change).map X).apply point.val, point.property⟩)
        (K'.identity (((tableParameter q change).map X).apply point.val)).symm := by
  let prior := ((guardProjection (externalParameter q) change face).map X).apply point
  let next : (faceContext (reindexedFace change face)).At d :=
    ⟨((tableParameter q change).map X).apply point.val, point.property⟩
  have parameters : (⟨((externalParameter q).map X).apply prior.val, prior.property⟩ :
      (faceContext face).At d) = (pullInclusion face change).apply next :=
    Subtype.ext (congrArg (fun move => move.apply point.val) (parameter_agrees (externalParameter q) change X))
  exact operand_slot_congruent q prior.val CubeSub.identity (congrArg select.apply parameters) _ _

end VaryingTable

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTableRuleBaseChange
