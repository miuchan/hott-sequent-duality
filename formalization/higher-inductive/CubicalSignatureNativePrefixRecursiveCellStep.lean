import CubicalSignatureNativePrefixCellFreeComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellStep

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (Identify pushout seed cell glue descend descend_seed descend_cell)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

universe u

noncomputable section

variable {I G H A : Context.{u}}
  (newFace : Map G A) (oldInputs : Map H A)
  (onFace : Map I G) (onOld : Map I H)
  (sameOverlap : onFace.thenMap newFace = onOld.thenMap oldInputs)

/-- The attaching domain contains the whole current guard and exactly
    the earlier input domain, identified along their actual overlap. -/
abbrev Domain := pushout onOld onFace

abbrev includeFace := seed onOld onFace
abbrev includeOld := cell onOld onFace

def inclusion : Map (Domain onFace onOld) A := descend onOld onFace newFace oldInputs sameOverlap

theorem inclusion_face : (includeFace onFace onOld).thenMap
    (inclusion newFace oldInputs onFace onOld sameOverlap) = newFace := rfl

theorem inclusion_old : (includeOld onFace onOld).thenMap
    (inclusion newFace oldInputs onFace onOld sameOverlap) = oldInputs := rfl

/-- The two inclusions need only have the specified complete
    intersection at generalized probes. This condition is given by
    the literal pullback of the two arity inclusions. -/
def ExactOverlap : Prop := ∀ {d} (g : G.At d) (a : H.At d),
  newFace.apply g = oldInputs.apply a → ∃ p : I.At d, onFace.apply p = g ∧ onOld.apply p = a

theorem exact_of_pullback (chosen : TotalPullback newFace oldInputs onFace onOld) :
    ExactOverlap newFace oldInputs onFace onOld := by
  intro d g a same
  let matched : (oldInputs.pullback newFace).At d := ⟨(g, a), same.symm⟩
  exact ⟨chosen.unpack.apply matched, congrArg (fun map => map.apply matched) chosen.unpack_left,
    congrArg (fun map => map.apply matched) chosen.unpack_right⟩

variable (guardMono : Mono newFace) (oldMono : Mono oldInputs)
  (complete : ExactOverlap newFace oldInputs onFace onOld)

include guardMono oldMono complete in
theorem inclusion_mono : Mono (inclusion newFace oldInputs onFace onOld sameOverlap) := by
  intro d first next equation
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next =>
      cases first with
      | inl here =>
        cases next with
        | inl there =>
          exact congrArg (includeFace onFace onOld).apply (guardMono d equation)
        | inr there =>
          obtain ⟨point, rfl, rfl⟩ := complete here there equation
          exact Quot.sound (Identify.guard point)
      | inr here =>
        cases next with
        | inl there =>
          obtain ⟨point, rfl, rfl⟩ := complete there here equation.symm
          exact (Quot.sound (Identify.guard point)).symm
        | inr there =>
          exact congrArg (includeOld onFace onOld).apply (oldMono d equation)

section Extend

variable {S R : Context.{u}} (boundary : Map G S) (previous : Map H S)
  (agrees : onFace.thenMap boundary = onOld.thenMap previous)

/-- Extend the prescribed boundary by the already defined operation
    on retained inputs before adjoining any new values. -/
def assigned : Map (Domain onFace onOld) S := descend onOld onFace boundary previous agrees

abbrev extended := pushout (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees)

abbrev original := seed (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees)
abbrev operation := cell (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees)

theorem operation_boundary :
    newFace.thenMap (operation newFace oldInputs onFace onOld sameOverlap boundary previous agrees) =
      boundary.thenMap (original newFace oldInputs onFace onOld sameOverlap boundary previous agrees) :=
  (congrArg (includeFace onFace onOld).thenMap
    (glue (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees))).symm

theorem operation_previous :
    oldInputs.thenMap (operation newFace oldInputs onFace onOld sameOverlap boundary previous agrees) =
      previous.thenMap (original newFace oldInputs onFace onOld sameOverlap boundary previous agrees) :=
  (congrArg (includeOld onFace onOld).thenMap
    (glue (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees))).symm

include guardMono oldMono complete in
theorem original_mono : Mono (original newFace oldInputs onFace onOld sameOverlap boundary previous agrees) :=
  SignatureNativePrefixCellAttachment.seed_mono (inclusion newFace oldInputs onFace onOld sameOverlap)
    (assigned onFace onOld boundary previous agrees)
    (inclusion_mono newFace oldInputs onFace onOld sameOverlap guardMono oldMono complete)

variable (seedMap : Map S R) (targetOperation : Map A R)
  (targetFace : boundary.thenMap seedMap = newFace.thenMap targetOperation)
  (targetOld : previous.thenMap seedMap = oldInputs.thenMap targetOperation)

include targetFace targetOld in
private theorem compatible :
    (assigned onFace onOld boundary previous agrees).thenMap seedMap =
      (inclusion newFace oldInputs onFace onOld sameOverlap).thenMap targetOperation :=
  SignatureNativePrefixCellAttachment.ext onOld onFace targetFace targetOld

/-- Each actual step in the raw recursive construction has the exact
    universal extension property at the original guard and retained
    inputs. Its seed inclusion preserves the previously defined values. -/
def extend : Map (extended newFace oldInputs onFace onOld sameOverlap boundary previous agrees) R :=
  descend (inclusion newFace oldInputs onFace onOld sameOverlap) (assigned onFace onOld boundary previous agrees)
    seedMap targetOperation (compatible newFace oldInputs onFace onOld sameOverlap boundary previous agrees
      seedMap targetOperation targetFace targetOld)

theorem extend_seed :
    (original newFace oldInputs onFace onOld sameOverlap boundary previous agrees).thenMap
      (extend newFace oldInputs onFace onOld sameOverlap boundary previous agrees seedMap targetOperation targetFace targetOld) =
      seedMap := rfl

theorem extend_operation :
    (operation newFace oldInputs onFace onOld sameOverlap boundary previous agrees).thenMap
      (extend newFace oldInputs onFace onOld sameOverlap boundary previous agrees seedMap targetOperation targetFace targetOld) =
      targetOperation := rfl

theorem extend_unique
    (candidate : Map (extended newFace oldInputs onFace onOld sameOverlap boundary previous agrees) R)
    (seedEq : (original newFace oldInputs onFace onOld sameOverlap boundary previous agrees).thenMap candidate = seedMap)
    (operationEq : (operation newFace oldInputs onFace onOld sameOverlap boundary previous agrees).thenMap candidate = targetOperation) :
    candidate = extend newFace oldInputs onFace onOld sameOverlap boundary previous agrees seedMap targetOperation targetFace targetOld :=
  SignatureNativePrefixCellAttachment.ext (inclusion newFace oldInputs onFace onOld sameOverlap)
    (assigned onFace onOld boundary previous agrees) seedEq operationEq

end Extend
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellStep
