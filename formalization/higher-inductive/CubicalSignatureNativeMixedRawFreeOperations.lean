import CubicalSignatureNativeIndexedGuardedOperations
import CubicalSignatureNativePrefixBinaryRawTableFree
import CubicalSignatureNativePrefixTransfiniteVerticalFree

namespace NatCubical.Glue.Sections.SignatureNativeMixedRawFreeOperations

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixRecursiveCellTower (Stage Signature)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixTestArities (Tests)
open SignatureNativeIndexedGuardedOperations (joinedFunctor WeakCoproducts keeps_trivial keeps_continuity)
open PrincipalMatching (DirectedStages OrdinalShape)

universe u

noncomputable section

variable {I : Type (u+1)} {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  (chooseBinary : I → Bool)

/-- A mixed family of genuinely different recursive operations. The
    labels can be arbitrarily many, and each retains its original guard. -/
def operations (label : I) : Signature onePoint.{u+1} :=
  if chooseBinary label then SignatureNativePrefixBinaryRawTable.theory face else
    SignatureNativePrefixVerticalPathTower.signature onePoint

abbrev signature := SignatureNativeIndexedGuardedOperations.signature (operations face chooseBinary)

theorem trivial {test : Tests.{u}} (coproducts : WeakCoproducts test.weak)
    (pathLaws : SignatureNativeVerticalPathTests.Laws test) (tableLaws : SignatureNativePrefixBinaryRawTable.Cartesian test) :
    SignatureNativePrefixRecursiveCellAcyclic.Preserves (signature face chooseBinary) test.weak := by
  apply keeps_trivial _ coproducts
  intro label
  unfold operations
  cases chooseBinary label
  · exact ⟨fun change _ weak => SignatureNativePrefixRawVerticalOperators.withClocks_test pathLaws change
      SignatureNativePathInputRule.Clock weak,
      fun change _ weak => SignatureNativePrefixRawVerticalOperators.withClocks_test pathLaws change
        SignatureNativePrefixVerticalPathTower.ClockBoundary weak⟩
  · exact SignatureNativePrefixBinaryRawTable.preserves face tableLaws

variable {J : DirectedStages.{u}} (system : Diagram onePoint.{u+1} J)

theorem input_continuous : (system.cocone.map (signature face chooseBinary).input).Pointwise := by
  apply keeps_continuity
  intro i
  unfold operations
  cases chooseBinary i
  · exact SignatureNativePrefixRecursiveCellTower.Ordinal.clock_pointwise system SignatureNativePathInputRule.Clock
  · exact SignatureNativePrefixBinaryRawTable.input_continuous face system

theorem guard_continuous : (system.cocone.map (signature face chooseBinary).guard).Pointwise := by
  apply keeps_continuity
  intro i
  unfold operations
  cases chooseBinary i
  · exact SignatureNativePrefixRecursiveCellTower.Ordinal.clock_pointwise system SignatureNativePrefixVerticalPathTower.ClockBoundary
  · exact SignatureNativePrefixBinaryRawTable.guard_continuous face system

/-- The actual mixed operation tower has a final strict free completion
    on any supplied ordinal-shaped order with no last stage. -/
def complete {O : OrdinalShape.{u}} (base : Stage (signature face chooseBinary)) (seed : O.Index)
    (noLast : ∀ a, ∃ b, O.before a b) : (FromStage.history (O := O) _ base seed).Complete :=
  let past := FromStage.history (O := O) (signature face chooseBinary) base seed
  FromStage.completion (signature face chooseBinary) base seed noLast
    (input_continuous face chooseBinary past.before) (guard_continuous face chooseBinary past.before)

end
end NatCubical.Glue.Sections.SignatureNativeMixedRawFreeOperations
