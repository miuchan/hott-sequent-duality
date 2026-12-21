import CubicalSignatureNativeIndexedBlockTape
import CubicalSignatureNativeCompiledProfileTables

namespace NatCubical.Glue.Sections.SignatureNativeIndexedBlockCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Signature)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativeIndexedGuardedOperations (FamilyAlgebra completion)
open SignatureNativeIndexedAlgebraExtension (labels base)
open SignatureNativeSuccessiveIndexedExtensions (Installation)
open SignatureNativeIndexedBlockTape (Tape)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching (DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {A : Context.{u}}

/-- Both domains of a constructor preserve directed colimits in its slice. -/
structure Continuous (rule : Signature A) : Prop where
  input : ∀ {J : DirectedStages.{u}} (system : Diagram A J), (system.cocone.map rule.input).Pointwise
  guard : ∀ {J : DirectedStages.{u}} (system : Diagram A J), (system.cocone.map rule.guard).Pointwise

open SignatureNativeCompiledProfileTables in
/-- Finite slot sets suffice separately at each profile of each rule. -/
theorem finiteProfiles {P : Type u} {C : Context.{u}} (J : P → Type u)
    (face : CofibrantParameterFace Cofibrations.original (Profiles P C))
    (select : Map (faceContext face) (Slots J C)) (selects : select.thenMap (q J) = inclusion face)
    (finite : FiniteProfiles J) : Continuous (theory J face select selects) where
  input system := input_continuous J face select selects system (finite_bounds J finite)
  guard system := guard_continuous J face select selects system (finite_bounds J finite)

variable {I M : Type (u+1)} {earlier : I → Signature A} {added : M → Signature A}
  (initial : FamilyAlgebra earlier) (order : OrdinalShape.{u}) (seed : order.Index)
  (least : ∀ cut, order.atOrBefore seed cut) (eventually : ∀ cut, ∃ next, order.before cut next)

/-- Directed continuity checks the two domain comparisons on the actual
    mixed history, even at cuts where other labels have added new cells. -/
def install (continuous : ∀ i, Continuous (labels earlier added i)) : Installation earlier added initial where
  order := order
  seed := seed
  least := least
  complete := completion (labels earlier added) (base earlier added initial) seed eventually
    (fun i => (continuous i).input _) (fun i => (continuous i).guard _)

variable {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
  (tape : Tape initial result)

/-- Derive the combined ordinal installation from the original rules
    on the tape and their continuity, using the tape's own label chart. -/
def combined (continuous : ∀ i, Continuous (current i)) : Installation earlier tape.addedRules initial :=
  install initial order seed least eventually fun i =>
    (tape.grouping.back.rule i).symm ▸ continuous (tape.grouping.back.label i)

end
end NatCubical.Glue.Sections.SignatureNativeIndexedBlockCompletion
