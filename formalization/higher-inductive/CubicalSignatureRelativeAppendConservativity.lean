import CubicalSignatureRelativeAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append.Additions

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {old extra : Signature J} (new : Append.Additions extra old) (written : Presentation old)
  {X : Diagram.{m,m,m} J} (before : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (old.profile C) X)

/-- A full expansion on the very same carrier is a sufficient witness
    for preservation of old carrier equalities. It preserves the actual
    original rows over the identity diagram map. -/
structure SameCarrierExpansion where
  model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((combined extra old).profile C) X
  full : FullTarget model ((new.domainsOf written).templates C)
  laws : (new.presentation written).RowsCompute model
  originalRows : DemandInterpretation.Map before (reduct extra model) (DefinitionalInterpretation.identityDiagram X)

namespace SameCarrierExpansion

variable {new written before} (witness : SameCarrierExpansion new written before)
  (typed : ConsequentLaws.Typed (C := C) (new.presentation written))

include typed in
/-- Relative initiality supplies a strict retraction with an actual
    row interpretation into the expansion. -/
theorem retraction :
    ∃ back : DiagramMap (Free new written before) X,
      Nonempty (DemandInterpretation.Map (records new written before) witness.model back) ∧
      composeMap (unit new written before) back = DefinitionalInterpretation.identityDiagram X := by
  obtain ⟨back, rows, agrees, _⟩ := initial_over_old_rows new written before typed witness.model witness.full witness.laws
    (DefinitionalInterpretation.identityDiagram X) witness.originalRows
  exact ⟨back, rows, agrees⟩

include witness typed in
/-- Any equality of included old carrier points already holds at the
    original sort and cube. -/
theorem unit_component_injective (sort : J.Obj) (cube : Nat)
    {first next : (X.carrier sort).At cube}
    (same : ((unit new written before).component sort).apply first =
      ((unit new written before).component sort).apply next) :
    first = next := by
  obtain ⟨back, _, retracted⟩ := witness.retraction typed
  have pointwise (point : (X.carrier sort).At cube) :
      (back.component sort).apply (((unit new written before).component sort).apply point) = point :=
    congrArg (fun map : DiagramMap X X => (map.component sort).apply point) retracted
  exact (pointwise first).symm.trans
    ((congrArg (back.component sort).apply same).trans (pointwise next))

end SameCarrierExpansion

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Append.Additions
