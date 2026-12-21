import CubicalSignatureConsequentPullbacks
import CubicalSignatureSymmetricGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentPullbackExample

open LedgerIteration ConstructorCharts
open Signature

universe m

private def one (J : SortCategory.{m,m}) : Diagram.{m,m,m} J where
  carrier _ := {
    At _ := PUnit
    restrict _ _ := PUnit.unit
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := @fun _ _ _ _ _ _ => rfl }
  arrow _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

section Product

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X Y : Diagram.{m,m,m} J}

private def oneRecords (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) (one J) where
  Row _ := PUnit
  input _ _ := PUnit.unit
  output _ := PUnit.unit

private theorem one_functional (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) :
    TargetEvaluation.Functional (oneRecords sig C) := by
  intro op first second same
  rfl

private def toOne (X : Diagram.{m,m,m} J) : DiagramMap X (one J) where
  component _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  commutes _ _ := rfl

private def rowsToOne (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X) :
    DemandInterpretation.Map records (oneRecords sig C) (toOne X) where
  row _ := PUnit.unit
  input _ _ := rfl
  output _ := rfl

variable (x : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X)
  (y : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)

/-- The product interpretation of two independent source models. -/
def productRecords : DemandInterpretation (sig.profile C) (DiagramPullback.diagram (toOne X) (toOne Y)) :=
  DemandInterpretation.Pullback.records (rowsToOne x) (rowsToOne y) (one_functional _ _)

def productRow {op} (first : x.Row op) (second : y.Row op) : (productRecords x y).Row op :=
  ⟨first, second, fun _ => rfl⟩

theorem product_full {templates} (first : FullTarget x templates) (second : FullTarget y templates) :
    FullTarget (productRecords x y) templates :=
  DemandInterpretation.Pullback.full (rowsToOne x) (rowsToOne y) (one_functional _ _) first second

end Product

/- This is the same accepted source identity whose original code
   exchanges the arguments and requires the generated reversed guard. -/
private def swapped :
    (sig : Signature UnboundedProfile.sorts) ×
      (written : Presentation sig) × PLift (ConsequentLaws.Typed (C := UnboundedProfile.chain) written) :=
  ⟨_, _, ⟨SymmetricGuards.Examples.consequent_typed⟩⟩

/-- Two independently seeded copies of the accepted raw source admit
    a product model, and both endpoints compute using paired actual
    constructor rows. Neither canonical coordinate is specialized. -/
theorem swapped_product_computes (first second : Diagram UnboundedProfile.sorts) (side : Bool) :
    let written := swapped.2.1
    let x := written.model UnboundedProfile.chain first
    let y := written.model UnboundedProfile.chain second
    let records := productRecords x y
    let law := Presentation.Law.endpoint (written := written) (show PUnit from PUnit.unit) side
    let eq := written.equation law
    ∀ (a : x.Row eq.op) (b : y.Row eq.op),
      DemandTerm.Eval records (fun slot => records.input (productRow x y a b) slot) (eq.result.lower UnboundedProfile.chain)
        ((eq.lower UnboundedProfile.chain).observe (records.output (productRow x y a b))) := by
  dsimp only
  intro a b
  let written := swapped.2.1
  let x := written.model UnboundedProfile.chain first
  let y := written.model UnboundedProfile.chain second
  exact ConsequentLaws.pullback_computes written (rowsToOne x) (rowsToOne y) (one_functional _ _)
    (ConsequentLaws.canonical_computes written first swapped.2.2.down)
    (ConsequentLaws.canonical_computes written second swapped.2.2.down)
    (Presentation.Law.endpoint PUnit.unit side) (productRow x y a b)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentPullbackExample
