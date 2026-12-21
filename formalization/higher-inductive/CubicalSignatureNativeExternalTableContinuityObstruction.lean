import CubicalPrincipalMatchingSupport
import CubicalSignatureNativeArityMotionTables

namespace NatCubical.Glue.Sections.SignatureNativeExternalTableContinuityObstruction

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory DirectedStages Diagram DiagramChain)
open SignatureNativeArityMotionTables (Tables mapTables)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

private def diagramSort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

private def constant (A : Type) : Presheaf where
  At _ := A
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def asDiagram (A : Presheaf) : Diagram diagramSort where
  carrier _ := A
  arrow _ := Map.identityMap A
  identity _ := rfl
  compose _ _ _ := rfl

abbrev parameters := constant Unit
abbrev slots := constant Nat
abbrev output (bound : Nat) := constant ({k : Nat // k ≤ bound} × Nat)
abbrev limitOutput := constant (Nat × Nat)

def slotParameters : Map slots parameters := ⟨fun _ => (), fun _ _ => rfl⟩
def slotAt (bound : Nat) : Map (output bound) slots := ⟨Prod.snd, fun _ _ => rfl⟩
def slotAtLimit : Map limitOutput slots := ⟨Prod.snd, fun _ _ => rfl⟩

def transition {a b : Nat} (step : a ≤ b) : Map (output a) (output b) :=
  ⟨fun point => (⟨point.1.val, Nat.le_trans point.1.property step⟩, point.2), fun _ _ => rfl⟩

theorem transition_injective {a b : Nat} (step : a ≤ b) {d : Nat}
    {first next : (output a).At d} (same : (transition step).apply first = (transition step).apply next) :
    first = next :=
  Prod.ext (Subtype.ext (congrArg (fun entry : (output b).At d => entry.1.val) same))
    (congrArg (fun entry : (output b).At d => entry.2) same)

def leg (bound : Nat) : Map (output bound) limitOutput := ⟨fun point => (point.1.val, point.2), fun _ _ => rfl⟩

def outputChain : DiagramChain DirectedStages.natural diagramSort where
  stage n := asDiagram (output n)
  advance step := ⟨fun _ => transition step, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def outputCocone : outputChain.Cocone (asDiagram limitOutput) where
  maps n := ⟨fun _ => leg n, fun _ _ => rfl⟩
  compatible _ _ := rfl

private abbrev outputComparison := outputCocone.factor.component ()

private theorem underlyingInjective {d : Nat} {first next : (outputChain.colimitCarrier ()).At d}
    (same : outputComparison.apply first = outputComparison.apply next) : first = next := by
  obtain ⟨a, first, rfl⟩ := outputChain.represented first
  obtain ⟨b, next, rfl⟩ := outputChain.represented next
  apply (outputChain.include_equal_iff first next).mpr
  have coincide : (first.1.val, first.2) = (next.1.val, next.2) := same
  refine ⟨Nat.max a b, Nat.le_max_left _ _, Nat.le_max_right _ _, ?_⟩
  have values : first.1.val = next.1.val := congrArg (fun pair : Nat × Nat => pair.1) coincide
  have sameSlot : first.2 = next.2 := congrArg (fun pair : Nat × Nat => pair.2) coincide
  exact Prod.ext (Subtype.ext values) sameSlot

private def outputLift : Map limitOutput (outputChain.colimitCarrier ()) where
  apply point := ((outputChain.inclusion point.1).component ()).apply (⟨point.1, Nat.le_refl _⟩, point.2)
  natural _ _ := rfl

/-- The unreduced carrier really is the presheaf colimit of the ascending
    finite bounds in the value coordinate, with all slots already available. -/
def underlyingIso : Iso (outputChain.colimitCarrier ()) limitOutput where
  forward := outputComparison
  backward := outputLift
  backward_forward point := underlyingInjective (show outputComparison.apply (outputLift.apply (outputComparison.apply point)) =
    outputComparison.apply point from rfl)
  forward_backward _ := rfl

private abbrev stageTables (bound : Nat) := Tables slotParameters (slotAt bound)
private abbrev limitTables := Tables slotParameters slotAtLimit

def tableChain : DiagramChain DirectedStages.natural diagramSort where
  stage n := asDiagram (stageTables n)
  advance step := ⟨fun _ => mapTables slotParameters (transition step) rfl, fun _ _ => rfl⟩
  identity _ := Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun _ _ _ => rfl))
  compose _ _ _ := Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun _ _ _ => rfl))

private def tableCocone : tableChain.Cocone (asDiagram limitTables) where
  maps n := ⟨fun _ => mapTables slotParameters (leg n) rfl, fun _ _ => rfl⟩
  compatible _ _ := Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun _ _ _ => rfl))

abbrev tableComparison := tableCocone.factor.component ()

/-- The unbounded diagonal table names the entire original slot at every
    generalized argument. Its values cannot have a uniform finite bound. -/
def diagonal : limitTables.At 0 :=
  ⟨(), { apply := fun _ slot _ => (slot, slot)
         atArgument := fun _ _ _ => rfl
         natural := fun _ _ _ _ _ => rfl
         congruent := fun _ _ _ _ => rfl }⟩

theorem diagonal_not_at_stage (bound : Nat) (table : (stageTables bound).At 0) :
    (mapTables slotParameters (a := slotAt bound) (b := slotAtLimit) (leg bound) rfl).apply table ≠ diagonal := by
  intro same
  let next := bound + 1
  let probe : CubeSub 0 0 := CubeSub.identity
  have slotAt := Unit.ext (slotParameters.apply (d := 0) next) table.1
  let candidate := table.2.apply probe next slotAt
  have data := congrArg (fun (name : limitTables.At 0) =>
    (name.2.apply probe next (Unit.ext (slotParameters.apply (d := 0) next) name.1)).1) same
  change candidate.1.val = next at data
  have impossible : next ≤ bound := data ▸ candidate.1.property
  exact Nat.not_succ_le_self bound impossible

/-- Fixed-slot dependent tabulation can fail to preserve even an
    ascending omega colimit with injective carrier maps. -/
theorem tableComparison_not_surjective : ¬ ∃ source, tableComparison.apply source = diagonal := by
  rintro ⟨source, found⟩
  obtain ⟨bound, table, rfl⟩ := tableChain.represented source
  exact diagonal_not_at_stage bound table found

end
end NatCubical.Glue.Sections.SignatureNativeExternalTableContinuityObstruction
