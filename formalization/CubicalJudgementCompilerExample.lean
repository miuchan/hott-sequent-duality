import CubicalJudgementCompiler
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.JudgementCompiler.Example

open BoundSides (CubeSub)
open PresheafNat (terminal fibrantNat)

private abbrev arguments := fibrantNat.family.total

private def codomain : Fibrant.{0,0} arguments :=
  (fibrantNat.reindex (Map.identityMap terminal)).reindex fibrantNat.family.projection

private def codomainFormation : FormationCompiler.Derivation arguments codomain :=
  .pull (.pull (.given fibrantNat) (Map.identityMap terminal)) fibrantNat.family.projection

private def body : Map arguments codomain.family.total :=
  ⟨fun arg => ⟨arg, Nat.succ arg.2⟩, fun _ _ => rfl⟩

private def functionValue : (fibrantNat.pi codomain).family.total.At 1 :=
  (DependentProduct.abstract (a := fibrantNat.family.projection) (b := codomain.family.projection)
    body (fun _ => rfl)).apply ()

private def leftExtent : Extent 1 := Extent.newest 0 false
private def rightExtent : Extent 1 := Extent.newest 0 true
private def line : arguments.At 2 := ⟨(), (3 : Nat)⟩
private def left : Wall arguments leftExtent := wallLine arguments leftExtent line
private def right : Wall arguments rightExtent := wallLine arguments rightExtent line
private def testLeft {e : Nat} (sub : CubeSub 1 e) : Decidable (leftExtent.holds sub) :=
  Extent.newestDecidable false sub

private theorem agree : Overlap left right :=
  fun sub l r => (Extent.newest_disjoint sub l r).elim

private def input : Box fibrantNat.family.projection 1 where
  parameter := ()
  extent := leftExtent.union rightExtent
  cap := ⟨(), (3 : Nat)⟩
  side := wallUnion left right testLeft agree
  capAt := rfl
  sideAt _ _ := Unit.ext _ _
  lower sub active := by
    letI {e : Nat} (next : CubeSub 1 e) := testLeft next
    rcases active with onLeft | onRight
    · have written := Wall.union_left left right agree sub onLeft
      exact congrArg (fun line => arguments.restrict line (CubeSub.close false)) written
    · have written := Wall.union_right left right agree sub onRight
      exact congrArg (fun line => arguments.restrict line (CubeSub.close false)) written

private theorem allowed : Cofibrations.original.allows input.extent :=
  Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)

private def argTerm : Value arguments (fibrantNat.kan.compose input allowed) :=
  .comp (box := input) (.given input.cap)
    (.union (.line (.given line) leftExtent) (.line (.given line) rightExtent) testLeft agree)
    fibrantNat.kan allowed

private def selected : codomain.family.total.At 1 :=
  DependentProduct.evaluate functionValue (fibrantNat.kan.compose input allowed) rfl

private def selectedTerm : Value codomain.family.total selected :=
  .app (.given functionValue) argTerm rfl

private def graph : ReadyCuts.Rooted (JudgementResult (fibrantNat.kan.compose input allowed) selected) :=
  compileJudgement codomainFormation selectedTerm
    (DependentProduct.evaluate_at functionValue (fibrantNat.kan.compose input allowed) rfl)

private def readCompleted (completed : JudgementResult (fibrantNat.kan.compose input allowed) selected) : Nat :=
  (cast (congrArg (fun family : Fibrant.{0,0} arguments => family.family.total.At 1) completed.atType)
    completed.member).2

def readNumeral : Nat := readCompleted graph.canonical

#guard codomainFormation.prepare.size == 2
#guard readNumeral == 4

theorem terminal_numeral {state : ReadyCuts.State graph.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) state) (terminal : ReadyCuts.Terminal state) :
    ((state.values graph.root).map (cast graph.resultType)).map readCompleted = some 4 :=
  congrArg (Option.map readCompleted) (judgement_terminal codomainFormation selectedTerm _ reached terminal)

end NatCubical.Glue.Sections.JudgementCompiler.Example
