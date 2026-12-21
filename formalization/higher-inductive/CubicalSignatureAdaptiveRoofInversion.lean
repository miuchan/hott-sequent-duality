import CubicalSignatureAdaptiveRoofComposition

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)
  {cof : Cofibrations} {X Y : Diagram.{m,m,m} J}
  {source : Rows (C := C) header.signature X} {target : Rows (C := C) header.signature Y}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Whole(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof a b
set_option hygiene false in
local notation "Classes(" a "," b ")" => WholeClasses (sortEq := sortEq) covers cof a b

variable {f : DiagramMap X Y} (rowMap : DemandInterpretation.Map source target f)
  (full : Full Written source)

private def rowIdentity : DemandInterpretation.Map source source (CoverModels.identity X) :=
  ⟨id, fun _ _ => rfl, fun _ => rfl⟩

/-- The graph of a strict map has identity as its certified left leg. -/
def graphRoof : Whole(source,target) :=
  ⟨⟨X, CoverModels.identity X, f, LeftLeg.identity X cof⟩, ⟨source, full, rowIdentity, rowMap⟩⟩

/-- The reversed graph is a roof when the given strict map has the
    required relative cube lifts. -/
def reversedGraphRoof (lifts : LeftLeg cof f) : Whole(target,source) :=
  ⟨⟨X, f, CoverModels.identity X, lifts⟩, ⟨source, full, rowMap, rowIdentity⟩⟩

private def doubleGraphRoof (lifts : LeftLeg cof f) : Whole(target,target) :=
  ⟨⟨X, f, f, lifts⟩, ⟨source, full, rowMap, rowMap⟩⟩

def graphClass : Classes(source,target) :=
  Quot.mk _ (graphRoof covers rowMap full)

def reversedGraphClass (lifts : LeftLeg cof f) : Classes(target,source) :=
  Quot.mk _ (reversedGraphRoof covers rowMap full lifts)

/-- The diagonal selects identical source rows in the two coordinates
    of the pullback of the given map along itself. -/
def Refinement.graphDiagonal (lifts : LeftLeg cof f)
    (functional : TargetEvaluation.Functional target) :
    Refinement covers (Roof.identity full cof)
      (composeRoofs covers functional (graphRoof covers rowMap full)
        (reversedGraphRoof covers rowMap full lifts)).2 where
  value := DiagramPullback.lift f f (CoverModels.identity X) (CoverModels.identity X) rfl
  carries := DemandInterpretation.Pullback.liftRows rowMap rowMap functional rowIdentity rowIdentity rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

private def Refinement.reverseDiagonal (lifts : LeftLeg cof f) :
    Refinement covers (doubleGraphRoof covers rowMap full lifts).2
      (composeRoofs covers full.1.functional (reversedGraphRoof covers rowMap full lifts)
        (graphRoof covers rowMap full)).2 where
  value := DiagramPullback.lift (CoverModels.identity X) (CoverModels.identity X)
    (CoverModels.identity X) (CoverModels.identity X) rfl
  carries := DemandInterpretation.Pullback.liftRows rowIdentity rowIdentity full.1.functional rowIdentity rowIdentity rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

private def Refinement.doubleGraph_to_identity (lifts : LeftLeg cof f) (fullTarget : Full Written target) :
    Refinement covers (doubleGraphRoof covers rowMap full lifts).2 (Roof.identity fullTarget cof) where
  value := f
  carries := rowMap
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

theorem compose_graph_reversedGraph (lifts : LeftLeg cof f) (fullTarget : Full Written target) :
    composeClasses covers fullTarget.1.functional (graphClass (cof := cof) covers rowMap full)
      (reversedGraphClass covers rowMap full lifts) = identityClass (cof := cof) covers source full :=
  Quot.sound (Zigzag.reverse (Zigzag.step ⟨Refinement.graphDiagonal covers rowMap full lifts fullTarget.1.functional⟩))

/-- The roof with both legs the given map is a common strict
    refinement. This compares actual rows and needs no uniqueness
    of witnesses with the same input. -/
theorem compose_reversedGraph_graph (lifts : LeftLeg cof f) (fullTarget : Full Written target) :
    composeClasses covers full.1.functional (reversedGraphClass covers rowMap full lifts)
      (graphClass covers rowMap full) = identityClass (cof := cof) covers target fullTarget :=
  Quot.sound (Zigzag.trans
    (Zigzag.reverse (Zigzag.step ⟨Refinement.reverseDiagonal covers rowMap full lifts⟩))
    (Zigzag.step ⟨Refinement.doubleGraph_to_identity covers rowMap full lifts fullTarget⟩))

/-- Every roof class is the reversed graph of its actual left leg
    followed by the graph of its actual right leg. -/
theorem roofClass_eq_fraction (roof : Whole(source,target)) :
    Quot.mk _ roof = composeClasses covers roof.2.full.1.functional
      (reversedGraphClass covers roof.2.left roof.2.full roof.1.lifting)
      (graphClass (cof := cof) covers roof.2.right roof.2.full) := by
  apply Quot.sound
  apply Zigzag.step
  refine ⟨{
    value := DiagramPullback.lift (CoverModels.identity roof.1.carrier) (CoverModels.identity roof.1.carrier)
      (CoverModels.identity roof.1.carrier) (CoverModels.identity roof.1.carrier) rfl
    carries := DemandInterpretation.Pullback.liftRows rowIdentity rowIdentity roof.2.full.1.functional
      rowIdentity rowIdentity rfl
    left := rfl
    right := rfl
    leftRows := fun _ _ => rfl
    rightRows := fun _ _ => rfl }⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
