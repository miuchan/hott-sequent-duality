import CubicalSignatureDynamicDisplayedModels
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.SignatureDynamicDisplayedBaseChange

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureDynamicComputationSemantics (Model History)
open SignatureDynamicDisplayedModels (ModelOver)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {first second last : StageType} {initial : Model first} {source : Model second}
  {localModel terminal : Model last}
  {localRun : History initial last localModel} {run : History source last terminal}
  (model : ModelOver run) (comparison : RowImage.Strict localModel.rows terminal.rows)
  (commonFull : last.Full terminal.rows)
  (changeSeed : DiagramMap initial.carrier source.carrier)
  (seedCommutes : composeMap localRun.unit comparison.1 = composeMap changeSeed run.unit)

private abbrev pairedRows :=
  DemandInterpretation.Pullback.records comparison.2 model.projection.2 commonFull.1.functional

private noncomputable def seedLift :=
  DiagramPullback.lift comparison.1 model.projection.1 localRun.unit (composeMap changeSeed model.seedLift)
    (seedCommutes.trans (congrArg (composeMap changeSeed) model.seedOver).symm)

variable (localFull : last.Full localModel.rows)

/-- The actual pullback of a displayed model along a strict comparison
between two terminal models. The original laws hold on the paired rows. -/
noncomputable def reindex : ModelOver localRun where
  carrier := DiagramPullback.diagram comparison.1 model.projection.1
  rows := pairedRows model comparison commonFull
  full := ⟨DemandInterpretation.Pullback.full comparison.2 model.projection.2 commonFull.1.functional
      localFull.1 model.full.1,
    ConsequentLaws.pullback_computes last.written comparison.2 model.projection.2 commonFull.1.functional
      localFull.2 model.full.2⟩
  projection := ⟨DiagramPullback.left comparison.1 model.projection.1,
    DemandInterpretation.Pullback.leftRows comparison.2 model.projection.2 commonFull.1.functional⟩
  seedLift := seedLift model comparison changeSeed seedCommutes
  seedOver := rfl

theorem reindex_separated (localSeparated : RowImage.Separated localModel.rows) (overSeparated : RowImage.Separated model.rows) :
    RowImage.Separated (reindex model comparison commonFull changeSeed seedCommutes localFull).rows := by
  intro op left right compatible
  obtain ⟨first, second, firstAgrees⟩ := left
  obtain ⟨first', second', secondAgrees⟩ := right
  have sameFirst : first = first' := localSeparated first first'
    (fun slot => congrArg (fun pair => pair.val.1) (compatible slot))
  have sameSecond : second = second' := overSeparated second second'
    (fun slot => congrArg (fun pair => pair.val.2) (compatible slot))
  subst first'
  subst second'
  rfl

variable (value : model.StrictSection)

private theorem sectionCommutes :
    composeMap (RowImage.identity localModel.carrier) comparison.1 =
      composeMap (composeMap comparison.1 value.map.1) model.projection.1 := by
  exact (congrArg (composeMap comparison.1) value.projects).symm

/-- Transport the actual section and all of its constructor rows to
the displayed model over the changed base. -/
noncomputable def reindexSection : (reindex model comparison commonFull changeSeed seedCommutes localFull).StrictSection where
  map := ⟨DiagramPullback.lift comparison.1 model.projection.1 (RowImage.identity localModel.carrier)
      (composeMap comparison.1 value.map.1) (sectionCommutes model comparison value),
    DemandInterpretation.Pullback.liftRows comparison.2 model.projection.2 commonFull.1.functional
      (RowImage.Strict.id localModel.rows).2 (composeRows comparison.2 value.map.2)
      (sectionCommutes model comparison value)⟩
  projects := rfl
  onSeed := by
    apply DiagramMap.ext_components
    intro sort dim point
    apply Subtype.ext
    let unitComparison := congrArg (fun map => (map.component sort).apply point) seedCommutes
    let liftOnSeed := congrArg (fun map => (map.component sort).apply ((changeSeed.component sort).apply point)) value.onSeed
    exact Prod.ext rfl ((congrArg (value.map.1.component sort).apply unitComparison).trans liftOnSeed)

theorem reindexSection_tracks :
    composeMap (reindexSection model comparison commonFull changeSeed seedCommutes localFull value).map.1
      (DiagramPullback.right comparison.1 model.projection.1) = composeMap comparison.1 value.map.1 :=
  rfl

/-- For a separated target, re-running dependent elimination after
base change recovers the transported section, including its row map. -/
theorem reindex_replay (localSeparated : RowImage.Separated localModel.rows) (overSeparated : RowImage.Separated model.rows) :
    (reindex model comparison commonFull changeSeed seedCommutes localFull).solve localFull localSeparated =
      some (reindexSection model comparison commonFull changeSeed seedCommutes localFull value) :=
  (reindex model comparison commonFull changeSeed seedCommutes localFull).solve_replay localFull localSeparated
    (reindex_separated model comparison commonFull changeSeed seedCommutes localFull localSeparated overSeparated) _

end NatCubical.Glue.Sections.SignatureDynamicDisplayedBaseChange
