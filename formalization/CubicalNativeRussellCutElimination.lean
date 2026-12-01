import CubicalNativeCutJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison)
open DependentRussell (observe selected selectedFormation)

variable {old new : Presheaf.{0}} {carrier : Small old}
variable (code : Section carrier) (meaning : Map carrier.family.total russellUniverse.{0})
variable (change : Map new old)

abbrev russellMeaning :=
  (carrier.family.reindexFamilyMap change).value.thenMap meaning

theorem russellCode_reindex :
    observe (code.pull change) (russellMeaning meaning change) =
      change.thenMap (observe code meaning) :=
  DependentRussell.observe_substitute (Comparison.canonical carrier change) code meaning

theorem russellSelected_reindex :
    selected (code.pull change) (russellMeaning meaning change) = (selected code meaning).reindex change :=
  DependentRussell.selected_substitute (Comparison.canonical carrier change) code meaning

def russellComparison :
    Comparison (selected (code.pull change) (russellMeaning meaning change)) (selected code meaning) change :=
  (russellSelected_reindex code meaning change).symm ▸ Comparison.canonical (selected code meaning) change

variable {code : Section carrier} {value : Section (selected code meaning)}
variable (scope : Telescope new count)
variable (codeProof : NativeJudgement false scope (code.pull change))
variable (valueProof : NativeJudgement false scope (value.pull change))

/-- Recheck both pulled premises at the code read from the actual
local carrier. The final conversion keeps the original formation. -/
def pullRussell : NativeJudgement false scope (value.pull change) :=
  let comparison := russellComparison code meaning change
  let localMeaning := russellMeaning meaning change
  let localValue := localizeProof comparison value (selectedFormation (code.pull change) localMeaning) valueProof
  finish comparison (selectedFormation code meaning) (.russell localMeaning codeProof localValue)
    (CutFreeJudgement.localize_compares comparison value)

theorem pullRussell_formation :
    (pullRussell meaning change scope codeProof valueProof).formation = .pull (selectedFormation code meaning) change :=
  finish_formation _ _ _ (CutFreeJudgement.localize_compares _ _)

theorem pullRussell_tree :
    (pullRussell meaning change scope codeProof valueProof).tree = .node .russell [codeProof.tree, valueProof.tree] :=
  finish_tree _ _ _ (CutFreeJudgement.localize_compares _ _)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
