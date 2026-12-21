import CubicalSignatureNativePrefixOrdinalRelativeTargets
import CubicalSignatureNativePrefixOrdinalCellAcyclic

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellTower.Directed
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} {O : OrdinalShape.{u}}
  {base : Stage theory} {seed : O.Index} (least : ∀ a, O.atOrBefore seed a)

private abbrev rawHistory := FromStage.history (O := O) theory base seed

variable (complete : (rawHistory (theory := theory) (base := base) (seed := seed)).Complete)

/-- A map of partial stages is determined by its map on the later carrier. -/
private theorem stageMap_after_ext {s : Stage theory} {target : Algebra theory}
    {m n : StageMap theory s target} (same : m.after.val = n.after.val) : m = n := by
  have before : m.before.val = n.before.val := m.onSeed.symm.trans
    ((congrArg s.inclusion.val.thenMap same).trans n.onSeed)
  cases m
  cases n
  cases Subtype.ext before
  cases Subtype.ext same
  rfl

private def postcompose {s : Stage theory} {source target : Algebra theory}
    (m : StageMap theory s source) (f : Move source.carrier target.carrier) (preserves : Preserves theory source target f) :
    StageMap theory s target where
  before := m.before.thenDo f
  after := m.after.thenDo f
  onSeed := congrArg (fun map => map.thenMap f.val) m.onSeed
  onOperations := (congrArg (fun map => map.thenMap f.val) m.onOperations).trans
    ((congrArg (theory.input.map m.before).val.thenMap preserves).trans
      (congrArg (fun map => map.thenMap target.operation.val) (theory.input.map_comp_val m.before f)).symm)

private theorem retag_postcompose {s t : Stage theory} {source target : Algebra theory}
    (same : s = t) (m : StageMap theory s source)
    (f : Move source.carrier target.carrier) (preserves : Preserves theory source target f) :
    postcompose (retagMap same m) f preserves = retagMap same (postcompose m f preserves) := by
  cases same
  rfl

private def atColimit (a : O.Index) : StageMap theory (FromStage.stage (O := O) theory base a) complete.algebra :=
  let past := rawHistory (theory := theory) (base := base) (seed := seed)
  ⟨past.retained.leg a, past.after.leg a, rfl, (History.Complete.stage_operation complete a).symm⟩

/-- The old carrier, the new seed, and the already supplied partial
    operation all map to the completed algebra along their original legs. -/
def baseMap : StageMap theory base complete.algebra :=
  retagMap (seed_eq (theory := theory) (base := base) least) (atColimit complete seed)

private theorem retag_monic {s t : Stage theory} {target : Algebra theory}
    (same : s = t) (m : StageMap theory s target) (before : Mono m.before.val) (after : Mono m.after.val) :
    Mono (retagMap same m).before.val ∧ Mono (retagMap same m).after.val := by
  cases same
  exact ⟨before, after⟩

theorem baseMap_monic : Mono (baseMap least complete).before.val ∧ Mono (baseMap least complete).after.val :=
  let past := rawHistory (theory := theory) (base := base) (seed := seed)
  retag_monic (seed_eq (theory := theory) (base := base) least) _ (past.retained_mono seed)
    (past.after.chain.inclusion_mono (fun step => (past.advance step).monoAfter) seed)

private theorem retag_weak {weak : WeakClass.{u}} {s t : Stage theory} {target : Algebra theory}
    (same : s = t) (m : StageMap theory s target) (before : weak m.before.val) (after : weak m.after.val) :
    weak (retagMap same m).before.val ∧ weak (retagMap same m).after.val := by
  cases same
  exact ⟨before, after⟩

/-- Under the indicated weak-equivalence laws, both the original
    algebra's carrier and the new seed enter the completed algebra
    by monic weak equivalences whenever the original change does. -/
theorem baseMap_weak {weak : WeakClass.{u}} (laws : WeakLaws weak)
    (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak)
    (initialWeak : weak base.inclusion.val) :
    weak (baseMap least complete).before.val ∧ weak (baseMap least complete).after.val := by
  have after := colimit_leg_weak laws stable initialWeak seed seed
  have before := laws.compose _ _ (weak_cut laws stable initialWeak seed).inclusion after
  exact retag_weak (seed_eq (theory := theory) (base := base) least) _ before after

variable {target : Algebra theory} (anchor : StageMap theory base target)

/-- The completed relative extension has the unique algebra map under
    the prescribed full base-stage map. -/
def extend : Move complete.algebra.carrier target.carrier :=
  History.TargetCone.baseMap _ (targetCone least anchor)

theorem extend_preserves : Preserves theory complete.algebra target (extend least complete anchor) :=
  History.Complete.target_preserves complete (targetCone least anchor)

private theorem extend_stages (a : O.Index) :
    postcompose (atColimit complete a) (extend least complete anchor) (extend_preserves least complete anchor) =
      (evaluate least anchor a).val :=
  stageMap_after_ext ((History.TargetCone.carrierCone _ (targetCone least anchor)).reads a)

private theorem extend_base :
    postcompose (baseMap least complete) (extend least complete anchor) (extend_preserves least complete anchor) = anchor := by
  let same := seed_eq (theory := theory) (base := base) least
  exact (retag_postcompose same _ _ _).trans
    ((congrArg (retagMap same) (extend_stages least complete anchor seed)).trans
      ((congrArg (retagMap same) (evaluate_seed least anchor)).trans (retagMap_back same.symm anchor)))

theorem extend_after : (baseMap least complete).after.val.thenMap (extend least complete anchor).val = anchor.after.val :=
  congrArg (fun m : StageMap theory base target => m.after.val) (extend_base least complete anchor)

theorem extend_before : (baseMap least complete).before.val.thenMap (extend least complete anchor).val = anchor.before.val :=
  congrArg (fun m : StageMap theory base target => m.before.val) (extend_base least complete anchor)

variable (candidate : Move complete.algebra.carrier target.carrier)
  (preserved : Preserves theory complete.algebra target candidate)
  (agrees : (baseMap least complete).after.val.thenMap candidate.val = anchor.after.val)

private def candidateStage (a : O.Index) : StageMap theory (FromStage.stage (O := O) theory base a) target :=
  postcompose (atColimit complete a) candidate preserved

include agrees in
private theorem candidateStage_at_seed :
    candidateStage complete candidate preserved seed = retagMap (seed_eq (theory := theory) (base := base) least).symm anchor := by
  let same := seed_eq (theory := theory) (base := base) least
  have sameStage : postcompose (baseMap least complete) candidate preserved = anchor := stageMap_after_ext agrees
  exact ((congrArg (fun m => postcompose m candidate preserved) (retagMap_back same (atColimit complete seed))).symm.trans
    ((retag_postcompose same.symm _ _ _).trans (congrArg (retagMap same.symm) sameStage)))

private theorem candidateStage_commutes {a b : O.Index} (step : O.atOrBefore a b) :
    (candidateStage complete candidate preserved b).restrict (FromStage.advance (O := O) theory base step) =
      candidateStage complete candidate preserved a :=
  let past := rawHistory (theory := theory) (base := base) (seed := seed)
  stageMap_after_ext (congrArg (fun move => move.val.thenMap candidate.val) (past.after.leg_commutes step))

private def candidateAnchored (a : O.Index) : Anchored least anchor a :=
  ⟨candidateStage complete candidate preserved a, (candidateStage_commutes complete candidate preserved (least a)).trans
    (candidateStage_at_seed least complete anchor candidate preserved agrees)⟩

include preserved agrees in
theorem extend_unique : candidate = extend least complete anchor := by
  let past := rawHistory (theory := theory) (base := base) (seed := seed)
  apply Subtype.ext
  apply past.after.chain.ext
  intro a
  have same := anchored_unique least anchor a (candidateAnchored least complete anchor candidate preserved agrees a)
    (evaluate least anchor a)
  exact (congrArg (fun map : Anchored least anchor a => map.val.after.val) same).trans
    ((History.TargetCone.carrierCone _ (targetCone least anchor)).reads a).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative
