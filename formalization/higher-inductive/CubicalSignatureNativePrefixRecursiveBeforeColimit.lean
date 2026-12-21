import CubicalSignatureNativePrefixOrdinalCellEvaluation

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

open SignatureIdentityCompiler (Context)
open PrincipalMatching (DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}} {theory : Signature A}
  (past : History theory I)

/-- To pass from the before carriers to their after carriers, each
    after stage must occur in some later before stage. -/
structure LaterBefore (past : History theory I) (a : I.Stage) where
  later : I.Stage
  step : I.reaches a later
  gap : Move (past.stages a).after (past.stages later).before
  reads : gap.thenDo (past.stages later).inclusion = (past.advance step).after

variable (covered : ∀ a, LaterBefore past a)

include covered in
theorem before_pointwise : past.retained.Pointwise where
  represented point := by
    obtain ⟨a, earlier, reads⟩ := past.after.chain.represented point
    let seen := covered a
    have keeps := congrArg (fun move => (move.thenDo (past.after.leg seen.later)).val.apply earlier) seen.reads
    exact ⟨seen.later, seen.gap.val.apply earlier, keeps.trans
      ((congrArg (fun move => move.val.apply earlier) (past.after.leg_commutes seen.step)).trans reads)⟩
  equalized {a b _} first next same := by
    apply (past.before.chain.inclusion_equal_iff first next).1
    apply (past.retained.factor_mono (fun stage => past.retained_mono stage))
    exact (congrArg (fun move => move.apply first) (past.retained.reads a)).trans
      (same.trans (congrArg (fun move => move.apply next) (past.retained.reads b)).symm)

/-- The two actual carrier colimits agree at a cut with no last stage,
    preserving each original before-stage inclusion. -/
def beforeIso : Iso past.before.colimit.total past.accumulated.total :=
  Diagram.Cone.comparisonIso (before_pointwise past covered)

private def beforeInverse : Move past.accumulated past.before.colimit :=
  ⟨(beforeIso past covered).backward, Map.equal_of_apply_eq fun point =>
    ((congrArg (fun move => move.apply ((beforeIso past covered).backward.apply point))
      past.retained.factor.property).symm).trans
      (congrArg past.accumulated.project.apply ((beforeIso past covered).forward_backward point))⟩

private theorem forward_inverse : past.retained.factor.thenDo (beforeInverse past covered) = Move.id _ :=
  Subtype.ext (Map.equal_of_apply_eq (beforeIso past covered).backward_forward)

private theorem inverse_forward : (beforeInverse past covered).thenDo past.retained.factor = Move.id _ :=
  Subtype.ext (Map.equal_of_apply_eq (beforeIso past covered).forward_backward)

include covered in
/-- Ordinary continuity on the before-colimit, together with the
    cofinal comparison, gives exact continuity into the after-colimit. -/
theorem evaluated_pointwise (F : Endofunctor A) (continuous : ((past.before.cocone).map F).Pointwise) :
    (past.retained.map F).Pointwise := by
  let forward := F.map past.retained.factor
  let back := F.map (beforeInverse past covered)
  have fwdBack : forward.thenDo back = Move.id _ :=
    (F.map_comp _ _).symm.trans ((congrArg (fun move => F.map move) (forward_inverse past covered)).trans (F.map_id _))
  have backFwd : back.thenDo forward = Move.id _ :=
    (F.map_comp _ _).symm.trans ((congrArg (fun move => F.map move) (inverse_forward past covered)).trans (F.map_id _))
  have stages (a : I.Stage) :
      (F.map (past.before.leg a)).thenDo forward = F.map (past.retained.leg a) :=
    (F.map_comp _ _).symm.trans
      (congrArg (fun move => F.map move) (Subtype.ext (past.retained.reads a)))
  constructor
  · intro d point
    obtain ⟨a, representative, observed⟩ := continuous.represented (back.val.apply point)
    exact ⟨a, representative, (congrArg (fun map => map.val.apply representative) (stages a)).symm.trans
      ((congrArg forward.val.apply observed).trans (congrArg (fun map => map.val.apply point) backFwd))⟩
  · intro a b d first next same
    apply continuous.equalized first next
    have twice (a : I.Stage) (value : (F.obj (past.before.objects a)).total.At d) :
        back.val.apply ((F.map (past.retained.leg a)).val.apply value) = (F.map (past.before.leg a)).val.apply value :=
      (congrArg (fun map => back.val.apply (map.val.apply value)) (stages a)).symm.trans
        (congrArg (fun map => map.val.apply ((F.map (past.before.leg a)).val.apply value)) fwdBack)
    exact (twice a first).symm.trans ((congrArg back.val.apply same).trans (twice b next))

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {O : OrdinalShape.{u}} (theory : Signature A)

private theorem retag_gap {old next chosen : Stage theory} (same : next = chosen)
    {original : StageArrow old next} {named : StageArrow old chosen}
    (agrees : HEq original named) (gap : Move old.after chosen.before)
    (reads : gap.thenDo chosen.inclusion = named.after) :
    ((congrArg Stage.before same).symm ▸ gap : Move old.after next.before).thenDo next.inclusion =
      original.after := by
  cases same
  cases agrees
  exact reads

namespace FromStage

variable (base : Stage theory) (seed : O.Index) (noLast : ∀ a, ∃ b, O.before a b)

/-- At a limit order without a largest stage, each attached carrier
    is present in a genuine later before carrier of the generated tower. -/
def laterBefore (a : O.Index) : LaterBefore (history (O := O) theory base seed) a := by
  let b := Classical.choose (noLast a)
  have less : O.before a b := Classical.choose_spec (noLast a)
  let earlier : Nonempty {cut : O.Index // O.before cut b} := ⟨⟨a, less⟩⟩
  let historyAt := strictPredecessors (O := O) theory base b earlier
  let atStage := stage_from_predecessors (O := O) theory base b earlier
  let original := historyAt.after.leg ⟨a, less⟩
  refine ⟨b, Or.inr less, (congrArg Stage.before atStage).symm ▸ original, ?_⟩
  exact retag_gap theory atStage
    (advance_from_predecessor (O := O) theory base earlier ⟨a, less⟩) original rfl

/-- The only continuity evidence needed at the final stage is the
    usual pointwise continuity on the before-carrier diagram. -/
def completion
    (inputs : (((history (O := O) theory base seed).before.cocone).map theory.input).Pointwise)
    (guards : (((history (O := O) theory base seed).before.cocone).map theory.guard).Pointwise) :
    (history (O := O) theory base seed).Complete :=
  History.completeFromProbes _
    (evaluated_pointwise _ (laterBefore theory base seed noLast) theory.input inputs)
    (evaluated_pointwise _ (laterBefore theory base seed noLast) theory.guard guards)

end FromStage

variable (initial : Object A) (seed : O.Index) (noLast : ∀ a, ∃ b, O.before a b)

abbrev laterBefore := FromStage.laterBefore (O := O) theory (first theory initial) seed noLast

abbrev completion := FromStage.completion (O := O) theory (first theory initial) seed noLast

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal
