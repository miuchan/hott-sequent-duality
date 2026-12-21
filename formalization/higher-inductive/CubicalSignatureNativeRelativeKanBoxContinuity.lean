import CubicalSignatureNativeRelativeKanBoxSignature
import CubicalSignatureNativeRawAritySmallSupport
import CubicalSignatureNativePrefixRecursiveBeforeColimit

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxContinuity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Stage)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram History before_pointwise)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRawArityMonos (variableArity)
open SignatureNativeRawArityDirectedContinuity (common_representatives)
open SignatureNativeRawAritySmallSupport (Embeds bound_of_embedding)
open SignatureNativeRelativeKanBoxArity (boxes map map_mono)
open SignatureNativeRelativeKanBoxSignature (inputs guards originalFace signature inputMap)
open PrincipalMatching

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}}

/-- One cap request and one request for each generalized active side probe. -/
def Probe (d : Nat) := Unit ⊕ (Σ e : Nat, CubeSub d e)

def Active {d : Nat} (face : Extent d) : Probe d → Prop
  | .inl _ => True
  | .inr ⟨_, sub⟩ => face.holds sub

abbrev Requests {d : Nat} (face : Extent d) := {probe : Probe d // Active face probe}

/-- One small support works for all boxes and all dimensions. -/
def BoxSupport : Type u := ULift (Σ d : Nat, Probe d)

theorem requests_embed {d : Nat} (face : Extent d) :
    Embeds (Requests face) BoxSupport.{u} := by
  refine ⟨fun point => ⟨⟨d, point.val⟩⟩, ?_⟩
  intro first next same
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg ULift.down same)).2)

/-- Reflect the naturality, congruence and lower boundary equations of the
    whole box through a single monic map into the result slice. -/
def factorAt {source target : Object A} (leg : Move source target)
    (mono : Mono leg.val) {d : Nat} (box : (boxes target).At d)
    (cap : source.total.At d) (capReads : leg.val.apply cap = box.val.cap)
    (wall : ∀ {e} (sub : CubeSub d e), box.val.extent.holds sub → source.total.At (e + 1))
    (wallReads : ∀ {e} (sub : CubeSub d e) (seen : box.val.extent.holds sub),
      leg.val.apply (wall sub seen) = box.val.side.value sub seen) :
    (boxes source).At d := by
  have over {k} (value : source.total.At k) :
      target.project.apply (leg.val.apply value) = source.project.apply value :=
    congrArg (fun chart => chart.apply value) leg.property
  refine ⟨⟨box.val.parameter, box.val.extent, cap, ?_, ?_, ?_, ?_⟩, box.property⟩
  · exact {
      value := wall
      natural := fun {_ f} sub next active after => mono (f + 1) (
        (leg.val.natural (wall sub active) next.lift).symm.trans
          ((congrArg (fun value => target.total.restrict value next.lift) (wallReads sub active)).trans
            ((box.val.side.natural sub next active after).trans (wallReads (sub.thenDo next) after).symm)))
      congruent := fun {_ sub next} same active after => mono _ ((wallReads sub active).trans
        ((box.val.side.congruent same active after).trans (wallReads next after).symm)) }
  · exact (over cap).symm.trans ((congrArg target.project.apply capReads).trans box.val.capAt)
  · intro e sub active
    exact (over (wall sub active)).symm.trans
      ((congrArg target.project.apply (wallReads sub active)).trans (box.val.sideAt sub active))
  · intro e sub active
    apply mono e
    exact (leg.val.natural (wall sub active) (CubeSub.close false)).symm.trans
      ((congrArg (fun value => target.total.restrict value (CubeSub.close false)) (wallReads sub active)).trans
        ((box.val.lower sub active).trans
          ((congrArg (fun value => target.total.restrict value sub) capReads).symm.trans
            (leg.val.natural cap sub))))

theorem factorAt_reads {source target : Object A} (leg : Move source target)
    (mono : Mono leg.val) {d : Nat} (box : (boxes target).At d)
    (cap : source.total.At d) (capReads : leg.val.apply cap = box.val.cap)
    (wall : ∀ {e} (sub : CubeSub d e), box.val.extent.holds sub → source.total.At (e + 1))
    (wallReads : ∀ {e} (sub : CubeSub d e) (seen : box.val.extent.holds sub),
      leg.val.apply (wall sub seen) = box.val.side.value sub seen) :
    (map leg).apply (factorAt leg mono box cap capReads wall wallReads) = box :=
  Subtype.ext (Box.ext_components rfl rfl capReads (fun sub active _ => wallReads sub active))

section Cone

variable {system : Diagram A I} {target : Object A} (cone : system.Cone target)

/-- The cap and every actual active probe factor at one common stage,
    including all mixed restrictions on the wall. -/
theorem represented (reading : cone.Pointwise) (monic : ∀ stage, Mono (cone.leg stage).val)
    (bounded : I.HasCommonBound BoxSupport.{u}) {d : Nat} (box : (boxes target).At d) :
    ∃ stage, ∃ prior : (boxes (system.objects stage)).At d,
      (map (cone.leg stage)).apply prior = box := by
  let face := box.val.extent
  let degree (part : Requests face) : Nat :=
    match part.val with
    | .inl _ => d
    | .inr ⟨e, _⟩ => e + 1
  let values (part : Requests face) : target.total.At (degree part) :=
    match part with
    | ⟨.inl _, _⟩ => box.val.cap
    | ⟨.inr ⟨_, sub⟩, active⟩ => box.val.side.value sub active
  have boundRequests := bound_of_embedding bounded (requests_embed face)
  obtain ⟨stage, reps, reads⟩ := common_representatives cone
    (fun _ : Requests face => variableArity A) degree boundRequests (fun _ => reading) values
  let cap : Requests face := ⟨.inl (), True.intro⟩
  let side {e} (sub : CubeSub d e) (active : face.holds sub) : Requests face := ⟨.inr ⟨e, sub⟩, active⟩
  have capReads : (cone.leg stage).val.apply (reps cap) = box.val.cap := reads cap
  have wallReads {e} (sub : CubeSub d e) (active : face.holds sub) :
      (cone.leg stage).val.apply (reps (side sub active)) = box.val.side.value sub active := reads (side sub active)
  exact ⟨stage, factorAt (cone.leg stage) (monic stage) box (reps cap) capReads
    (fun sub active => reps (side sub active)) wallReads, factorAt_reads _ _ _ _ _ _ _⟩

/-- At any common stage, two representatives with the same target box
    are equal as whole boxes. -/
theorem unique_at (monic : ∀ stage, Mono (cone.leg stage).val) (stage : I.Stage)
    {d : Nat} {first next : (boxes (system.objects stage)).At d}
    (same : (map (cone.leg stage)).apply first = (map (cone.leg stage)).apply next) :
    first = next := map_mono (cone.leg stage) (monic stage) d same

private theorem pointwise_of_monic {F : Endofunctor A}
    (monic : ∀ stage, Mono (F.map (cone.leg stage)).val)
    (represents : ∀ {d} (point : (F.obj target).total.At d), ∃ stage,
      ∃ prior : (F.obj (system.objects stage)).total.At d, (F.map (cone.leg stage)).val.apply prior = point) :
    (cone.map F).Pointwise := by
  constructor
  · exact represents
  · intro a b d first next same
    obtain ⟨c, firstStep, nextStep⟩ := I.upper a b
    refine ⟨c, firstStep, nextStep, monic c d ?_⟩
    exact (congrArg (fun leg => leg.val.apply first) ((cone.map F).law firstStep)).trans
      (same.trans (congrArg (fun leg => leg.val.apply next) ((cone.map F).law nextStep)).symm)

/-- The original cylinder clocks retain their exact values at the
    common stage selected for the box. -/
theorem inputs_pointwise (reading : cone.Pointwise) (monic : ∀ stage, Mono (cone.leg stage).val)
    (bounded : I.HasCommonBound BoxSupport.{u}) : (cone.map (inputs A)).Pointwise := by
  apply pointwise_of_monic cone (fun stage => (signature A).input_mono (cone.leg stage) (monic stage))
  intro d point
  obtain ⟨stage, box, reads⟩ := represented cone reading monic bounded point.1
  exact ⟨stage, (box, point.2), Prod.ext reads rfl⟩

/-- The same literal guard membership lifts at the chosen stage
    because both the original extent and the complete clock are retained. -/
theorem guards_pointwise (reading : cone.Pointwise) (monic : ∀ stage, Mono (cone.leg stage).val)
    (bounded : I.HasCommonBound BoxSupport.{u}) : (cone.map (guards A)).Pointwise := by
  apply pointwise_of_monic cone
  · intro stage d first next same
    exact Subtype.ext ((signature A).input_mono (cone.leg stage) (monic stage) d (congrArg Subtype.val same))
  · intro d point
    obtain ⟨stage, prior, reads⟩ := (inputs_pointwise cone reading monic bounded).represented point.val
    have visible : (originalFace _).Holds ((inputMap (cone.leg stage)).apply prior) := reads ▸ point.property
    exact ⟨stage, ⟨prior, visible⟩, Subtype.ext reads⟩

end Cone

abbrev BoxStages : DirectedStages.{u} :=
  (SupportOrdinal.shape BoxSupport.{u}).directed (SupportOrdinal.start BoxSupport.{u})

/-- The single support-generated ordinal is common to every relative
    box, including its attached cylinder and original guard. -/
theorem canonical_pointwise
    {system : Diagram A BoxStages.{u}} {target : Object A} (cone : system.Cone target)
    (reading : cone.Pointwise) (monic : ∀ stage, Mono (cone.leg stage).val) :
    (cone.map (inputs A)).Pointwise ∧ (cone.map (guards A)).Pointwise :=
  ⟨inputs_pointwise cone reading monic (SupportOrdinal.common_bound BoxSupport.{u}),
    guards_pointwise cone reading monic (SupportOrdinal.common_bound BoxSupport.{u})⟩

/-- A cofinal monic attachment history in the support ordinal has both
    exact comparisons required at the final carrier. -/
def completeHistory (past : History (signature A) BoxStages.{u})
    (reading : past.retained.Pointwise) : past.Complete :=
  let preserved := canonical_pointwise past.retained reading past.retained_mono
  past.completeFromProbes preserved.1 preserved.2

abbrev history (start : Stage (signature A)) : History (signature A) BoxStages.{u} :=
  FromStage.history (O := SupportOrdinal.shape BoxSupport.{u}) (signature A) start
    (SupportOrdinal.start BoxSupport.{u})

/-- The actual transfinite attachment of original relative boxes,
    starting at the chosen stage, completes without a further continuity
    assumption. Its before carriers are cofinal in the after carriers. -/
def complete (start : Stage (signature A)) : (history start).Complete :=
  completeHistory (history start) (before_pointwise (history start)
    (FromStage.laterBefore (signature A) start (SupportOrdinal.start BoxSupport.{u})
      (SupportOrdinal.later (Support := BoxSupport.{u}))))

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxContinuity
