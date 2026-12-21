import CubicalRawGlueReduction
import CubicalRawOrdinaryReduction
import CubicalDependentCutElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open MixedSubstitution (Code)
open FormationCompiler (Comparison Derivation)

variable {context new : Presheaf.{0}} {scope : Telescope context count}

private theorem recover_pulled_rebuild {type : Small context} (form : Derivation context type)
    (member : Section type) (change : Map new context) :
    (member.pull change).rebuilt (.pull form change) (Map.identityMap new) = member.rebuilt form change := by
  let rebuilt := form.rebuild change
  let projection := type.family.reindexFamilyMap change
  let lift := type.family.reindexLift change
  let factored := Comparison.factor change (Map.identityMap new) rebuilt.comparison
  let restored := (member.pull change).rebuilt (.pull form change) (Map.identityMap new)
  have projects {d : Nat} (value : rebuilt.value.family.total.At d) :
      projection.value.apply (factored.map.value.apply value) = rebuilt.comparison.map.value.apply value := by
    exact lift.lift_value value.1 (rebuilt.comparison.map.value.apply value) (rebuilt.comparison.map.over value)
  apply section_eq_of_member
  apply Section.recover_unique rebuilt.comparison (member.along change) restored
  intro d site
  have selected := Section.recover_value factored ((member.pull change).along (Map.identityMap new)) site
  exact (projects (restored.member.apply site)).symm.trans
    ((congrArg projection.value.apply selected).trans
      (Section.recover_value (Comparison.canonical type change) (member.along change) site))

namespace Raw

/-- The actual `unglueValue` fallback after a written mixed substitution selects the rebuilt
base formation and the transported unglued member of that formation. -/
theorem unglueValue_substitute_glue (formed : DependentGlue.Formation context) (member : Section formed.type)
    (target : Telescope new newCount) {change : Map new context} (written : Code new scope change) :
    (Typed.substitute target written (Typed.given (scope := scope) formed.tree member)).unglueValue =
      some (Typed.given (formed.base.rebuild change).tree
        ((DependentGlue.unglue formed.input member).rebuilt formed.base change)) := by
  let rebuiltBase := formed.base.rebuild change
  let rebuiltPart := formed.part.rebuild (formed.input.face.contextMap change)
  let moved := Comparison.glueInput formed.input change rebuiltBase.comparison rebuiltPart.comparison
  let restored := (member.pull change).rebuilt (.pull formed.tree change) (Map.identityMap new)
  have read : (Typed.substitute target written (Typed.given (scope := scope) formed.tree member)).unglueValue =
      some (Typed.given rebuiltBase.tree (DependentGlue.unglue moved restored)) := rfl
  rw [read]
  have comparable : Section.Compares rebuiltBase.comparison (DependentGlue.unglue formed.input member)
      (DependentGlue.unglue moved (member.rebuilt formed.tree change)) :=
    DependentGlue.unglue_substitute rebuiltBase.comparison rebuiltPart.comparison
    formed.extension member (member.rebuilt formed.tree change)
    (Section.recover_compares (formed.tree.rebuild change).comparison member)
  have exactBase : DependentGlue.unglue moved restored =
      (DependentGlue.unglue formed.input member).rebuilt formed.base change := by
    change DependentGlue.unglue moved ((member.pull change).rebuilt (.pull formed.tree change) (Map.identityMap new)) = _
    rw [recover_pulled_rebuild formed.tree member change]
    exact section_eq_of_member (Section.recover_unique rebuiltBase.comparison
      ((DependentGlue.unglue formed.input member).along change) _ comparable)
  exact congrArg some (congrArg (Typed.given rebuiltBase.tree) exactBase)

/-- The ordinary β rule identifies the observations of two independently accepted terms. -/
theorem unglue_glue_beta_readings_eq {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input)
    {base : Raw scope} {part : Raw (.face scope formed.input.face)} {left right : Typed scope}
    (leftRead : Elaborates registry (.unglue (.glue formed agreement base part)) left)
    (rightRead : Elaborates registry (.ascribe formed.base base) right) :
    left.inferredMember = right.inferredMember := by
  obtain ⟨output, replay, agrees⟩ := (GlueRootStep.beta formed agreement base part).preserve leftRead
  exact agrees.trans (congrArg Typed.inferredMember (replay.unique rightRead))

/-- A root in the substitution-first order checks to the actual earlier base operand,
read in the rebuilt base formation. No new conversion query is needed on this route. -/
theorem recheck_mixed_glue_beta {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input)
    {base : Raw scope} {part : Raw (.face scope formed.input.face)} {input : Typed scope}
    (accepted : Elaborates registry (.glue formed agreement base part) input)
    (target : Telescope new newCount) {change : Map new context} (written : Code new scope change) :
    ∃ chosen : TypedAt scope formed.input.base,
      Elaborates registry (.ascribe formed.base base) ⟨formed.input.base, chosen⟩ ∧
      Elaborates registry (.unglue (.substitute target written (.glue formed agreement base part)))
        (.given (formed.base.rebuild change).tree (chosen.member.rebuilt formed.base change)) := by
  cases accepted with
  | glue _ _ baseRead partRead baseFits partFits boundary =>
    rename_i baseChecked partChecked
    let fit := (agreement.exact _ _).mp boundary
    let introValue := DependentGlue.introduce formed.input formed.extension baseChecked.member partChecked.member fit
    have same : DependentGlue.unglue formed.input introValue = baseChecked.member :=
      section_eq_of_member (DependentGlue.unglue_beta formed.input formed.extension baseChecked.member partChecked.member fit)
    have found := unglueValue_substitute_glue formed introValue target written
    have beta := congrArg (fun member : Section formed.input.base =>
      some (Typed.given (scope := target) (formed.base.rebuild change).tree (member.rebuilt formed.base change))) same
    exact ⟨baseChecked, .ascribe formed.base baseRead baseFits,
      .unglue (.substitute target written (.glue formed agreement baseRead partRead baseFits partFits boundary))
        (found.trans beta)⟩

/-- The chosen Kan-preserving conversion from the pulled type to the rebuilt type. -/
def rebuiltOperandIso {type : Small context} (form : Derivation context type) (change : Map new context) :
    FibrantIso (type.reindex change) (form.rebuild change).value :=
  CutFreeJudgement.reverseIso (form.rebuild change).iso

theorem rebuiltOperandIso_reads {type : Small context} (form : Derivation context type)
    (member : Section type) (change : Map new context) :
    convert (rebuiltOperandIso form change) (member.pull change) = member.rebuilt form change := by
  let comparison := (form.rebuild change).comparison
  exact section_eq_of_member (Section.recover_unique comparison (member.along change) _
    (CutFreeJudgement.localize_compares comparison member))

/-- Exact replay of both written orders of the mixed β calculation. The beta-first operand
is checked at the formation exposed by the substitution-first operand, using its canonical conversion. -/
theorem recheck_mixed_glue_beta_at_rebuilt {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input)
    {base : Raw scope} {part : Raw (.face scope formed.input.face)} {input : Typed scope}
    (accepted : Elaborates registry (.glue formed agreement base part) input)
    (target : Telescope new newCount) {change : Map new context} (written : Code new scope change)
    (query : registry.query (.pull formed.base change) (formed.base.rebuild change).tree =
      some (rebuiltOperandIso formed.base change)) :
    ∃ left right,
      Elaborates registry (.unglue (.substitute target written (.glue formed agreement base part))) left ∧
      Elaborates registry (.ascribe (formed.base.rebuild change).tree
        (.substitute target written (.ascribe formed.base base))) right ∧ left.inferredMember = right.inferredMember := by
  obtain ⟨baseChecked, baseRead, outerRead⟩ := recheck_mixed_glue_beta formed agreement accepted target written
  have baseForm : baseChecked.derivation.formation = formed.base := by
    cases baseRead with
    | ascribe _ _ fits =>
      obtain ⟨_, _, rfl⟩ := (Typed.coerceTo_exact _ registry formed.base _).mp fits
      rfl
  let rebuilt := formed.base.rebuild change
  let pulled := Typed.substitute target written (⟨formed.input.base, baseChecked⟩ : Typed scope)
  let checked : TypedAt target rebuilt.value :=
    ⟨convert (rebuiltOperandIso formed.base change) pulled.checked.member,
      .convert rebuilt.tree (rebuiltOperandIso formed.base change) pulled.checked.derivation⟩
  have offer : registry.query pulled.checked.derivation.formation rebuilt.tree =
      some (rebuiltOperandIso formed.base change) := by
    change registry.query (.pull baseChecked.derivation.formation change) rebuilt.tree = _
    rw [baseForm]
    exact query
  have selected : pulled.coerceTo registry rebuilt.tree = some checked :=
    (pulled.coerceTo_exact registry rebuilt.tree checked).mpr ⟨_, offer, rfl⟩
  refine ⟨_, _, outerRead, .ascribe rebuilt.tree (.substitute target written baseRead) selected, ?_⟩
  exact congrArg (fun value => InferredMember.mk rebuilt.value value rebuilt.tree)
    (rebuiltOperandIso_reads formed.base baseChecked.member change).symm

/-- Two independent accepted derivations of the mixed β calculation have the same
actual formation and member. The original Glue check is recovered from the left derivation. -/
theorem mixed_glue_beta_readings_eq {registry : Conversions} (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input)
    {base : Raw scope} {part : Raw (.face scope formed.input.face)}
    (target : Telescope new newCount) {change : Map new context} (written : Code new scope change)
    (query : registry.query (.pull formed.base change) (formed.base.rebuild change).tree =
      some (rebuiltOperandIso formed.base change)) {left right : Typed target}
    (leftRead : Elaborates registry (.unglue (.substitute target written (.glue formed agreement base part))) left)
    (rightRead : Elaborates registry (.ascribe (formed.base.rebuild change).tree
      (.substitute target written (.ascribe formed.base base))) right) : left.inferredMember = right.inferredMember := by
  have source : ∃ prior, Elaborates registry (.glue formed agreement base part) prior := by
    cases leftRead with
    | unglue read _ =>
      cases read with
      | substitute _ _ formedRead => exact ⟨_, formedRead⟩
  obtain ⟨prior, accepted⟩ := source
  obtain ⟨first, next, firstRead, nextRead, equal⟩ :=
    recheck_mixed_glue_beta_at_rebuilt formed agreement accepted target written query
  rw [leftRead.unique firstRead, rightRead.unique nextRead]
  exact equal

end Raw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
