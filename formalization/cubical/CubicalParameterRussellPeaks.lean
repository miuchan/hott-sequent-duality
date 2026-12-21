import CubicalParameterGeneralBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionJoin)

private theorem selectRussellCode_replay {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {carrier : Small context} (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) {before after : ParameterRaw scope}
    {code : Map context russellUniverse.{0}}
    (selected : selectRussellCode registry formed meaning before = some code)
    (step : LambdaStep registry before after) :
    selectRussellCode registry formed meaning after = some code := by
  change ((before.infer registry).bind fun read =>
    (read.coerceTo registry formed).bind (fun argument => some (DependentRussell.observe argument.member meaning))) =
      some code at selected
  obtain ⟨prior, available, chosen⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨checked, picked, exactCode⟩ := Option.bind_eq_some_iff.mp chosen
  cases Option.some.inj exactCode
  obtain ⟨_, nextRead, observed⟩ := step.preserve (lambdaBeta_preserves registry) (infer_sound available)
  let priorArgument : ParameterSelectedArgument registry formed before :=
    ⟨prior, checked, infer_sound available, picked⟩
  obtain ⟨replacement, same⟩ := priorArgument.replay nextRead observed
  change ((after.infer registry).bind fun read =>
    (read.coerceTo registry formed).bind (fun argument => some (DependentRussell.observe argument.member meaning))) =
      some (DependentRussell.observe checked.member meaning)
  exact Option.bind_eq_some_iff.mpr ⟨replacement.inferred, (infer_iff _ _ _).mpr replacement.read,
    Option.bind_eq_some_iff.mpr ⟨replacement.checked, replacement.chosen,
      congrArg (fun member => some (DependentRussell.observe member meaning)) same.symm⟩⟩

/-- A Russell root head commutes with arbitrary compatible reductions
of its code or value. The carrier branch keeps the actual selected map
into the universe and therefore the literal ascription annotation. -/
theorem RussellCodeCut.join_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (root : RussellCodeCut registry source target) (branch : LambdaStep registry source other) :
    ReductionJoin (LambdaStep registry) target other := by
  cases root with
  | selected formed meaning carrier value code exactCode =>
    cases branch with
    | russellCode _ _ _ inside =>
      let second := RussellCodeCut.selected formed meaning _ value code
        (selectRussellCode_replay formed meaning exactCode inside)
      exact ⟨.ascribe (DependentRussell.form code) value, .refl _,
        .single (.root (.inl (.inl (.inl (.russell second)))))⟩
    | russellValue _ _ _ inside =>
      exact ⟨.ascribe (DependentRussell.form code) _, .single (.ascribe _ inside),
        .single (.root (.inl (.inl (.inl (.russell
          (.selected formed meaning carrier _ code exactCode))))))⟩
    | root other =>
      rcases other with (((principal | admin) | introMove) | beta)
      · cases principal with
        | russell alternative =>
          cases alternative with
          | selected _ _ _ _ secondCode found =>
            cases Option.some.inj (exactCode.symm.trans found)
            exact .refl _ _
        | _ => rename_i impossible; cases impossible
      · cases admin
      · cases introMove
      · cases beta

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
