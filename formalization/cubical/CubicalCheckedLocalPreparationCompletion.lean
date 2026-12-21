import CubicalCheckedLocalPrincipalReflection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation

open SimpleFunctions (ReductionPath ReductionJoin)
open OriginCompletion (State compileState)
open RankedOriginCompletion (SignedReplay WrittenSystem complete Step fullCheckedSystem)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

theorem prepareRespects {first next : CutSource scope decls} (same : ScriptEquivalent first next) :
    ScriptEquivalent (prepare host first) (prepare host next) := by
  induction same with
  | refl term => exact .refl (prepare host term)
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next
  | ascribeBuilt type _ ih => exact .ascribeBuilt (annotation host _ type) ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode (annotation host _ code) ih
  | cut ctx written geometry same _ ih => exact .cut ctx written geometry same ih
  | lambda head _ ih => exact .lambda head ih
  | apply _ _ fn arg => exact .apply fn arg
  | pair head tail _ _ lhs rhs => exact .pair head tail lhs rhs
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | @pathAt _ _ _ localDecls family _ _ _ _ _ _ _ _ _ low high body =>
    exact .pathAt (annotation host localDecls.dimensionExtension family) low high body
  | pathApply position _ ih => exact .pathApply position ih
  | glue formed _ _ base part => exact .glue formed base part
  | unglue _ ih => exact .unglue ih
  | @compose _ _ _ _ localDecls family guards _ _ _ _ _ _ cap walls =>
    exact .compose (annotation host localDecls.dimensionExtension family) guards cap walls

/-- Preparation descends to the actual quotient by matched cut
scripts without choosing a representative. -/
noncomputable def prepareClass (host : Host) : ScriptClass scope decls → ScriptClass scope decls :=
  Quotient.lift (fun term => scriptClass (prepare host term)) (fun _ _ same => Quotient.sound (prepareRespects same))

theorem prepareClass_idempotent (host : Host) (source : ScriptClass scope decls) :
    prepareClass host (prepareClass host source) = prepareClass host source := by
  refine Quotient.inductionOn source ?_
  intro term
  exact congrArg scriptClass (prepare_idempotent host term)

/-- Each original contextual principal edge descends to the same
principal rule on the locally prepared script classes. -/
theorem quotientPrincipal {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (principalRules host) first next) :
    QuotientScriptStep (principalRules host) (prepareClass host first) (prepareClass host next) := by
  obtain ⟨first, next, rule, rfl, rfl⟩ := step
  exact ⟨_, _, contextual rule, rfl, rfl⟩

noncomputable def compiler (host : Host) (source : ScriptClass scope decls) : Option (SurfaceReading scope) :=
  (readScriptClass host (prepareClass host source)).map unitalReading

theorem compiler_read (host : Host) (source : ScriptClass scope decls) :
    compiler host source = (readScriptClass host source).map unitalReading := by
  refine Quotient.inductionOn source ?_
  intro term
  exact congrArg (Option.map unitalReading) (eliminate_prepare host term)

theorem compiler_acceptance (host : Host) (source : ScriptClass scope decls) :
    (compiler host source).isSome = (readScriptClass host source).isSome := by
  rw [compiler_read, Option.isSome_map]

theorem compiler_observation (host : Host) (source : ScriptClass scope decls) :
    (compiler host source).map SurfaceReading.inferredMember =
      (readScriptClass host source).map (fun read => read.inferredMember.unital) := by
  rw [compiler_read, Option.map_map]
  exact Option.map_congr fun _ _ => unitalReading_inferred _

/-- Replaying the original certified directed system needs no
condition on a global preparation algorithm. Its chosen preparation
uses the original checker at each independent annotation. -/
theorem signedReplay (host : Host) :
    SignedReplay (fullCheckedSystem (s := scope) (decls := decls) host) (compiler host) := by
  apply RankedOriginCompletion.signedReplay_of_unital_observation
  intro first next step
  have observed (source : ScriptClass scope decls) :
      (compiler host source).map (fun read => read.inferredMember.unital) =
        (readScriptClass host source).map (fun read => read.inferredMember.unital) := by
    simpa only [Option.map_map, Function.comp_def, InferredMember.unital_idempotent] using
      congrArg (Option.map InferredMember.unital) (compiler_observation host source)
  rw [observed, observed]
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map InferredMember.unital)
    (QuotientScriptStep.checked_original_observation step)

/-- Locally prepared emissions join exactly for the original written
certified conversion, keeping the original accepted source classes. -/
theorem join_iff_original {first next : CutSource scope decls} {before after : SurfaceReading scope}
    (left : compiler host (scriptClass first) = some before) (right : compiler host (scriptClass next) = some after) :
    ReductionJoin Step
      (complete (fullCheckedSystem host) (compileState (check := compiler host) (origin := scriptClass first) left))
      (complete (fullCheckedSystem host) (compileState (check := compiler host) (origin := scriptClass next) right)) ↔
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) :=
  (RankedOriginCompletion.join_iff_written (signedReplay host)).trans
    (checkedScriptWithCutRepair_conversion_iff host _ _)

/-- An original accepted term reaches a joint terminal and emits
its full native unital observation as a cut-free certificate. -/
theorem reaches_cutFree {written : CutSource scope decls} {original : SurfaceReading scope}
    (accepted : Derives host written original) :
    ∃ (read : SurfaceReading scope) (checked : compiler host (scriptClass written) = some read)
      (normal : State (compiler host)) (output : ParameterSurface scope),
      ReductionPath Step (complete (fullCheckedSystem host) (compileState (origin := scriptClass written) checked))
        (complete (fullCheckedSystem host) normal) ∧
      (∀ after, ¬ Step (complete (fullCheckedSystem host) normal) after) ∧
      (∀ after, ¬ QuotientScriptStep (checkedScriptWithCutRepair host) normal.written after) ∧
      output.CutFreeSyntax ∧ ∀ receiver, output.infer receiver = some original.inferredMember.unital := by
  have checked : compiler host (scriptClass written) = some (unitalReading original) :=
    (compiler_read host _).trans (congrArg (Option.map unitalReading) accepted.accepts)
  obtain ⟨normal, out, path, completeNormal, writtenNormal, cutFree, inferred⟩ :=
    RankedOriginCompletion.compile_reaches_cutFree (signedReplay host) (origin := scriptClass written) checked
  refine ⟨_, checked, normal, out, path, completeNormal, writtenNormal, cutFree, fun receiver => ?_⟩
  exact (inferred receiver).trans (congrArg some ((congrArg InferredMember.unital
    (unitalReading_inferred original)).trans (InferredMember.unital_idempotent original.inferredMember)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation
