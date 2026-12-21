import CubicalFreeCircleEffectiveElimination
import CubicalFaithfulSourceQuotient
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.FreeCircleEffectiveElimination.Presentation

open BoundSides (CubeSub Dimension)
open NatCubical.DependentVectors (CircleAtom)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment SourceReadStep SourceCutStep
  SourceComputationSteps checkedBody)
open FaithfulCodeQuotient (SourceQuotient quote quoteOpen)
open SimpleFunctions (ReductionPath)
open FreeChosenCircle (Checked space)

noncomputable section

variable {Γ : List Family} {d e : Nat} (motive : Presentation)

/-- The point and written loop name already inhabit the actual free
    Circle family of the recursive calculus. -/
def constructorTerm (atom : CircleAtom d) : OpenExpr Γ FreeChosenCircleFamily.family d :=
  .closed (.ordinary (.given (FreeChosenCircleFamily.atom atom)))

/-- The method is evaluated at the original point or path coordinate.
    In particular the loop uses its whole one-dimensional method. -/
def constructorMethod : CircleAtom d → motive.family.Code d
  | .base => motive.codes.rename motive.pointCode Fin.elim0
  | .loop coordinate => motive.codes.rename motive.loopCode (fun _ => coordinate)

private theorem method_code (atom : CircleAtom d) : (motive.atom atom).val = motive.constructorMethod atom := by
  cases atom <;> rfl

theorem method_reads (atom : CircleAtom d) :
    motive.codes.denote (motive.constructorMethod atom) =
      motive.sectionMap.apply (FreeChosenCircle.quote (FreeChosenCircleFamily.atom atom).property) :=
  (congrArg motive.codes.denote (method_code motive atom)).symm.trans (motive.atom atom).property

/-- The constructor computation reads the original chosen family and
    method on every signed cube probe of the written constructor. -/
theorem beta_code (atom : CircleAtom d) (probe : CubeSub d e) :
    motive.codes.denote (motive.rule.code (FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) probe)) =
      motive.codes.denote (motive.codes.rename (motive.constructorMethod atom) probe) := by
  exact (motive.rule.sound _).trans
    ((motive.sectionMap.natural (FreeChosenCircle.quote (FreeChosenCircleFamily.atom atom).property) probe).symm.trans
      ((congrArg (fun value => motive.type.family.total.restrict value probe) (motive.method_reads atom).symm).trans
        (motive.codes.rename_denote _ _).symm))

theorem beta_checks (atom : CircleAtom d) (probe : CubeSub d e) :
    motive.codes.language.equal
      (motive.rule.code (FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) probe))
      (motive.codes.rename (motive.constructorMethod atom) probe) = true :=
  (motive.codes.language.equal_iff _ _).mpr (motive.beta_code atom probe)

theorem beta_quoted (atom : CircleAtom d) (probe : CubeSub d e) :
    quote motive.codes.language
      (motive.rule.code (FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) probe)) =
      quote motive.codes.language (motive.codes.rename (motive.constructorMethod atom) probe) :=
  FaithfulCodeQuotient.denote_injective motive.codes.language (motive.beta_code atom probe)

private theorem constructor_infer (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    (constructorTerm (Γ := Γ) atom).inferAt env probe =
      some (FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) probe) := rfl

/-- Both literal β clauses hold in the checked open source, in every
    ordinary environment and under every permitted signed probe. -/
theorem beta_open (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    ((motive.eliminateOpen (constructorTerm atom)).inferAt env probe).map motive.codes.denote =
      some (motive.codes.denote (motive.codes.rename (motive.constructorMethod atom) probe)) := by
  rw [motive.eliminateOpen_infer, constructor_infer]
  exact congrArg some (motive.beta_code atom probe)

theorem beta_open_quotient (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    (SourceQuotient.present (motive.eliminateOpen (constructorTerm atom))).inferAt env probe =
      some (quote motive.codes.language (motive.codes.rename (motive.constructorMethod atom) probe)) := by
  rw [SourceQuotient.inferAt_present, motive.eliminateOpen_infer, constructor_infer]
  exact congrArg some (motive.beta_quoted atom probe)

abbrev literalResult (code : motive.family.Code d) : OpenExpr Γ motive.family d :=
  .closed (.ordinary (.given code))

/-- The method at the unpulled constructor, written as the canonical
    ordinary form in the target of the eliminator. -/
def methodTerm (atom : CircleAtom d) : OpenExpr Γ motive.family d :=
  motive.literalResult (motive.constructorMethod atom)

private abbrev computedCode (atom : CircleAtom d) : motive.family.Code d :=
  motive.rule.code (FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) CubeSub.identity)

private def computedTerm (atom : CircleAtom d) : OpenExpr Γ motive.family d :=
  .closed (.ordinary (.given (motive.computedCode atom)))

private theorem computed_reads (atom : CircleAtom d) :
    (motive.eliminateOpen (constructorTerm (Γ := Γ) atom)).closedRead = some (motive.computedCode atom) := by
  unfold eliminateOpen
  rw [OpenExpr.closedRead_unary]
  rfl

private theorem computed_atom_eq (atom : CircleAtom d) :
    motive.codes.denote (motive.computedCode atom) = motive.codes.denote (motive.constructorMethod atom) :=
  (motive.beta_code atom CubeSub.identity).trans
    ((motive.codes.rename_denote _ CubeSub.identity).trans (motive.type.family.total.identity _))

private theorem class_eq {first next : motive.family.Code d}
    (same : motive.codes.denote first = motive.codes.denote next) :
    SourceQuotient.present (motive.literalResult (Γ := Γ) first) =
      SourceQuotient.present (motive.literalResult next) := by
  apply SourceQuotient.written_injective
  have atCode : quote motive.codes.language first = quote motive.codes.language next :=
    FaithfulCodeQuotient.denote_injective motive.codes.language same
  exact congrArg (fun code => (.closed (.ordinary (.given code)) :
    OpenExpr (Γ.map FaithfulCodeQuotient.family) (FaithfulCodeQuotient.family motive.family) d)) atCode

private theorem quoted_method (atom : CircleAtom d) :
    SourceQuotient.present (motive.computedTerm (Γ := Γ) atom) = SourceQuotient.present (motive.methodTerm atom) :=
  motive.class_eq (motive.computed_atom_eq atom)

/-- The actual principal source contraction reaches the method itself
    on checked code classes. This is an executable readback step. -/
theorem beta_step (atom : CircleAtom d) :
    SourceQuotient.Step (SourceQuotient.present (motive.eliminateOpen (constructorTerm (Γ := Γ) atom)))
      (SourceQuotient.present (motive.methodTerm atom)) := by
  have exactStep : SourceQuotient.Step
      (SourceQuotient.present (motive.eliminateOpen (constructorTerm (Γ := Γ) atom)))
      (SourceQuotient.present (motive.computedTerm atom)) :=
    .inr (.principal _ (Nat.zero_lt_succ _) (by
      change (quoteOpen (motive.eliminateOpen (constructorTerm (Γ := Γ) atom))).closedRead = _
      rw [FaithfulCodeQuotient.quote_closedRead, motive.computed_reads]
      rfl))
  exact motive.quoted_method atom ▸ exactStep

/-- Ordinary binding of a Circle argument uses the real typed cut
    constructor. The let-bound body is the same native eliminator. -/
noncomputable def eliminateCut (input : OpenExpr Γ FreeChosenCircleFamily.family d) : OpenExpr Γ motive.family d :=
  .cut input (motive.eliminateOpen (.var .here))

private theorem cut_reduct_reads (atom : CircleAtom d) :
    ((constructorTerm (Γ := Γ) atom).strictCutReduct (motive.eliminateOpen (.var .here))).closedRead =
      some (motive.computedCode atom) := rfl

/-- The genuine ordinary cut contracts and the chosen source readback
    then computes the point or the whole loop method. -/
theorem beta_cut_steps (atom : CircleAtom d) :
    SourceQuotient.Steps (SourceQuotient.present (motive.eliminateCut (constructorTerm (Γ := Γ) atom)))
      (SourceQuotient.present (motive.methodTerm atom)) := by
  let child := constructorTerm (Γ := Γ) atom
  let body : OpenExpr (FreeChosenCircleFamily.family :: Γ) motive.family d := motive.eliminateOpen (.var .here)
  let reduced := child.strictCutReduct body
  have lower : SourceCutStep (motive.eliminateCut child) reduced := .principal child body
  have next : SourceReadStep reduced (motive.computedTerm atom) :=
    .principal reduced (Nat.zero_lt_succ _) (motive.cut_reduct_reads atom)
  have path : SourceComputationSteps (motive.eliminateCut child) (motive.computedTerm atom) :=
    .more (.inl lower) (.single (.inr next))
  exact motive.quoted_method atom ▸ SourceQuotient.paths_present path

private theorem literal_reject {result : Family} {code : result.Code d} {next : OpenExpr Γ result d} :
    ¬ ComposedKanInference.NestedSystems.OpenPrograms.SourceComputationStep
      (.closed (.ordinary (.given code))) next := by
  intro impossible
  rcases impossible with cut | read
  · cases cut
  · cases read with
    | principal _ positive _ => exact Nat.not_lt_zero _ positive

private theorem literal_terminal (code : motive.family.Code d)
    (next : SourceQuotient Γ motive.family d) :
    ¬ SourceQuotient.Step (SourceQuotient.present (motive.literalResult (Γ := Γ) code)) next :=
  literal_reject

/-- The executable source normalizer on code classes computes the
    constructor method for the actual ordinary cut. -/
theorem normalize_cut (atom : CircleAtom d) :
    (SourceQuotient.present (motive.eliminateCut (constructorTerm (Γ := Γ) atom))).normalize =
      SourceQuotient.present (motive.methodTerm atom) :=
  SourceQuotient.normalize_unique _ (motive.beta_cut_steps atom) (motive.literal_terminal _)

/-- At rank zero the native point uses the original supplied base
    method, with literal equality of normalized code classes. -/
theorem normalize_point_cut :
    (SourceQuotient.present (motive.eliminateCut (constructorTerm (Γ := Γ) (.base : CircleAtom 0)))).normalize =
      SourceQuotient.present (motive.literalResult motive.pointCode) := by
  have empty : (Fin.elim0 : CubeSub 0 0) = CubeSub.identity := funext (fun i => i.elim0)
  apply (motive.normalize_cut .base).trans
  apply motive.class_eq
  exact (motive.codes.rename_denote _ _).trans
    ((congrArg (motive.type.family.total.restrict (motive.codes.denote motive.pointCode)) empty).trans
      (motive.type.family.total.identity _))

/-- The native generic path uses the original whole loop method, so
    normalization includes the path β rule at rank one. -/
theorem normalize_loop_cut :
    (SourceQuotient.present (motive.eliminateCut
      (constructorTerm (Γ := Γ) (.loop (.literal (0 : Fin 1) true))))).normalize =
      SourceQuotient.present (motive.literalResult motive.loopCode) := by
  have single : (fun _ => Dimension.literal (0 : Fin 1) true : CubeSub 1 1) = CubeSub.identity := by
    funext i
    have zero : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    rfl
  apply (motive.normalize_cut (.loop (.literal (0 : Fin 1) true))).trans
  apply motive.class_eq
  exact (motive.codes.rename_denote _ _).trans
    ((congrArg (motive.type.family.total.restrict (motive.codes.denote motive.loopCode)) single).trans
      (motive.type.family.total.identity _))

/-- The actual scheduled open cut computes the method's checked member
    under every environment and signed substitution. -/
theorem executeCut_beta (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    ((motive.eliminateCut (constructorTerm atom)).execution env probe).run =
      some (motive.codes.denote (motive.codes.rename (motive.constructorMethod atom) probe)) := by
  have reads := (motive.beta_cut_steps atom).inferAt_eq env probe
  rw [SourceQuotient.inferAt_present, SourceQuotient.inferAt_present] at reads
  have observed := congrArg (Option.map (FaithfulCodeQuotient.denote motive.codes.language)) reads
  rw [ReadyCuts.Process.run_exact, OpenExpr.execution_exact]
  rw [Option.map_map, Option.map_map] at observed
  exact observed

theorem executeCut_fibre (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    (((motive.eliminateCut (constructorTerm atom)).execution env probe).run.map
      motive.type.family.projection.apply) =
      some (space.restrict (FreeChosenCircle.quote (FreeChosenCircleFamily.atom atom).property) probe) := by
  rw [motive.executeCut_beta]
  apply congrArg some
  exact (congrArg motive.type.family.projection.apply (motive.codes.rename_denote _ _)).trans
    ((motive.type.family.projection.natural _ _).trans
      (congrArg (fun value => space.restrict value probe)
        ((congrArg motive.type.family.projection.apply (motive.method_reads atom)).trans
          (FreeChosenCircle.eliminate_at motive.methods motive.type.kan _))))

/-- The two actual signed restrictions of the whole β loop agree with
    the point method in the checked code quotient. -/
theorem loop_method_face (side : Bool) :
    quote motive.codes.language (motive.codes.rename motive.loopCode (CubeSub.close side)) =
      quote motive.codes.language motive.pointCode :=
  FaithfulCodeQuotient.denote_injective motive.codes.language
    ((motive.codes.rename_denote _ _).trans
      ((congrArg (fun value => motive.type.family.total.restrict value (CubeSub.close side)) motive.loop_exact).trans
        ((motive.methods.endpoints side).trans motive.point_exact.symm)))

section DependentJudgement

open AnnotatedJudgementCheck (CodedMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open ComposedKanInference (Unary)

/-- The exact chart from the recursively typed Circle presents the
    original generalized Circle cube. Its encoder keeps the written code. -/
def argumentChart : CodedMap FreeChosenCircleFamily.family.codes.language circleLanguage where
  map := FreeChosenCircleFamily.unpack
  encode code := code
  sound _ := rfl

private abbrev pulled := NamedKernelPullback.pullFamily motive.family argumentChart

/-- The dependent result family is over the actual ordinary argument
    object of the judgement calculus, with the original chosen kernel. -/
def dependentMotive : OpenDependentResult.Motive FreeChosenCircleFamily.family :=
  ⟨motive.pulled.type, motive.pulled.formation, motive.pulled.codes, motive.pulled.kernel⟩

private abbrev argumentLift := motive.type.family.reindexLift FreeChosenCircleFamily.unpack

private theorem value_over (value : FreeChosenCircleFamily.family.At d) :
    motive.type.family.projection.apply (motive.rule.value.apply value) =
      FreeChosenCircleFamily.unpack.apply value :=
  FreeChosenCircle.eliminate_at motive.methods motive.type.kan _

private theorem code_over (code : FreeChosenCircleFamily.family.Code d) :
    motive.type.family.projection.apply (motive.codes.denote (motive.rule.code code)) =
      FreeChosenCircleFamily.unpack.apply (FreeChosenCircleFamily.family.codes.denote code) :=
  (congrArg motive.type.family.projection.apply (motive.rule.sound code)).trans (motive.value_over _)

/-- The eliminator preserves the chosen typed incidence needed to
    execute it in the dependent source calculus. -/
def dependentRule : Unary FreeChosenCircleFamily.family motive.dependentMotive.family where
  value := liftMap motive.argumentLift (Map.identityMap _) motive.rule.value motive.value_over
  code code := ⟨code, motive.rule.code code, motive.code_over code⟩
  sound code := by
    apply motive.argumentLift.ext
    · exact (motive.argumentLift.lift_parameter _ _ (motive.code_over code)).trans
        (motive.argumentLift.lift_parameter _ _ (motive.value_over (FreeChosenCircleFamily.family.codes.denote code))).symm
    · exact (motive.argumentLift.lift_value _ _ (motive.code_over code)).trans
        ((motive.rule.sound code).trans
          (motive.argumentLift.lift_value _ _ (motive.value_over (FreeChosenCircleFamily.family.codes.denote code))).symm)

private theorem dependent_index (code : FreeChosenCircleFamily.family.Code d) :
    motive.dependentMotive.type.family.projection.apply
        (motive.dependentMotive.codes.denote (motive.dependentRule.code code)) =
      FreeChosenCircleFamily.family.codes.denote code :=
  motive.argumentLift.lift_parameter _ _ (motive.code_over code)

/-- The ordinary stored scrutinee determines the named Russell result
    type, so later dependent cuts can consume the actual Circle result. -/
def dependentCut (input : OpenExpr Γ FreeChosenCircleFamily.family d) :
    OpenDependentResult.Source motive.dependentMotive Γ d :=
  ⟨input, .unary motive.dependentRule (.var .here)⟩

theorem executeDependent (input : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (probe : CubeSub d e) :
    (OpenDependentResult.execute motive.dependentMotive (motive.dependentCut input) env probe).run.map
      (OpenDependentResult.Result.read motive.dependentMotive) =
        (input.inferAt env probe).map (fun code =>
          (FreeChosenCircleFamily.family.codes.denote code,
            motive.dependentRule.value.apply (FreeChosenCircleFamily.family.codes.denote code))) := by
  rw [OpenDependentResult.beta]
  cases accepted : input.inferAt env probe with
  | none =>
    change ((input.inferAt env probe).bind _) = none
    rw [accepted]
    rfl
  | some code =>
    apply (OpenDependentResult.principal_some _ _ env probe _).mpr
    refine ⟨code, motive.dependentRule.code code, accepted, ?_, motive.dependent_index code, ?_⟩
    · change (OpenExpr.unary motive.dependentRule (.var .here)).inferAt
        (Environment.extend env (input.instantiate env)) probe = _
      rw [OpenExpr.inferAt_unary]
      change (input.inferAt env probe).map motive.dependentRule.code = _
      rw [accepted]
      rfl
    · exact Prod.ext rfl (motive.dependentRule.sound code).symm

/-- Read the member in the selected type back in the original Circle
    motive. The point and whole loop methods compute at every probe. -/
theorem executeDependent_beta (atom : CircleAtom d) (env : Environment Γ d) (probe : CubeSub d e) :
    (OpenDependentResult.execute motive.dependentMotive
      (motive.dependentCut (constructorTerm atom)) env probe).run.map
      (fun output => (motive.type.family.reindexFamilyMap FreeChosenCircleFamily.unpack).value.apply
        (output.project motive.dependentMotive)) =
      some (motive.codes.denote (motive.codes.rename (motive.constructorMethod atom) probe)) := by
  let forget := (motive.type.family.reindexFamilyMap FreeChosenCircleFamily.unpack).value
  let project (reading : OpenDependentResult.Reading motive.dependentMotive e) := forget.apply reading.2
  change ((OpenDependentResult.execute motive.dependentMotive
    (motive.dependentCut (constructorTerm atom)) env probe).run.map
      (project ∘ OpenDependentResult.Result.read motive.dependentMotive)) = _
  rw [← Option.map_map, motive.executeDependent, constructor_infer]
  let code := FreeChosenCircleFamily.codes.rename (FreeChosenCircleFamily.atom atom) probe
  exact congrArg some ((motive.argumentLift.lift_value _ _ (motive.value_over (FreeChosenCircleFamily.family.codes.denote code))).trans
    ((motive.rule.sound code).symm.trans (motive.beta_code atom probe)))

end DependentJudgement

end
end NatCubical.Glue.Sections.FreeCircleEffectiveElimination.Presentation
