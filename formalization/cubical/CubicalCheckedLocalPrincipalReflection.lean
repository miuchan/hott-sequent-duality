import CubicalCheckedLocalPrincipalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

theorem reflectForms {kind : Kind} {written : Expr kind n scope.dimensionCount} {read : kind.Result c}
    (checked : Forms host scope decls (annotation host decls written) read) :
    Forms host scope decls written read :=
  (infer_iff host scope decls _ read).mp ((annotation_infer host decls written).symm.trans checked.accepts)

theorem reflectDerives {source : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host (prepare host source) read) : Derives host source read :=
  eliminate_reflects host _ _ ((eliminate_prepare host source).symm.trans checked.accepts)

private def reflectPair {domain : Small c} {family : Small domain.family.total}
    {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    (pair : PairPremises host head tail (prepare host lhs) (prepare host rhs)) :
    PairPremises host head tail lhs rhs :=
  ⟨pair.firstReading, pair.secondReading, pair.left, pair.right, reflectDerives pair.firstAccepted, pair.leftSelected,
    reflectDerives pair.secondAccepted, pair.rightSelected⟩

private theorem ascribedCut {ctx : Lexical.SubstitutionContext}
    (written : Expr .formation ctx.n ctx.source.dimensionCount)
    (body : CutSource ctx.source ctx.sourceDecls) :
    prepare host (.cut ctx (.ascribeBuilt written body)) =
      prepare host (.cut ctx (.ascribeBuilt (annotation host ctx.sourceDecls written) (prepare host body))) := by
  let target := annotation host ctx.sourceDecls written
  have fixed := annotation_idempotent host ctx.sourceDecls written
  have term := prepare_idempotent host body
  exact congrArg (CutSource.cut ctx) ((congrArg (fun type => CutSource.ascribeBuilt type (prepare host body))
    fixed.symm).trans (congrArg (CutSource.ascribeBuilt (annotation host ctx.sourceDecls target)) term.symm))

/-- A principal root seen after preparation comes from an actual root
of the original syntax. The target annotation can have its spelling
chosen by the rule, so compare the reducts after preparing both. -/
theorem reflectPrincipal {first next : CutSource scope decls}
    (step : PrincipalRoot host (prepare host first) next) :
    ∃ original, PrincipalRoot host first original ∧ prepare host original = prepare host next := by
  cases first <;> simp only [prepare] at step
  case apply fn arg =>
    cases fn <;> simp only [prepare] at step <;> cases step
    case lambda.lambda selected chosen body arg =>
      rename_i script _
      exact ⟨_, .lambda (reflectDerives body) (reflectDerives arg) chosen script, by
        simp only [prepare]
        exact congrArg (CutSource.cut _) (prepare_idempotent host _).symm⟩
  case first value =>
    cases value <;> simp only [prepare] at step <;> cases step
    case pair.first formed chosen =>
      exact ⟨_, .first (reflectPair chosen) formed, by simp only [prepare, prepare_idempotent]⟩
  case second value =>
    cases value <;> simp only [prepare] at step <;> cases step
    case pair.second metadata formed =>
      rename_i chosen
      exact ⟨_, .second (reflectPair chosen) formed, by simp only [prepare, prepare_idempotent]⟩
  case pathApply position term =>
    cases term <;> (try simp only [prepare] at step) <;> cases step
    case pathAbstract.path body =>
      exact ⟨_, .path (reflectDerives body) position, by
        simp only [prepare]
        exact congrArg (CutSource.cut _) (prepare_idempotent host _).symm⟩
    case pathAt.declaredPath boundary family low high body =>
      exact ⟨_, .declaredPath (reflectForms family) (reflectDerives low) (reflectDerives high)
        (reflectDerives body) boundary position, ascribedCut _ _⟩
    case pathAt.endpoint boundary endpointCode formed family low high body endpoint =>
      refine ⟨_, .endpoint (reflectForms family) (reflectDerives low) (reflectDerives high)
        (reflectDerives body) boundary position _ endpoint formed, ?_⟩
      simp only [prepare]
      split <;> (simp_all only [prepare_idempotent] <;> try
        exact congrArg (CutSource.ascribeBuilt _) (prepare_idempotent host _).symm)
  case unglue term =>
    cases term <;> simp only [prepare] at step <;> cases step
    case glue.unglue boundary formed base part =>
      exact ⟨_, .unglue boundary formed (reflectDerives base) (reflectDerives part), by
        simp only [prepare, prepare_idempotent]⟩
    case glue.unglueIdentity boundary identity base part =>
      exact ⟨_, .unglueIdentity boundary (reflectDerives base) (reflectDerives part) identity, prepare_idempotent _ _ |>.symm⟩
  case compose family cap guards walls =>
    cases step
    case kanFull accepted lower sides boundary full wallMeta wall offered wallReads =>
      rename_i upper index
      exact ⟨_, .kanFull (reflectForms accepted) (reflectDerives lower) (fun i => reflectDerives (wallReads i))
        boundary index full wall upper offered, by
          simp only [CutBoundary.fullWallTarget, prepare]
          let inner := CutBoundary.upperWallCut decls (cap index) full
          exact congrArg (fun body : CutSource inner.source inner.sourceDecls =>
            CutSource.ascribeBuilt _ (.cut inner (.ascribeBuilt _ body)))
            (prepare_idempotent host (walls index)).symm⟩
  all_goals cases step

/-- Preparation both preserves and reflects existence of an original
principal root. In particular it introduces no new root redex. -/
theorem hasPrincipal_iff (written : CutSource scope decls) :
    (∃ next, PrincipalRoot host (prepare host written) next) ↔ ∃ next, PrincipalRoot host written next := by
  constructor
  · rintro ⟨_, step⟩
    obtain ⟨target, original, _⟩ := reflectPrincipal step
    exact ⟨target, original⟩
  · rintro ⟨next, step⟩
    exact ⟨prepare host next, principal step⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedLocalPreparation
