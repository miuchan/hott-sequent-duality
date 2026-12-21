import CubicalCheckedPreparationCompiler
import CubicalLexicalUniverseReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

namespace CheckedLocalPreparation

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

/-- Try quotation and decoding normalization at one written annotation.
Keep the original annotation when the actual checker changes any
part of the reading. The comparison includes the chosen Kan structure
and formation presentation. -/
noncomputable def annotation (host : Host) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount) : Expr kind n scope.dimensionCount := by
  classical
  exact if infer host scope decls (UniverseReduction.normalize written) = infer host scope decls written
    then UniverseReduction.normalize written else written

theorem annotation_infer (host : Host) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount) :
    infer host scope decls (annotation host decls written) = infer host scope decls written := by
  classical
  unfold annotation
  split
  · assumption
  · rfl

theorem annotation_of_same (host : Host) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount)
    (same : infer host scope decls (UniverseReduction.normalize written) = infer host scope decls written) :
    annotation host decls written = UniverseReduction.normalize written := by
  classical
  simp only [annotation, ite_eq_left same]

theorem annotation_of_change (host : Host) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount)
    (changed : infer host scope decls (UniverseReduction.normalize written) ≠ infer host scope decls written) :
    annotation host decls written = written := by
  classical
  simp only [annotation, ite_eq_right changed]

theorem annotation_idempotent (host : Host) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount) :
    annotation host decls (annotation host decls written) = annotation host decls written := by
  classical
  by_cases same : infer host scope decls (UniverseReduction.normalize written) = infer host scope decls written
  · rw [annotation_of_same host decls written same]
    have fixed := UniverseReduction.normalize_idempotent written
    exact (annotation_of_same host decls _ (congrArg (infer host scope decls) fixed)).trans fixed
  · exact congrArg (annotation host decls) (annotation_of_change host decls written same)

private theorem lineAnnotation_infer (host : Host) (decls : VariableDeclarations scope)
    (written : Expr .formation n (scope.dimensionCount + 1)) :
    infer host scope.dimension decls.dimensionExtension (annotation host decls.dimensionExtension written) =
      infer host scope.dimension decls.dimensionExtension written :=
  annotation_infer host decls.dimensionExtension written

private theorem lineAnnotation_idempotent (host : Host) (decls : VariableDeclarations scope)
    (written : Expr .formation n (scope.dimensionCount + 1)) :
    annotation host decls.dimensionExtension (annotation host decls.dimensionExtension written) =
      annotation host decls.dimensionExtension written :=
  annotation_idempotent host decls.dimensionExtension written

theorem forms {host : Host} {kind : Kind} {written : Expr kind n scope.dimensionCount} {read : kind.Result c}
    (checked : Forms host scope decls written read) : Forms host scope decls (annotation host decls written) read :=
  (infer_iff host scope decls _ read).mp ((annotation_infer host decls written).trans checked.accepts)

/-- Prepare independently at each actual occurrence and each binder.
Rejected candidates leave their own annotations in place. The original
dependent binders, substitution scripts, and ordered wall scopes are
kept. -/
noncomputable def prepare (host : Host) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls
  | _, _, _, decls, .ascribe type term => .ascribe (annotation host decls type) term
  | _, _, _, decls, .ascribeCode code term => .ascribeCode (annotation host decls code) term
  | _, _, _, decls, .ascribeBuilt type term => .ascribeBuilt (annotation host decls type) (prepare host term)
  | _, _, _, decls, .ascribeBuiltCode code term => .ascribeBuiltCode (annotation host decls code) (prepare host term)
  | _, _, _, _, .name label => .name label
  | _, _, _, _, .variable index => .variable index
  | _, _, _, _, .cut ctx term => .cut ctx (prepare host term)
  | _, _, _, _, .lambda head body => .lambda head (prepare host body)
  | _, _, _, _, .apply fn arg => .apply (prepare host fn) (prepare host arg)
  | _, _, _, _, .pair head tail lhs rhs => .pair head tail (prepare host lhs) (prepare host rhs)
  | _, _, _, _, .first term => .first (prepare host term)
  | _, _, _, _, .second term => .second (prepare host term)
  | _, _, _, _, .pathAbstract body => .pathAbstract (prepare host body)
  | _, _, _, decls, .pathAt family lower upper body =>
    .pathAt (annotation host decls.dimensionExtension family)
      (prepare host lower) (prepare host upper) (prepare host body)
  | _, _, _, _, .pathApply term position => .pathApply (prepare host term) position
  | _, _, _, _, .glue formed base part => .glue formed (prepare host base) (prepare host part)
  | _, _, _, _, .unglue term => .unglue (prepare host term)
  | _, _, _, decls, .compose family cap guards walls =>
    .compose (annotation host decls.dimensionExtension family) (prepare host cap) guards (fun i => prepare host (walls i))

theorem prepare_idempotent (host : Host) (source : CutSource scope decls) :
    prepare host (prepare host source) = prepare host source := by
  induction source <;> simp_all only [prepare, annotation_idempotent, lineAnnotation_idempotent]

/-- The original proof-producing checker reads the same complete
result, or rejects on both readings. -/
theorem eliminate_prepare (host : Host) (source : CutSource scope decls) :
    eliminate host (prepare host source) = eliminate host source := by
  induction source <;> simp_all only
    [prepare, eliminate, checkAscription, checkDecoded, annotation_infer, lineAnnotation_infer]

/-- The same comparison holds for a checker that presents the
accepted premises before using them, in particular the unital
checker used by native principal replays. -/
theorem eliminateWith_prepare (host : Host)
    (present : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}, SurfaceReading s → SurfaceReading s)
    (source : CutSource scope decls) :
    eliminateWith host present (prepare host source) = eliminateWith host present source := by
  induction source <;> simp_all only
    [prepare, eliminateWith, checkAscription, checkDecoded, annotation_infer, lineAnnotation_infer]

theorem derives {host : Host} {source : CutSource scope decls} {read : SurfaceReading scope}
    (accepted : Derives host source read) : Derives host (prepare host source) read :=
  eliminate_reflects host _ _ ((eliminate_prepare host source).trans accepted.accepts)

end CheckedLocalPreparation
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
